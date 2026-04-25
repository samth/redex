#lang racket/base

;; Rule-driven generator for `(redex-check L #:satisfying ... #:aufheben)`.
;;
;; Walks a judgment form's compiled clauses directly: each derivation
;; node is one `aufheben-draw` of a rule index, premises are recursive
;; calls, side-conditions / where clauses go through redex's existing
;; `do-unification` so we don't reimplement them.  Every random
;; decision becomes a draw on aufheben's choice sequence, so
;; Hypothesis's shrinker simplifies the derivation itself: smaller
;; rule indices, fewer recursive applications, smaller leaf values.
;;
;; This replaces the search.rkt-driven aufheben path; it does not
;; coexist with it.

(require racket/list
         racket/match
         "search.rkt"
         "pat-unify.rkt"
         "jdg-gen.rkt"
         "rg.rkt"
         "struct.rkt"
         "aufheben-gen.rkt"
         aufheben/runner)

(provide jf->aufheben-generator
         mf->aufheben-generator
         aufheben-rule-budget
         aufheben-recursive-bias-flips)

;; Recursion bound on derivation depth for #:aufheben.  Six levels is
;; enough for typical typing/eval judgments; deeper judgments raise a
;; filter-too-much aufheben health-check failure unless the user
;; suppresses it.  Exposed as a parameter so callers can scale the
;; budget for harder properties.
(define aufheben-rule-budget (make-parameter 6))

;; Bias toward recursive (non-base-case) rules. Encoded as the number
;; of `gen:boolean` coin flips required to choose a base case: we pick
;; base only if ALL flips come up #f, recursive otherwise. With N
;; flips, the base probability is 2^-N, so 2 flips = 25% base / 75%
;; recursive, 3 flips = 12.5% / 87.5%, etc.
;;
;; This approach (rather than a single biased integer) is necessary
;; because Hypothesis's `gen:integer-in` is heavily biased toward 0
;; even on fresh draws — small "interesting" values appear far more
;; than a uniform distribution would suggest. Booleans, on the other
;; hand, are roughly 50/50 on fresh draws and shrink to #f, which is
;; exactly the per-flip distribution this bias scheme assumes.
(define aufheben-recursive-bias-flips (make-parameter 2))

;; ------------------------------------------------------------
;; Base-case classification
;;
;; A clause is a "base case" iff none of its prems can recursively
;; lead back to the same clause set.  We compute this once per
;; clause-set identity (eq? on the list) and cache it.

(define base-case-cache (make-hasheq))

(define (classify-clauses clauses)
  (define cached (hash-ref base-case-cache clauses #f))
  (cond
    [cached cached]
    [else
     (define result (compute-base-cases clauses))
     (hash-set! base-case-cache clauses result)
     result]))

;; Identify a clause-set by the first clause's head-pat. (Clause-list
;; values returned by `prem-mk-clauses` aren't eq? across calls even
;; for the same judgment, so list-identity is unreliable. Identifying
;; by an element of the conclusion pattern is robust because all rules
;; of one judgment-form share the conclusion's outer form.)
(define (clauses-fingerprint clauses)
  (cond
    [(null? clauses) #f]
    [else
     (define hp (clause-head-pat (car clauses)))
     ;; A judgment-form rule's head-pat is (list <jf-id> arg-pats ...);
     ;; pull the jf-id out as the fingerprint.
     (cond
       [(and (pair? hp) (eq? 'list (car hp)) (pair? (cdr hp)))
        (cadr hp)]
       [else hp])]))

(define (compute-base-cases clauses)
  ;; A clause is "base" iff none of its direct judgment premises calls
  ;; back to the same judgment-form. We identify "same form" by
  ;; comparing fingerprints of the clause lists (the outer symbol of
  ;; the conclusion's head-pat — `tc-down` for tc-down rules, etc.).
  ;; Mutually recursive judgments still get under-classified, but the
  ;; common direct-self-recursion case is now correct.
  (define our-fingerprint
    (and (pair? clauses)
         ;; Use the head-pat structure (compiled redex pattern) of the
         ;; first rule plus the rule count as a stable fingerprint. The
         ;; clauses-list returned by `prem-mk-clauses` is freshly
         ;; constructed each call, so we can't compare lists or struct
         ;; instances directly; but `clause-head-pat` is a syntax-level
         ;; quoted pattern that's `equal?` across constructions of the
         ;; same rule.
         (cons (length clauses) (clause-head-pat (car clauses)))))
  (for/list ([c (in-list clauses)])
    (define recursive?
      (for/or ([p (in-list (clause-prems c))])
        (define pc ((prem-mk-clauses p)))
        (and our-fingerprint
             (pair? pc)
             (equal? our-fingerprint
                     (cons (length pc) (clause-head-pat (car pc)))))))
    (cons c (not recursive?))))

(define (base-clauses partition)
  (for/list ([cell (in-list partition)] #:when (cdr cell)) (car cell)))

(define (recursive-clauses partition)
  (for/list ([cell (in-list partition)] #:when (not (cdr cell))) (car cell)))

;; ------------------------------------------------------------
;; Per-judgment budget bookkeeping
;;
;; A single linear counter would have helper relations (uh, unify,
;; tc-up under let-poly, …) drain the budget before the "interesting"
;; recursion (the typing judgment proper) gets a chance to expand.
;; Track a per-judgment counter instead, keyed by clause-fingerprint:
;; only self-recursion in judgment X consumes X's counter; calls into
;; helper judgments use the helper's own counter.

(define (initial-budget) (aufheben-rule-budget))

;; Get this judgment's remaining budget, defaulting to a fresh
;; (initial-budget) for judgments not yet seen.
(define (judgment-budget budget-map fp)
  (hash-ref budget-map fp (initial-budget)))

(define (set-judgment-budget budget-map fp n)
  (hash-set budget-map fp n))

;; Counter that the rule-bias decisions drive `aufheben-target` with.
;; A higher value tells Hypothesis "this choice sequence built more
;; structure", which biases its optimizer toward exploring sequences
;; that produce larger derivations even when the underlying
;; integer/boolean draws lean small.
(define recursive-pick-counter (make-parameter #f))

(define (bump-recursive-counter!)
  (define c (recursive-pick-counter))
  (when c (set-box! c (add1 (unbox c)))))

;; ------------------------------------------------------------
;; Core: pick a clause, unify, recurse on prems

;; Return a `p*e` whose env extends `env` with the bindings produced
;; by applying some clause from `clauses` to the input pattern.
;; `budget-map` is a hasheqv from clause-fingerprint to remaining
;; depth for that judgment.
(define (run-clauses lang clauses input-pat env budget-map)
  (define our-fp (clauses-fingerprint clauses))
  (define our-budget (judgment-budget budget-map our-fp))
  (define partition (classify-clauses clauses))
  (define base (base-clauses partition))
  (define recursive (recursive-clauses partition))
  (define avail
    (cond
      [(and (not (positive? our-budget)) (pair? base))
       base]
      [(and (pair? base) (pair? recursive))
       (define flips (aufheben-recursive-bias-flips))
       (define all-false?
         (for/and ([_ (in-range flips)])
           (not (aufheben-draw gen:boolean))))
       (cond
         [all-false? base]
         [else
          (bump-recursive-counter!)
          recursive])]
      [(pair? recursive) recursive]
      [else base]))
  (when (null? avail)
    (aufheben-assume #f))
  (define rule-idx
    (cond
      [(= 1 (length avail)) 0]
      [else (aufheben-draw (gen:integer-in 0 (sub1 (length avail))))]))
  (define raw-clause (list-ref avail rule-idx))
  (define clause-fresh (fresh-clause-vars raw-clause))
  (define p*e1 (do-unification clause-fresh input-pat env))
  (cond
    [(not p*e1) (aufheben-assume #f)]
    [else
     (for/fold ([acc-env (p*e-e p*e1)])
               ([p (in-list (clause-prems clause-fresh))])
       (define sub-clauses ((prem-mk-clauses p)))
       (define sub-input (prem-pat p))
       (define sub-fp (clauses-fingerprint sub-clauses))
       (define sub-budget-map
         (cond
           [(equal? sub-fp our-fp)
            ;; Self-recursion: drain our judgment's counter.
            (set-judgment-budget budget-map our-fp (sub1 our-budget))]
           [else
            ;; Helper judgment: it has its own counter (lazily
            ;; initialized to (initial-budget) on first use). We don't
            ;; touch our judgment's counter, so the typing judgment
            ;; can still recurse to its full depth even after a deep
            ;; trip through unify/uh.
            budget-map]))
       (run-clauses lang sub-clauses sub-input acc-env sub-budget-map))]))

;; jf->aufheben-generator returns a compound aufheben generator that
;; produces a ground term matching `input-pat`, suitable for handing
;; to redex-check's property machinery.
;;
;; Mirrors search.rkt's `search/next` flow: alpha-rename the input
;; pattern's variables (so multiple test cases use disjoint names),
;; run the rule-walking expansion, then unify the fresh pattern
;; against `'any` to coerce remaining nt placeholders into ground
;; values (`pat->term` requires fully bound nts).
(define (term-node-count t)
  (cond
    [(pair? t) (+ 1 (term-node-count (car t)) (term-node-count (cdr t)))]
    [(null? t) 0]
    [else 1]))

(define (jf->aufheben-generator lang clauses input-pat _ignored-budget)
  (make-compound-generator
   (lambda ()
     ;; Parameterize the rg.rkt decision unit to aufheben's source so
     ;; that leaf grounding (when `pat->term` encounters an unbound
     ;; non-terminal and falls through to `gen-term` from jdg-gen.rkt)
     ;; consumes from the same choice sequence Hypothesis is shrinking.
     ;; Without this the leaves come from Racket's PRNG and
     ;; `(valid (pair n_1 n_2))` shrinks to arbitrary numbers like
     ;; `(pair 6 1)` instead of the structural minimum.
     (define rec-counter (box 0))
     (parameterize ([generation-decisions aufheben-decisions@]
                    [recursive-pick-counter rec-counter])
       (define fresh-pat
         (parameterize ([unique-name-nums 0])
           (fresh-pat-vars input-pat (make-hash))))
       (define final-env
         (run-clauses lang clauses fresh-pat empty-env (hash)))
       (define grounded
         (unify fresh-pat 'any final-env lang))
       (cond
         [(not-failed? grounded)
          (define ground
            (pat->term lang (p*e-p grounded) (p*e-e grounded)))
          (cond
            [(not-failed? ground)
             ;; Tell Hypothesis's optimizer to prefer choice sequences
             ;; that produce larger derivations. Targeting on rec-pick
             ;; count and final term size both help: the former drives
             ;; the rule-bias decisions to flip toward "recursive",
             ;; the latter drives leaf-content choices to expand
             ;; instead of contract.
             (aufheben-target (unbox rec-counter) "recursive-picks")
             (aufheben-target (term-node-count ground) "term-size")
             ground]
            [else (aufheben-assume #f)])]
         [else (aufheben-assume #f)])))))

;; mf->aufheben-generator wraps the same machinery for metafunctions.
;; Metafunction clauses come from `metafunc-proc-gen-clauses` and use
;; the same `clause` struct.  The caller's input is a pair (lhs-pat,
;; rhs-pat); the returned witness is `((fn lhs-args ...) = rhs)`.
(define (mf->aufheben-generator lang fn metafunc-proc lhs-pat rhs-pat budget)
  (define clauses ((metafunc-proc-gen-clauses metafunc-proc)))
  (define wrapped-input `(list ,lhs-pat ,rhs-pat))
  (define inner (jf->aufheben-generator lang clauses wrapped-input budget))
  (make-compound-generator
   (lambda ()
     (define lhs+rhs (aufheben-draw inner))
     (match lhs+rhs
       [(list lhs-term rhs-term)
        `((,fn ,@lhs-term) = ,rhs-term)]
       [_ (aufheben-assume #f)]))))
