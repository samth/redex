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
         aufheben-rule-budget)

;; Recursion bound on derivation depth for #:aufheben.  Six levels is
;; enough for typical typing/eval judgments; deeper judgments raise a
;; filter-too-much aufheben health-check failure unless the user
;; suppresses it.  Hard-coded for v1; a future `#:depth-bound` keyword
;; can expose it.
(define aufheben-rule-budget 6)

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

(define (compute-base-cases clauses)
  ;; Reachability from a clause's prems back to the input `clauses`.
  ;; A prem's `mk-clauses` thunk returns the list of clauses for the
  ;; sub-judgment; two prems referencing the same judgment produce
  ;; eq?-identical thunks, so we use eq? on the thunk to compare.
  (define target-thunks
    ;; Crude fingerprint: the *list of clauses* itself isn't returned
    ;; by any prem; what's returned is via `(prem-mk-clauses p)`.  So
    ;; we identify "same as us" by checking whether the thunk produces
    ;; the same clause list (eq?).  Cheap: just call the thunks once.
    (let ()
      (define seen (make-hasheq))
      (hash-set! seen clauses #t)
      seen))
  (for/list ([c (in-list clauses)])
    (define recursive?
      (for/or ([p (in-list (clause-prems c))])
        (define prem-clauses ((prem-mk-clauses p)))
        (eq? prem-clauses clauses)))
    (cons c (not recursive?))))

(define (base-clauses partition)
  (for/list ([cell (in-list partition)] #:when (cdr cell)) (car cell)))

;; ------------------------------------------------------------
;; Core: pick a clause, unify, recurse on prems

;; Return a `p*e` whose env extends `env` with the bindings produced
;; by applying some clause from `clauses` to the input pattern.
;; Calls aufheben-draw to pick the rule and its sub-derivations.
(define (run-clauses lang clauses input-pat env budget)
  (define partition (classify-clauses clauses))
  (define avail
    (cond
      [(positive? budget) clauses]
      [else (base-clauses partition)]))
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
    [(not p*e1)
     ;; This rule's conclusion / where-clauses don't match the caller;
     ;; reject and let the runner skip this test case.
     (aufheben-assume #f)]
    [else
     ;; Process the clause's prems sequentially, threading env.
     (for/fold ([acc-env (p*e-e p*e1)])
               ([p (in-list (clause-prems clause-fresh))])
       (define sub-clauses ((prem-mk-clauses p)))
       (define sub-input (prem-pat p))
       (define sub-result
         (run-clauses lang sub-clauses sub-input acc-env (sub1 budget)))
       sub-result)]))

;; jf->aufheben-generator returns a compound aufheben generator that
;; produces a ground term matching `input-pat`, suitable for handing
;; to redex-check's property machinery.
;;
;; Mirrors search.rkt's `search/next` flow: alpha-rename the input
;; pattern's variables (so multiple test cases use disjoint names),
;; run the rule-walking expansion, then unify the fresh pattern
;; against `'any` to coerce remaining nt placeholders into ground
;; values (`pat->term` requires fully bound nts).
(define (jf->aufheben-generator lang clauses input-pat budget)
  (make-compound-generator
   (lambda ()
     ;; Parameterize the rg.rkt decision unit to aufheben's source so
     ;; that leaf grounding (when `pat->term` encounters an unbound
     ;; non-terminal and falls through to `gen-term` from jdg-gen.rkt)
     ;; consumes from the same choice sequence Hypothesis is shrinking.
     ;; Without this the leaves come from Racket's PRNG and
     ;; `(valid (pair n_1 n_2))` shrinks to arbitrary numbers like
     ;; `(pair 6 1)` instead of the structural minimum.
     (parameterize ([generation-decisions aufheben-decisions@])
       (define fresh-pat
         (parameterize ([unique-name-nums 0])
           (fresh-pat-vars input-pat (make-hash))))
       (define final-env
         (run-clauses lang clauses fresh-pat empty-env budget))
       (define grounded
         (unify fresh-pat 'any final-env lang))
       (cond
         [(not-failed? grounded)
          (define ground
            (pat->term lang (p*e-p grounded) (p*e-e grounded)))
          (cond
            [(not-failed? ground) ground]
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
