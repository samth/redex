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

;; do-unification with head-pat unified BEFORE the disequality
;; constraints. The stock `do-unification` (search.rkt) processes
;; `dqs` first, but in our top-down generation flow that means a
;; replace clause's "(dqn … (list let …))" ≠ "(dqn … (list λ …))"
;; check runs while the input is still a bag of unbound names — and
;; pat-unify's `disunify` reports "fail" rather than "indeterminate"
;; when it can't prove the patterns disjoint. Doing the head unify
;; first concretizes the input, after which the very same dqs trivially
;; succeed. Same eqs/dqs/head-pat ingredients, just a different order.
(define (do-unification/head-first clse input env)
  (match-define (clause head-pat eq/dqs prems lang name) clse)
  (define-values (eqs dqs) (partition eqn? eq/dqs))
  (define head-p*e (unify input head-pat env lang))
  (cond
    [(not (not-failed? head-p*e))
     (when (getenv "AUF_DEBUG_HEAD")
       (eprintf "HEAD-FAIL ~a head: ~v~n  input: ~v~n" name head-pat input)
       (define eqs (env-eqs env))
       (define (deep-resolve p [hops 0])
         (cond
           [(>= hops 10) p]
           [else
            (match p
              [`(name ,id ,_)
               (define c (hash-ref eqs (lvar id) #f))
               (cond
                 [(not c) p]
                 [(lvar? c) (deep-resolve `(name ,(lvar-id c) any) (add1 hops))]
                 [else c])]
              [_ p])]))
       (match input
         [`(list ,a ,b)
          (eprintf "    input[0] resolved: ~v~n" (deep-resolve a))
          (eprintf "    input[1] resolved: ~v~n" (deep-resolve b))
          (match a
            [`(list ,a0 ,a1 ,a2)
             (eprintf "      input[0][0]: ~v~n" (deep-resolve a0))
             (eprintf "      input[0][1]: ~v~n" (deep-resolve a1))
             (eprintf "      input[0][2]: ~v~n" (deep-resolve a2))]
            [_ (void)])]
         [_ (void)]))
     #f]
    [else
     (define env-after-dqs
       (let loop ([e (p*e-e head-p*e)] [dqs dqs])
         (match dqs
           ['() e]
           [(cons (dqn ps lhs rhs) rest)
            (define u-res (disunify ps lhs rhs e lang))
            (and u-res (loop u-res rest))])))
     (cond
       [(not env-after-dqs)
        (when (getenv "AUF_DEBUG_HEAD")
          (eprintf "DQ-FAIL ~a~n" name))
        #f]
       [else
        (let loop ([e env-after-dqs] [eqs eqs])
          (match eqs
            ['() (p*e (p*e-p head-p*e) e)]
            [(cons (eqn lhs rhs) rest)
             (define u-res (unify lhs rhs e lang))
             (cond
               [(not (not-failed? u-res))
                (when (getenv "AUF_DEBUG_HEAD")
                  (eprintf "EQ-FAIL ~a: lhs=~v rhs=~v~n" name lhs rhs))
                #f]
               [else (loop (p*e-e u-res) rest)])]))])]))

(provide jf->aufheben-generator
         mf->aufheben-generator
         aufheben-rule-budget
         aufheben-recursive-bias-flips
         aufheben-rule-trace
         aufheben-search-fuel)

;; Optional tracing hook for diagnostics. When set to a procedure, it
;; is called once per rule-pick or unification failure with:
;;   ('pick judgment-name n-clauses n-avail phase clause)
;;   ('unify-fail judgment-name clause input-pat)
;; where `phase` is one of 'base, 'recursive, 'only and `clause` is the
;; redex `clause` struct (use `clause-head-pat`, etc., to inspect).
(define aufheben-rule-trace (make-parameter #f))

(define (trace! . args)
  (define cb (aufheben-rule-trace))
  (when cb (apply cb args)))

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

;; Clause lists are often fresh on each call (see
;; `clauses-fingerprint`), so a strong table would keep every one alive
;; for the life of the process.  Ephemeron entries go away with their
;; key, even though each cached result refers to that key.
(define base-case-cache (make-ephemeron-hasheq))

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

;; Per-attempt search budget — bounds total clauses tried during
;; backward search. Without this cap, deep derivations whose prems
;; can each fan out by BREADTH-CAP^depth can take O(seconds) per
;; attempt, killing iteration speed. The cap effectively says "spend
;; at most this much per attempt; if you can't find a derivation in
;; that budget, give up (Hypothesis re-rolls)."
(define aufheben-search-fuel (make-parameter 10000))
(define current-fuel (make-parameter #f))

(define (consume-fuel!)
  (define c (current-fuel))
  (when c
    (define n (unbox c))
    (cond
      [(<= n 0) #f]
      [else (set-box! c (sub1 n)) #t])))

(define (fuel-exhausted?)
  (define c (current-fuel))
  (and c (<= (unbox c) 0)))

;; ------------------------------------------------------------
;; Shape-compatibility filter: a cheap, depth-bounded structural
;; check answering "could this clause's head-pat possibly unify with
;; this input?". Used to prune clearly-incompatible rules from each
;; bucket before the random pick — without this, shape-determined
;; judgments like tc-up generate mostly discards.
;;
;; Pat shapes (per pat-unify.rkt):
;;   `(nt ,var)` — non-terminal placeholder
;;   `(list ,pat ...)` — explicit list
;;   `(name ,var ,pat)` — bound name (after unify, ,pat is `(bound)`)
;;   atom (any/number/integer/.../symbol/literal)
;;   compiled patterns may include `cstr`, `mismatch-name`, etc. —
;;   we conservatively call those compatible.

(define MAX-FILTER-DEPTH 6)

(define ((named-prefab? sym) v)
  (and (struct? v)
       (let ([k (prefab-struct-key v)])
         (or (eq? k sym)
             (and (pair? k) (eq? (car k) sym))))))

(define (resolve-pat p eqs)
  ;; Follow the lvar chain for `(name id _)` until we hit a value or a
  ;; dead end. pat-unify uses a path-compressed union-find so chains are
  ;; usually short, but always bounded — bail at 32 hops anyway to be
  ;; defensive against any cycle a malformed env could introduce.
  (match p
    [`(name ,id ,_)
     (let loop ([id id] [hops 0])
       (cond
         [(>= hops 32) p]
         [else
          (define cell (hash-ref eqs (lvar id) #f))
          (cond
            ;; Not in env — return whatever this `name` form was so the
            ;; outer matcher can treat it as "unconstrained".
            [(not cell) (if (eq? id (match p [`(name ,id0 ,_) id0])) p
                            ;; The chain pointed to an unbound var —
                            ;; treat it like a fresh name.
                            `(name ,id any))]
            [(lvar? cell) (loop (lvar-id cell) (add1 hops))]
            [else cell])]))]
    [_ p]))

;; Conservative whitelist of NTs whose productions are atomic — used
;; both as a shape-filter sharpener and as the trigger for the
;; "use-from-context" constraint propagator below. A real NT-aware
;; analysis would consult the language's nt-rhs metadata; until then
;; this whitelist covers the leaf NTs in the standard models.
(define (leaf-nt? sym)
  (memq sym '(x y z r variable variable-not-otherwise-mentioned
                number integer natural real
                c0 c1 boolean)))

(define (head-shape-compatible? head-pat input-pat env)
  (define eqs (env-eqs env))
  ;; A head pat `(name _ (nt N))` constrains the input to belong to NT
  ;; N. We can't fully model Redex's NT lattice from here, but we *can*
  ;; rule out the common shape mismatch where the head expects a leaf
  ;; NT (e.g. `x` for variable, `c0`/`c1` for constants, `int` for
  ;; primitive) and the input is bound to a structured `(list ...)`. A
  ;; structured pat is never a variable or atomic NT value, so even
  ;; without language access we can reject this case.
  (define (structured-cstr? v)
    (match v
      [`(cstr ,_ (list . ,_)) #t]
      [_ #f]))
  (let loop ([h head-pat] [i input-pat] [depth 0])
    (cond
      [(>= depth MAX-FILTER-DEPTH) #t]
      [else
       (define i* (resolve-pat i eqs))
       (match* (h i*)
         ;; Sharper: head says `(name _ (nt LEAF))` and input resolves
         ;; to a structured `(cstr _ (list …))` — incompatible.
         [(`(name ,_ (nt ,(? leaf-nt? n))) (? structured-cstr?)) #f]
         ;; And the converse: head insists on a structured `(list …)`
         ;; constructor but input has been ground to a leaf NT (e.g. a
         ;; var-typed name). A `(let …)` head can't unify with the
         ;; literal NT `x` (variable).
         [(`(list . ,_) `(nt ,(? leaf-nt? n))) #f]
         [(`(list . ,_) `(name ,_ (nt ,(? leaf-nt? n)))) #f]
         ;; head-pat side is a binder/nt/wildcard — could match anything
         [(`(name ,_ ,inner) _) (loop inner i* (add1 depth))]
         [(`(nt ,_) _) #t]
         [('any _) #t]
         [(_ 'any) #t]
         ;; input side is a binder/nt/wildcard — could match anything,
         ;; UNLESS we already know head requires a list structure and
         ;; the input nt is a leaf-only NT (handled above).
         [(_ `(name ,_ ,_)) #t]
         [(_ `(nt ,_)) #t]
         ;; uninstantiated lvar — could match anything
         [(_ (? (named-prefab? 'uninstantiated))) #t]
         ;; bound marker by itself - shouldn't appear standalone
         [(_ (? (named-prefab? 'bound))) #t]
         ;; cstr wraps a pat* with a type constraint — for shape
         ;; filtering, recurse into the wrapped pat (drop the cstr).
         [(`(cstr ,_ ,h-inner) _) (loop h-inner i* depth)]
         [(_ `(cstr ,_ ,i-inner)) (loop h i-inner depth)]
         ;; both lists — recurse element-wise (must agree on length)
         [(`(list ,h-elts ...) `(list ,i-elts ...))
          (and (= (length h-elts) (length i-elts))
               (for/and ([he (in-list h-elts)]
                         [ie (in-list i-elts)])
                 (loop he ie (add1 depth))))]
         ;; one list, one not — incompatible
         [(`(list . ,_) _) #f]
         [(_ `(list . ,_)) #f]
         ;; both literals — must be equal
         [(_ _) (equal? h i*)])])))

;; ------------------------------------------------------------
;; Prem-aware filtering: a clause whose head-pat unifies fine can
;; still be a guaranteed dead end if its own premises (typically
;; where-clauses compiled to metafunction calls) cannot apply for the
;; current bound inputs. The dominant case in let-poly-style models is
;; `(where τ (lookup-Γ Γ x))` when Γ has been fully ground to `·`:
;; lookup-Γ has only one matching clause `(lookup-Γ · x) #f`, and the
;; receiving where-target is then bound to `#f` which never satisfies
;; the τ : σ constraint that follows. Every var-rule pick under an
;; empty Γ therefore burns one whole derivation attempt. We catch
;; this by scanning each candidate clause's prems and rejecting the
;; clause if every shape-compatible mk-clauses entry for the first
;; metafunction-style prem produces `#f` as its result position.
;;
;; A "metafunction-style prem" is one whose prem-pat has the form
;; `(list <input> <result-name>)` where the result-name's matching
;; clauses pin the result position to a literal `#f`. Other prem
;; shapes (judgment forms with multiple I/O positions) are skipped.
;; Build a substitution mapping head-pat's `(name X _)` ids to the
;; corresponding sub-pat in input-pat. This is a structural walk of
;; head-pat / input-pat in lockstep — no unification, no env writes.
;; Names that don't have a positional counterpart (because the input
;; resolves to a leaf or the structure mismatches partway) are simply
;; absent from the map; subst-pat then leaves those occurrences alone.
(define (head-binding-substitution head-pat input-pat env)
  (define eqs (env-eqs env))
  (define out (make-hasheq))
  (let loop ([h head-pat] [i input-pat])
    (define i* (resolve-pat i eqs))
    (match h
      [`(name ,id ,inner)
       (hash-set! out id i*)
       (loop inner i*)]
      [`(list ,h-elts ...)
       (match i*
         [`(list ,i-elts ...)
          (when (= (length h-elts) (length i-elts))
            (for ([he (in-list h-elts)] [ie (in-list i-elts)])
              (loop he ie)))]
         [_ (void)])]
      [_ (void)]))
  out)

(define (subst-pat pat subst)
  (match pat
    [`(name ,id ,inner)
     (define replacement (hash-ref subst id #f))
     (cond
       [replacement replacement]
       [else `(name ,id ,(subst-pat inner subst))])]
    [`(list ,elts ...)
     `(list ,@(for/list ([e (in-list elts)]) (subst-pat e subst)))]
    [_ pat]))

(define (clause-prems-rule-out?-with-subst cl subst env)
  (for/or ([p (in-list (clause-prems cl))])
    (define pat (subst-pat (prem-pat p) subst))
    (cond
      [(metafunc-style-prem? pat)
       (define cs ((prem-mk-clauses p)))
       (cond
         [(null? cs) #f]
         [else
          (define compat
            (for/list ([c (in-list cs)]
                       #:when (head-shape-compatible?
                               (clause-head-pat c) pat env))
              c))
          (and (pair? compat)
               (for/and ([c (in-list compat)])
                 (clause-output-is-false? c)))])]
      [else #f])))

(define (metafunc-style-prem? pat)
  (match pat
    [`(list ,_ ,_) #t]
    [_ #f]))

(define (clause-output-is-false? c)
  (match (clause-head-pat c)
    [`(list ,_ #f) #t]
    [_ #f]))

;; ------------------------------------------------------------
;; Variable-use rules: when a clause has a head-pat position
;; `(name X (nt x))` standing on its own (i.e. directly inside the
;; conclusion's argument list, not nested inside another `list`), it
;; means "this rule fires when the input at this position is a bare
;; variable use". The conventional companion is a sibling Γ-shaped
;; position carrying the bound variables.
;;
;; A literal forward walk picks `X` as a fresh symbol and then runs
;; `(where τ (lookup-Γ Γ X))`, which fails unless `X` happens to be
;; one of Γ's bindings. Probability of that under uniform sampling is
;; ~1/2^(name-length), and even with shrinking pulling toward 'a it
;; only succeeds when *every* nested binder also got 'a. So in models
;; like let-poly-novr, the var rule is structurally constrained to
;; pick from Γ — but the rule-driven walker doesn't know that.
;;
;; The fix below: when the picked clause matches the var-use shape,
;; resolve Γ in env, walk it to extract its variable lvars, and rewrite
;; the post-unification env so that `X` aliases one of those lvars.
;; That makes the where-clause succeed by construction, the same way a
;; backward/constraint-driven generator would have.

;; Generic "use-from-context" constraint propagation. A rule whose
;; head-pat has a top-level `(name X (nt LEAF))` position — where LEAF
;; is a leaf NT (one whose productions are all atomic identifiers,
;; e.g. variable-not-otherwise-mentioned) — names X as a *use* of
;; something of type LEAF. Other top-level positions of the same head
;; that are non-leaf NTs are *contexts* in which a LEAF-typed value
;; might already exist. The convention across many models (typing
;; rules with variable lookup, environment lookup, store lookup, …)
;; is that for the rule to fire, X must equal one of the LEAF-typed
;; lvars buried inside the context.
;;
;; Without this, a literal forward walker draws X freshly via
;; gen:symbol and hopes the metafunction in the where-clause can find
;; a match. It almost never can. By aliasing X to one of the context's
;; LEAF lvars before the prems run, we make the where-clause succeed
;; by construction — and the same single-line draw still feeds
;; Hypothesis's choice sequence so shrinking still works.

(define (deep-resolve p eqs [hops 0])
  (cond
    [(>= hops 32) p]
    [else
     (match p
       [`(name ,id ,_)
        (define c (hash-ref eqs (lvar id) #f))
        (cond
          [(not c) p]
          [(lvar? c) (deep-resolve `(name ,(lvar-id c) any) eqs (add1 hops))]
          [else c])]
       [_ p])]))

;; Find top-level head-pat positions that are `(name X (nt N))`. The
;; head-pat is a `(list <pos> ...)`. Returns a list of (cons id nt).
;; "Top-level" means we don't descend into nested (list …) — those
;; are binder/structure patterns, not free-use positions.
(define (head-pat-top-level-name-positions head-pat)
  (match head-pat
    [`(list . ,positions)
     (for/list ([p (in-list positions)]
                #:when (match p [`(name ,_ (nt ,_)) #t] [_ #f]))
       (match p [`(name ,id (nt ,n)) (cons id n)]))]
    [_ '()]))

;; Walk a pattern and collect every nested `(name id (nt nt-sym))`.
;; Two subtleties we handle:
;;   1. A `(name id …)` whose NT is *declared* as nt-sym in the source
;;      pat counts even if env-resolution would chase id through an
;;      lvar chain that loses the NT annotation. So we check the
;;      *declared* NT first, only resolving past names whose NT
;;      doesn't match.
;;   2. After resolution we can land on another `(name id (nt N))`
;;      form (the chain's terminal in env), so we re-check there too.
;; True for the redex pat shapes that mean "this is a fresh variable
;; / variable name" — regardless of which NT umbrella the cstr wraps
;; them in. A let/λ binder typically lands here because `Γ`'s first
;; slot is conventionally an x-typed name *but* upstream rules thread
;; substitution results through it and the chain terminal can end up
;; as `(cstr (M) (variable-not-in …))` rather than `(cstr (x) …)`.
(define (variable-form? v)
  (match v
    ['variable-not-otherwise-mentioned #t]
    ['variable #t]
    [`(variable-not-in . ,_) #t]
    [`(variable-except . ,_) #t]
    [`(variable-prefix . ,_) #t]
    [_ #f]))

(define (lvar-has-nt? id eqs nt-sym [hops 0])
  ;; Walk an lvar's chain in eqs and check whether its terminal value
  ;; is annotated with the given NT — either via a direct `(nt nt-sym)`,
  ;; a `(cstr (… nt-sym …) _)` wrapper, or any cstr wrapping a known
  ;; variable-form when nt-sym is a variable-typed NT.
  (cond
    [(>= hops 64) #f]
    [else
     (define c (hash-ref eqs (lvar id) #f))
     (cond
       [(not c) #f]
       [(lvar? c) (lvar-has-nt? (lvar-id c) eqs nt-sym (add1 hops))]
       [else
        (match c
          [`(nt ,(== nt-sym)) #t]
          [`(cstr ,nts ,inner)
           (or (memq nt-sym nts)
               ;; If we're looking for a leaf-variable NT and the
               ;; terminal pat IS a variable-form, treat it as a leaf.
               (and (leaf-nt? nt-sym) (variable-form? inner)))]
          [_ #f])])]))

(define (collect-nt-leaves pat eqs nt-sym [hops 0])
  (cond
    [(>= hops 64) '()]
    [else
     (match pat
       [`(name ,id (nt ,(== nt-sym))) (list id)]
       [`(name ,id ,_)
        ;; Check via env: does this lvar's chain land on an entry
        ;; tagged with nt-sym? If so, treat it as a leaf of that NT.
        (cond
          [(lvar-has-nt? id eqs nt-sym) (list id)]
          [else
           (define c (hash-ref eqs (lvar id) #f))
           (cond
             [(not c) '()]
             [(lvar? c)
              (collect-nt-leaves `(name ,(lvar-id c) any)
                                 eqs nt-sym (add1 hops))]
             [else (collect-nt-leaves c eqs nt-sym (add1 hops))])])]
       [`(cstr ,_ ,inner)
        (collect-nt-leaves inner eqs nt-sym (add1 hops))]
       [`(list . ,elts)
        (apply append
               (for/list ([e (in-list elts)])
                 (collect-nt-leaves e eqs nt-sym (add1 hops))))]
       [_ '()])]))

;; Rewrite env so that `from-id`'s chain root points at `to-id`.
;; Walking from-id to its terminal lvar (or a non-lvar value) avoids
;; clobbering an existing chain link — important because do-unification
;; may already have aliased from-id into another lvar, and overwriting
;; that link would orphan whatever else points into the same chain.
(define (alias-lvar e from-id to-id)
  (define eqs (env-eqs e))
  ;; Find from-id's chain root (the last lvar before a value or a
  ;; missing entry). We also short-circuit if the root is already
  ;; to-id, which would create a self-cycle.
  (define (chain-root id seen)
    (cond
      [(hash-ref seen id #f) id]
      [else
       (define c (hash-ref eqs (lvar id) #f))
       (cond
         [(not c) id]
         [(lvar? c) (chain-root (lvar-id c) (hash-set seen id #t))]
         [else id])]))
  (define root (chain-root from-id (hasheq)))
  ;; If to-id reaches root via its chain, aliasing would create a
  ;; cycle — skip in that case.
  (define (reaches? id target seen)
    (cond
      [(eq? id target) #t]
      [(hash-ref seen id #f) #f]
      [else
       (define c (hash-ref eqs (lvar id) #f))
       (cond
         [(lvar? c) (reaches? (lvar-id c) target (hash-set seen id #t))]
         [else #f])]))
  (cond
    [(eq? root to-id) e]                       ; already same chain
    [(reaches? to-id root (hasheq)) e]         ; would cycle
    [else
     (env (hash-set eqs (lvar root) (lvar to-id))
          (env-dqs e))]))

(define (constrain-leaf-uses clause-fresh p*e1)
  ;; For each top-level head-pat position whose nt is a leaf-only NT,
  ;; look for already-existing same-nt lvars inside any of the rule's
  ;; OTHER top-level head-pat positions, and alias the use to one of
  ;; them (drawn through aufheben so Hypothesis sees the choice).
  (define hp (clause-head-pat clause-fresh))
  (define positions (head-pat-top-level-name-positions hp))
  (define leaf-uses
    (for/list ([p (in-list positions)] #:when (leaf-nt? (cdr p))) p))
  (define non-leaf-positions
    (for/list ([p (in-list positions)] #:when (not (leaf-nt? (cdr p)))) p))
  (cond
    [(or (null? leaf-uses) (null? non-leaf-positions)) p*e1]
    [else
     (for/fold ([cur p*e1])
               ([use (in-list leaf-uses)])
       (define use-id (car use))
       (define use-nt (cdr use))
       (define eqs (env-eqs (p*e-e cur)))
       ;; Don't constrain if the use already resolves to a concrete
       ;; value (a literal, a list, a cstr around a list). A name that
       ;; just chains to another name is still "free" for our purposes
       ;; — that's the normal post-unify state where we want to alias.
       (define resolved-use (deep-resolve `(name ,use-id any) eqs))
       (define already-bound?
         (let pickable-form? ([v resolved-use])
           (match v
             [`(name ,_ ,_) #f]
             [`(cstr ,_ ,inner) (pickable-form? inner)]
             [`(nt ,_) #f]
             ;; Generation directives: not yet ground, just say "pick
             ;; one that satisfies this constraint at term-build time".
             ['variable-not-otherwise-mentioned #f]
             ['variable #f]
             [`(variable-except . ,_) #f]
             [`(variable-prefix . ,_) #f]
             [`(variable-not-in . ,_) #f]
             [_ #t])))
       (cond
         [already-bound? cur]
         [else
          (define candidates
            (apply append
                   (for/list ([ctx (in-list non-leaf-positions)])
                     (define ctx-pat
                       (deep-resolve `(name ,(car ctx) any) eqs))
                     (collect-nt-leaves ctx-pat eqs use-nt))))
          ;; Don't pick a candidate that is the use itself (cycles).
          (define filtered
            (for/list ([c (in-list candidates)] #:when (not (eq? c use-id)))
              c))
          (cond
            [(null? filtered) cur]
            [else
             (define i (if (= 1 (length filtered))
                           0
                           (aufheben-draw
                            (gen:sampled-from (range (length filtered))))))
             (define chosen (list-ref filtered i))
             (p*e (p*e-p cur) (alias-lvar (p*e-e cur) use-id chosen))])]))]))

;; ------------------------------------------------------------
;; Core: pick a clause, unify, recurse on prems

;; Return a `p*e` whose env extends `env` with the bindings produced
;; by applying some clause from `clauses` to the input pattern.
;; `budget-map` is a hasheqv from clause-fingerprint to remaining
;; depth for that judgment.
;; Backward-generation: search for a derivation that satisfies the
;; goal. Returns an updated `env` on success or `#f` on local
;; failure, propagating `#f` upward so the caller can try a different
;; rule at its own level.
;;
;; Each pick site does ONE aufheben-draw to choose the *starting*
;; rule, then iterates rotationally through the remaining candidates.
;; If a rule's head-pat unifies and ALL its premises also yield a
;; satisfying derivation, that rule wins. If any premise can't be
;; satisfied (its own recursive search returned #f), we move on to
;; the next rule at this level. The single-draw-per-site discipline
;; preserves the choice-sequence model Hypothesis needs for shrinking,
;; while the rotation through remaining candidates does the local
;; backtracking that makes hard models like let-poly-novr tractable.
(define (run-clauses lang clauses input-pat env budget-map)
  (cond
    [(fuel-exhausted?) #f]
    [else (run-clauses* lang clauses input-pat env budget-map)]))

(define (run-clauses* lang clauses input-pat env budget-map)
  (define our-fp (clauses-fingerprint clauses))
  (define our-budget (judgment-budget budget-map our-fp))
  (define partition (classify-clauses clauses))
  (define base (base-clauses partition))
  (define recursive (recursive-clauses partition))
  (define (clause-ok? c)
    (and (head-shape-compatible? (clause-head-pat c) input-pat env)
         (let ([subst (head-binding-substitution (clause-head-pat c)
                                                 input-pat env)])
           (not (clause-prems-rule-out?-with-subst c subst env)))))
  (define base-ok (filter clause-ok? base))
  (define recursive-ok (filter clause-ok? recursive))
  ;; Order the avail list by recursive-bias preference: when budget
  ;; allows recursion, prefer recursive (with the existing coin-flip
  ;; bias) and fall back to base; otherwise just base. We append all
  ;; viable candidates so backtracking can reach base from a failed
  ;; recursive attempt without paying a separate draw.
  (define ordered-avail
    (cond
      [(and (not (positive? our-budget)) (pair? base-ok)) base-ok]
      [(and (pair? base-ok) (pair? recursive-ok))
       (define flips (aufheben-recursive-bias-flips))
       (define all-false?
         (for/and ([_ (in-range flips)])
           (not (aufheben-draw gen:boolean))))
       (cond
         [all-false? (append base-ok recursive-ok)]
         [else
          (bump-recursive-counter!)
          (append recursive-ok base-ok)])]
      [(pair? recursive-ok) recursive-ok]
      [(pair? base-ok) base-ok]
      [else '()]))
  (define n (length ordered-avail))
  (cond
    [(zero? n) #f]
    [else
     (define start (if (= 1 n)
                       0
                       (aufheben-draw (gen:sampled-from (range n)))))
     ;; Cap per-level breadth. Without a cap, deeply-nested judgments
     ;; (uh chains, subst recursion) explode: trying every rule at
     ;; every level means a per-attempt cost that's the product of
     ;; bucket sizes through the derivation tree. With a small cap
     ;; we still get the "first success wins" benefit of backtracking
     ;; for shape-determined rules (where the head-pat filter has
     ;; already narrowed avail to ~3 candidates), without paying the
     ;; full search cost.
     (define BREADTH-CAP 2)
     (define max-tries (min n BREADTH-CAP))
     (let try-rule ([offset 0])
       (cond
         [(>= offset max-tries) #f]
         [(fuel-exhausted?) #f]
         [else
          (consume-fuel!)
          (define idx (modulo (+ start offset) n))
          (define raw-clause (list-ref ordered-avail idx))
          (define clause-fresh (fresh-clause-vars raw-clause))
          (define p*e1-raw (do-unification clause-fresh input-pat env))
          (define p*e1
            (and p*e1-raw (constrain-leaf-uses clause-fresh p*e1-raw)))
          (cond
            [(not p*e1)
             (trace! 'unify-fail (clause-name raw-clause)
                     raw-clause input-pat)
             (try-rule (add1 offset))]
            [else
             (trace! 'pick (clause-name raw-clause)
                     (length clauses) (length ordered-avail) 'avail
                     raw-clause)
             (define result
               (let prem-loop ([prems (clause-prems clause-fresh)]
                               [acc-env (p*e-e p*e1)])
                 (cond
                   [(null? prems) acc-env]
                   [else
                    (define p (car prems))
                    (define sub-clauses ((prem-mk-clauses p)))
                    (define sub-input (prem-pat p))
                    (define sub-fp (clauses-fingerprint sub-clauses))
                    (define sub-budget-map
                      (cond
                        [(equal? sub-fp our-fp)
                         (set-judgment-budget
                          budget-map our-fp (sub1 our-budget))]
                        [else budget-map]))
                    (define sub-env
                      (run-clauses lang sub-clauses sub-input
                                   acc-env sub-budget-map))
                    (cond
                      [(not sub-env) #f]
                      [else (prem-loop (cdr prems) sub-env)])])))
             (cond
               [result result]
               [else (try-rule (add1 offset))])])]))]))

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

;; Is some variable in `eqs` bound, directly or through the structure
;; of its pattern, to a pattern that contains itself?  Such a binding
;; stands for an infinite term, and `pat->term` recurses on it until
;; memory runs out.
(define (cyclic-env? eqs)
  (for/or ([(k v) (in-hash eqs)])
    (and (lvar? k)
         (pattern-mentions? eqs v (lvar-id k)))))

;; Does pattern `p` refer to variable `target`, following bindings?
(define (pattern-mentions? eqs p target)
  (let loop ([p p] [seen (hasheq)])
    (match p
      [(lvar x)
       (or (eq? x target)
           (and (not (hash-ref seen x #f))
                (loop (hash-ref eqs (lvar x) #f) (hash-set seen x #t))))]
      [`(name ,x ,sub)
       (or (eq? x target)
           (and (not (hash-ref seen x #f))
                (or (loop (hash-ref eqs (lvar x) #f) (hash-set seen x #t))
                    (loop sub seen))))]
      [(? pair?) (for/or ([q (in-list p)]) (loop q seen))]
      [_ #f])))

;; Test cases rejected because their environment was cyclic.
(define cyclic-rejections (box 0))
(provide cyclic-rejections)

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
     (define fuel (box (aufheben-search-fuel)))
     ;; Fresh-name numbering starts at 0 for every test case and covers
     ;; the whole generation, not only the input renaming: the names
     ;; decide how unification links variables, so numbering that
     ;; carried over from earlier test cases would make replaying the
     ;; same choices take a different path.
     (parameterize ([generation-decisions aufheben-decisions@]
                    [recursive-pick-counter rec-counter]
                    [current-fuel fuel]
                    [unique-name-nums 0])
       (define fresh-pat
         (fresh-pat-vars input-pat (make-hash)))
       (define final-env
         (run-clauses lang clauses fresh-pat empty-env (hash)))
       (when (not final-env) (aufheben-assume #f))
       (define grounded
         (unify fresh-pat 'any final-env lang))
       (cond
         [(and (not-failed? grounded) (cyclic-env? (env-eqs (p*e-e grounded))))
          (set-box! cyclic-rejections (add1 (unbox cyclic-rejections)))
          (aufheben-assume #f)]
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
