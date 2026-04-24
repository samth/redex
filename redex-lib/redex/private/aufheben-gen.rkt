#lang racket/base

;; Aufheben/hegel-core-driven generation for redex-check.
;;
;; Exports a `decisions^` unit (see rg.rkt) whose implementations pull
;; each random choice from the aufheben server via `aufheben-draw`.
;; The caller parameterizes `generation-decisions` to this unit and
;; calls redex's existing `compile` from `rg.rkt`; the returned
;; generator then drives all of its choices through hegel-core's
;; choice sequence, giving us automatic shrinking.
;;
;; `aufheben-draw` reads its per-invocation state from parameters set
;; up by `call-in-test-invocation` (invoked internally by
;; `run-aufheben-test`).  It is an error to call the decision functions
;; outside such a context.

(require racket/unit
         racket/dict
         "rg.rkt"
         aufheben/runner)

(provide aufheben-decisions@)

;; ---------- Individual decisions ----------
;;
;; Each decision mirrors its counterpart in `random-decisions@` but
;; replaces the Racket-RNG source with an `aufheben-draw` from an
;; aufheben primitive generator.  The bytes consumed by these draws
;; become part of the choice sequence Hypothesis shrinks.

;; Redex variables: lowercase-letter-prefix plus arbitrary-string
;; suffix, so ordinary names like `a`, `xyz`, `a1b` are common and
;; shrinking minimizes to a single lowercase letter such as `a`.  We
;; don't use aufheben's general `gen:symbol` directly because its
;; second branch (arbitrary strings, including empty) wins the
;; shrinker tie-break and produces ugly `|...|`-escaped values.
(define alpha-letter-gen
  (gen:regex "[a-z]" #:fullmatch #t))

(define nice-variable-gen
  (gen:map
   (gen:tuple alpha-letter-gen (gen:string #:max-size 11))
   (lambda (p) (string->symbol (string-append (car p) (cadr p))))))

(define (aufheben-pick-variable _lits _attempt)
  (aufheben-draw nice-variable-gen))

(define (aufheben-pick-string _lits _attempt)
  (aufheben-draw (gen:string #:max-size 15)))

(define (aufheben-pick-number _attempt)
  (aufheben-draw gen:number))

(define (aufheben-pick-natural _attempt)
  (aufheben-draw gen:natural))

(define (aufheben-pick-integer _attempt)
  (aufheben-draw gen:integer))

(define (aufheben-pick-real _attempt)
  (aufheben-draw gen:real))

(define (aufheben-pick-boolean _attempt)
  (aufheben-draw gen:boolean))

;; pick-sequence-length is called by the list-repeat handler in rg.rkt
;; with the current `size` budget.  We pick a length in [0, size] so
;; that shrinking length toward 0 produces shorter lists.
(define (aufheben-pick-sequence-length size)
  (aufheben-draw (gen:integer-in 0 (max 0 size))))

;; `pick-nts` in rg.rkt's random decisions is identity (return all
;; productions); selection happens later in `pick-from-list`, which
;; uses `generator-random`.  We can't intercept `pick-from-list`, so
;; instead we pick the production here and return a one-element list.
;; `pick-from-list`'s length-1 special case means it won't consume any
;; randomness after us.
(define (aufheben-pick-nts productions)
  (define n (length productions))
  (cond
    [(= n 0) '()]
    [(= n 1) productions]
    [else
     (define idx (aufheben-draw (gen:integer-in 0 (sub1 n))))
     (list (list-ref productions idx))]))

;; `pick-any` (rg.rkt:57) chooses between drawing from the user's
;; language non-terminals or falling back to the built-in `sexp`
;; grammar.  We flip a biased coin and then pick an nt by index.
(define (aufheben-pick-any lang sexp)
  (define nts (rg-lang-non-cross lang))
  (define nt-count (and nts (dict-count nts)))
  (cond
    [(or (not nt-count) (zero? nt-count))
     (values sexp 'sexp)]
    [(aufheben-draw gen:boolean)
     (define names (dict-map nts (lambda (nt _) nt)))
     (define idx (aufheben-draw (gen:integer-in 0 (sub1 (length names)))))
     (values lang (list-ref names idx))]
    [else
     (values sexp 'sexp)]))

;; ---------- Decisions unit ----------

(define-unit aufheben-decisions@
  (import)
  (export decisions^)
  (define (next-variable-decision) aufheben-pick-variable)
  (define (next-number-decision) aufheben-pick-number)
  (define (next-natural-decision) aufheben-pick-natural)
  (define (next-integer-decision) aufheben-pick-integer)
  (define (next-real-decision) aufheben-pick-real)
  (define (next-boolean-decision) aufheben-pick-boolean)
  (define (next-non-terminal-decision) aufheben-pick-nts)
  (define (next-sequence-decision) aufheben-pick-sequence-length)
  (define (next-any-decision) aufheben-pick-any)
  (define (next-string-decision) aufheben-pick-string))
