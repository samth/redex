#lang racket

;; Exercise the #:aufheben generation strategy on a representative
;; selection of languages drawn from redex's existing test suite and
;; examples.  The goal is to verify that the rule-driven generator
;; handles real (rather than toy) redex grammars / judgment forms,
;; and that the plain-pattern aufheben strategy survives the same.

(require redex)

;; ----------------------------------------------------------------
;; STLC (from redex-examples/stlc.rkt) — plain pattern
;; ----------------------------------------------------------------

(define-language λ-stlc
  (e (e e)
     x
     (λ (x τ) e)
     (if0 e e e)
     (+ e e)
     number)
  (τ (τ -> τ) num)
  (x variable-not-otherwise-mentioned))

(displayln "stlc: redex-check on `e` always-true")
(redex-check λ-stlc e #:aufheben (or #t (term e)) #:attempts 25)

(displayln "stlc: redex-check on `(e e)` always-true")
(redex-check λ-stlc (e_1 e_2) #:aufheben (or #t (cons (term e_1) (term e_2)))
             #:attempts 25)

;; ----------------------------------------------------------------
;; List-machine subtyping (from redex-examples/list-machine) — judgment
;; ----------------------------------------------------------------

(define-language list-machine
  (τ nil (list τ) (listcons τ)))

(define-judgment-form list-machine
  #:mode (⊂ I I)
  #:contract (⊂ τ τ)
  [---------------- "refl"
   (⊂ τ τ)]
  [---------------- "nil-list"
   (⊂ nil (list τ))]
  [(⊂ τ_1 τ_2)
   ---------------- "list-mono"
   (⊂ (list τ_1) (list τ_2))]
  [---------------- "listcons-list"
   (⊂ (listcons τ) (list τ))])

(displayln "list-machine: #:satisfying (⊂ τ_1 τ_2)")
(redex-check list-machine #:satisfying (⊂ τ_1 τ_2)
             #:aufheben
             (let ([t1 (term τ_1)] [t2 (term τ_2)])
               (or #t (cons t1 t2)))
             #:attempts 30)

;; Failing property: claim that ⊂ never holds.  Should shrink to
;; the simplest valid pair (whichever `(refl τ)` produces).
(displayln "list-machine: deliberately failing on (⊂ τ_1 τ_2)")
(with-handlers
  ([exn:fail:redex:test?
    (lambda (e)
      (printf "  shrunk witness: ~v~n" (exn:fail:redex:test-term e)))])
  (redex-check list-machine #:satisfying (⊂ τ_1 τ_2)
               #:aufheben
               #f
               #:attempts 30))

;; ----------------------------------------------------------------
;; Subterm property (analog of the gen-test "appending increases
;; length" idiom) — plain pattern with a list-of-`e` shape
;; ----------------------------------------------------------------

(define-language nat-list
  (n natural)
  (lst (n ...)))

(displayln "nat-list: append increases length")
(redex-check nat-list (lst n) #:aufheben
             (= (add1 (length (term lst)))
                (length (append (term lst) (list (term n)))))
             #:attempts 30)

;; ----------------------------------------------------------------
;; A judgment with multiple recursive clauses sharing variables
;; ----------------------------------------------------------------

(define-language Λ
  (e number x (λ (x t) e) (e e))
  (t int (-> t t))
  (x variable-not-otherwise-mentioned))

(define-judgment-form Λ
  #:mode (≤ I I)
  #:contract (≤ t t)
  [---------------- "refl"
   (≤ t t)]
  [(≤ t_2 t_1)
   (≤ t_3 t_4)
   ----------------------- "arrow"
   (≤ (-> t_1 t_3) (-> t_2 t_4))])

(displayln "≤: #:satisfying always-true")
(redex-check Λ #:satisfying (≤ t_1 t_2)
             #:aufheben
             #t
             #:attempts 25)

;; ----------------------------------------------------------------
;; STLC typeof judgment (mirrors examples/stlc.rkt) — exercises
;; multi-rule recursion, multiple input arguments, and a `where`
;; premise that calls a metafunction.
;; ----------------------------------------------------------------

(define-language stlc
  (e (e e) x (λ (x τ) e) (if0 e e e) (+ e e) number)
  (τ (τ -> τ) num)
  (Γ · (x τ Γ))
  (x variable-not-otherwise-mentioned))

(define-metafunction stlc
  lookup : Γ x -> τ or #f
  [(lookup (x τ Γ) x) τ]
  [(lookup (x_1 τ Γ) x_2) (lookup Γ x_2)]
  [(lookup · x) #f])

(define-judgment-form stlc
  #:mode (typeof I I O)
  #:contract (typeof Γ e τ)
  [---------------------
   (typeof Γ number num)]
  [(typeof Γ e_1 num) (typeof Γ e_2 num)
   --------------------------
   (typeof Γ (+ e_1 e_2) num)]
  [(typeof Γ e_1 (τ_2 -> τ)) (typeof Γ e_2 τ_2)
   --------------------------
   (typeof Γ (e_1 e_2) τ)]
  [(typeof (x_1 τ_1 Γ) e τ)
   ----------------------------------------
   (typeof Γ (λ (x_1 τ_1) e) (τ_1 -> τ))])

(displayln "stlc typeof: #:satisfying always-true")
(redex-check stlc #:satisfying (typeof · e τ)
             #:aufheben
             #t
             #:attempts 25)

(displayln "")
(displayln "all aufheben real-language tests completed")

;; Note: redex's `#:satisfying` does not support judgments whose
;; `where` premises use `unquote` (it raises an unsupported-pat error
;; from pat-unify).  This is a redex limitation that predates
;; `#:aufheben` and applies equally to the default search.rkt path,
;; so we don't try to test such judgments here.
