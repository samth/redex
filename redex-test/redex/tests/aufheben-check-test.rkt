#lang racket

(require redex/reduction-semantics
         redex/private/generate-term
         (for-syntax racket/base))

;; Tests for the #:aufheben strategy of redex-check.
;;
;; These tests require the hegel-core server; a first run may take
;; several seconds while `uv` fetches the server.

(define-language L
  (e ::= (e e) x (λ (x) e) number)
  (x ::= variable-not-otherwise-mentioned))

;; ---------- Passing properties ----------

(define (test-1:passing-property)
  (define result
    (redex-check L e #:aufheben #t #:attempts 20))
  (unless (eq? result #t)
    (error 'test-1 "expected #t from passing property, got ~v" result)))

;; ---------- Failing properties produce a shrunk counterexample ----------

(define (term-size t)
  (cond
    [(list? t) (+ 1 (apply + (map term-size t)))]
    [else 1]))

(define (test-2:failing-shrinks)
  (define found
    (with-handlers ([exn:fail:redex:test?
                     (lambda (e) (exn:fail:redex:test-term e))])
      (redex-check L e #:aufheben (not (pair? (term e))) #:attempts 50)
      (error 'test-2 "expected failure, but property passed")))
  (unless (pair? found)
    (error 'test-2 "expected a pair term, got ~v" found))
  (unless (<= (term-size found) 10)
    (error 'test-2 "expected small shrunk term, got ~v (size ~a)"
           found (term-size found))))

;; ---------- Pattern shapes ----------

(define (test-3:number-pattern)
  (redex-check L number #:aufheben (number? (term number)) #:attempts 20))

(define (test-4:list-pattern)
  (redex-check L (e ...) #:aufheben (list? (term (e ...))) #:attempts 20))

;; ---------- Keyword rejections ----------

(define (test-5:attempt-size-rejected)
  (with-handlers ([exn:fail:syntax?
                   (lambda (_) (void))])
    (eval '(redex-check L e #:aufheben #t
                        #:attempt-size (lambda (n) 3)))
    (error 'test-5 "expected syntax error for #:attempt-size + #:aufheben")))

(define (test-6:keep-going-rejected)
  (with-handlers ([exn:fail:syntax?
                   (lambda (_) (void))])
    (eval '(redex-check L e #:aufheben #t #:keep-going? #t))
    (error 'test-6 "expected syntax error for #:keep-going? + #:aufheben")))

(define (test-7:ad-hoc-conflict)
  (with-handlers ([exn:fail:syntax?
                   (lambda (_) (void))])
    (eval '(redex-check L e #:ad-hoc #:aufheben #t))
    (error 'test-7 "expected syntax error combining strategies")))

;; ---------- Run ----------

(define (run-all)
  (displayln "test 1: passing property")
  (test-1:passing-property)
  (displayln "test 2: failing property shrinks")
  (test-2:failing-shrinks)
  (displayln "test 3: number pattern")
  (test-3:number-pattern)
  (displayln "test 4: list pattern")
  (test-4:list-pattern)
  (displayln "test 5: #:attempt-size rejected")
  (test-5:attempt-size-rejected)
  (displayln "test 6: #:keep-going? rejected")
  (test-6:keep-going-rejected)
  (displayln "test 7: #:ad-hoc conflict rejected")
  (test-7:ad-hoc-conflict)
  (displayln "all aufheben-check tests passed"))

(run-all)
