;; Normal functions to force caller-saved registers and local variables
;; to be spilled or saved across the call boundary.
(define (addmagic [x : Integer] [y : Integer]) : Integer
  (+ x y))

(define (submagic [x : Integer] [y : Integer]) : Integer
  (- x y))

(define (evenloop [n : Integer] [state : (Vector Integer Integer)]) : Integer
  (if (eq? n 0)
      (vector-ref state 0)
      (let ([val1 (addmagic (vector-ref state 0) 1)])
        (let ([val2 (addmagic (vector-ref state 1) 1)])
           ;; Allocates a new vector on the heap AND performs a tail call
           (oddloop (- n 1) (vector val1 val2))))))

(define (oddloop [n : Integer] [state : (Vector Integer Integer)]) : Integer
  (if (eq? n 0)
      (vector-ref state 0)
      (let ([val1 (submagic (vector-ref state 0) 1)])
        (let ([val2 (addmagic (vector-ref state 1) 1)])
           ;; Allocates a new vector on the heap AND performs a tail call
           (evenloop (- n 1) (vector val1 val2))))))

;; Start the loop with 10,000 iterations to force Garbage Collection.
;; The first element starts at 30. 
;; Even adds 1, Odd subtracts 1. Net change = 0.
(let ([init (vector 30 0)])
  (evenloop 10000 init))