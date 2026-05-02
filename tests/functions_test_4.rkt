;; 1. A function that takes another function and applies it twice
(define (applytwice [f : (Integer -> Integer)] [x : Integer]) : Integer
  (f (f x)))

;; 2. Mutually recursive functions!
(define (iseven [n : Integer]) : Boolean
  (if (eq? n 0) 
      #t 
      (isodd (- n 1))))

(define (isodd [n : Integer]) : Boolean
  (if (eq? n 0) 
      #f 
      (iseven (- n 1))))

;; 3. A standard math function
(define (double [x : Integer]) : Integer
  (+ x x))

;; 4. A function that orchestrates all of the above
(define (manipulate [f : (Integer -> Integer)] [n : Integer]) : Integer
  (if (iseven n)
      (applytwice f n)
      (f n)))

;; Main expression
(+ (manipulate double 4) (manipulate double 5))