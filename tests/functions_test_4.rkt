;; 1. A function that takes another function and applies it twice
(define (apply-twice [f : (Integer -> Integer)] [x : Integer]) : Integer
  (f (f x)))

;; 2. Mutually recursive functions!
(define (is-even [n : Integer]) : Boolean
  (if (eq? n 0) 
      #t 
      (is-odd (- n 1))))

(define (is-odd [n : Integer]) : Boolean
  (if (eq? n 0) 
      #f 
      (is-even (- n 1))))

;; 3. A standard math function
(define (double [x : Integer]) : Integer
  (+ x x))

;; 4. A function that orchestrates all of the above
(define (manipulate [f : (Integer -> Integer)] [n : Integer]) : Integer
  (if (is-even n)
      (apply-twice f n)
      (f n)))

;; Main expression
(+ (manipulate double 4) (manipulate double 5))