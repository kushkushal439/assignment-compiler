(define (sum8 [a : Integer] [b : Integer] [c : Integer] [d : Integer] [e : Integer] [f : Integer] [g : Integer] [h : Integer]) : Integer
  (+ a (+ b (+ c (+ d (+ e (+ f (+ g h))))))))

(define (tailsum [n : Integer] [acc : Integer]) : Integer
  (if (eq? n 0)
      acc
      (tailsum (- n 1) (+ acc n))))

(define (mutatevec [v : (Vector Integer Integer)]) : Integer
  (let ([sum 0])
    (begin
      (set! sum (+ sum (vector-ref v 0)))
      (vector-set! v 0 (+ (vector-ref v 0) 10))      
      (set! sum (+ sum (vector-ref v 1)))
      (vector-set! v 1 (+ (vector-ref v 1) 10))      
      sum)))

(define (applyop [op : (Integer Integer -> Integer)] [x : Integer] [y : Integer]) : Integer
  (op x y))

(define (customadd [x : Integer] [y : Integer]) : Integer
  (let ([x (+ x y)]) 
    x))

(let ([v1 (vector 5 10)])
  (let ([res1 (sum8 1 2 3 4 5 6 7 8)])
    (let ([res2 (tailsum 10 0)])
      (let ([res3 (mutatevec v1)])
        (let ([res4 (applyop customadd res1 res2)])
          (- (+ res4 (+ res3 (vector-ref v1 0))) 100))))))