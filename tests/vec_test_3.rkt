(let ([x 3])
  (let ([v (vector x 
                   (begin (set! x (+ x 1)) x) 
                   (begin (set! x (+ x 1)) x))])
    (+ (vector-ref v 0) 
       (+ (vector-ref v 1) (vector-ref v 2)))))