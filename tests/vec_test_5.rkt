(let ([v1 (vector 10 20)])
  (let ([v2 (vector 30 40)])
    (let ([matrix (vector v1 v2)])
      (begin
        (vector-set! (vector-ref matrix 0) 1 100)
        (vector-set! v2 0 200)
        (- 322 (+ (vector-ref (vector-ref matrix 0) 1)
           (+ (vector-ref (vector-ref matrix 1) 0)
              (vector-length matrix))))))))