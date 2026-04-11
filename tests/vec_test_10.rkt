(let ([a (vector 10 20)])
  (let ([b (vector 100 200)])
    (let ([c (vector 1000 2000)])
      (let ([curr a])
        (let ([i 0])
          (let ([sum 0])
            (begin
              (while (< i 10)
                (begin
                  (set! sum (+ sum (vector-ref curr 0)))
                  (if (eq? curr a)
                      (begin
                        (vector-set! a 0 (+ (vector-ref a 0) 1))
                        (set! curr b))
                      (if (eq? curr b)
                          (begin
                            (vector-set! b 0 (+ (vector-ref b 0) 10))
                            (set! curr c))
                          (begin
                            (vector-set! c 0 (+ (vector-ref c 0) 100))
                            (set! curr a))))
                  (set! i (+ i 1))))
              ;; Add up the loop sum and the un-mutated 1st index of all vectors
              (- 5900 (+ sum (+ (vector-ref a 1) (+ (vector-ref b 1) (vector-ref c 1))))))))))))