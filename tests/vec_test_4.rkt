(let ([i 0])
  (let ([sum 0])
    (let ([last-vec (vector 0 0)])
      (begin
        (while (< i 50)
          (begin
            (set! last-vec (vector i (+ i 1)))
            (set! sum (+ sum (vector-ref last-vec 0)))
            (set! i (+ i 1))))
        (- (+ sum (vector-ref last-vec 1)) 1245)))))