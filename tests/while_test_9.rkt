(let ([i 0])
  (let ([sum 0])
    (begin
      (while (< i 5)
        (let ([j 0])
          (begin
            ;; Inner loop depends on outer loop's variable 'i'
            (while (< j i)
              (begin
                (set! sum (+ sum j))
                (set! j (+ j 1))))
            (set! i (+ i 1)))))
      sum)))
