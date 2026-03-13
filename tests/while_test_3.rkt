(let ([i 0])
  (let ([sum 0])
    (begin
      (while (and (< i 5) (not (eq? i 3)))
        (let ([step (+ i 1)])
          (begin
            (set! sum (+ sum step))
            (set! i step))))
      sum)))