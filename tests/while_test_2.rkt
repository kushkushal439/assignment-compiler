(let ([x 1])
  (begin
    (set! x 2)
    (let ([x1 (or (eq? x 1) (eq? x 2))])
      (if x1
          (let ([x2 10])
            (begin
              (set! x2 (+ x2 5))
              x2))
          x))))