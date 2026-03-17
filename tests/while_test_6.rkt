(let ([x 10])
  (let ([y (begin (while (> x 0) (set! x (- x 1))) 42)])
    ;; At this point, x = 0, y = 42
    (if (eq? x (begin (set! x 5) 0))
        (- (+ y x) 20)  
        -100)))