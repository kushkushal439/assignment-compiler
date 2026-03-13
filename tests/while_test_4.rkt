(let ([x 0])
  (let ([y (begin (set! x 10) 20)])
    (let ([z (if (and (> x 5) (< y 30))
                 (begin (set! x (+ x y)) 1) 
                 0)])
        (begin
            (set! z (+ z x))
            z))))