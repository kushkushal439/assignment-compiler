(let ([x 1])
  (let ([y 0])
    (let ([z (begin
               (+ x 100)
               (if (< x 5) 10 20))])
      (begin
        (while (begin 
                 (set! x (+ x 1)) 
                 (< x z))
          (if (let ([tmp y]) (eq? tmp 5))
              (begin
                (set! y 0)
                (while (< y 3)
                  (set! y (+ y 1))))
              (set! y (+ y x))))
        (- (+ x y) 20)))))