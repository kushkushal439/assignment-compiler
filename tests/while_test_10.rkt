
(let ([a 10]) (let ([b 20]) (let ([c 30]) (let ([d 40])
  (let ([x 0])
    (begin
      (while (< x 3)
        (let ([y 0])
          (begin
            (while (< y 2)
              (begin
                (if (< a b)
                    (set! c (+ c 1))
                    (set! d (+ d 1)))
                (set! a (+ a 5))
                (set! y (+ y 1))))
            (set! x (+ x 1)))))
      (- (+ a (+ b (+ c d))) 130)))))))