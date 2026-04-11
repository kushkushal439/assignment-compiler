(let ([t1 (vector 10 20)])
  (let ([t2 (vector 100 200)])
    (let ([i 0])
      (begin
        (while (< i 5)
          (let ([temp1 (vector-ref t1 0)])
            (let ([temp2 (vector-ref t2 1)])
              (begin
                ;; Swap and increment logic using constant indices
                (vector-set! t1 0 (+ temp1 1))
                (vector-set! t1 1 (+ (vector-ref t1 1) 2))
                
                (vector-set! t2 0 (+ (vector-ref t2 0) 10))
                (vector-set! t2 1 (+ temp2 20))
                
                (set! i (+ i 1))))))
        
        ;; Calculate final state
        (- 515 (+ (+ (vector-ref t1 0) (vector-ref t1 1))
           (+ (vector-ref t2 0) (vector-ref t2 1))))))))