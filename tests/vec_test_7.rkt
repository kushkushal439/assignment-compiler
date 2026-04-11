(let ([t (vector 0 0)])
  (let ([a 1])  (let ([b 2])  (let ([c 3])  (let ([d 4])
  (let ([e 5])  (let ([f 6])  (let ([g 7])  (let ([h 8])
  (let ([i 9])  (let ([j 10]) (let ([k 11]) (let ([l 12])
  (let ([m 13]) (let ([n 14]) (let ([o 15])
    (begin
      ;; At this moment, 16 variables (a through o, plus t) are ALIVE.
      ;; The register allocator PANICS and puts `o` on the stack (e.g., -40(%rbp)).
      
      (vector-set! t 0 o)  ;; <--- THE DANGER ZONE
      
      ;; Keep all variables alive so they conflict
      (- 127 (+ a (+ b (+ c (+ d (+ e (+ f (+ g (+ h 
      (+ i (+ j (+ k (+ l (+ m (+ n (vector-ref t 0)))))))))))))))))
  ))))))))))))))))