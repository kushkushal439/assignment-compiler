(let ([tree (vector 
              (vector (vector 1 2) (vector 3 4))
              (vector (vector 5 6) (vector 7 8)))])
  (let ([sum (+ (vector-ref (vector-ref (vector-ref tree 0) 0) 0)
                (vector-ref (vector-ref (vector-ref tree 1) 1) 1))])
    (begin
      ;; 1. Deep mutation of an integer (changes the '3' to '100')
      (vector-set! (vector-ref (vector-ref tree 0) 1) 0 100) 
      
      ;; 2. Deep mutation of a pointer (replaces the entire right half of the tree)
      (vector-set! tree 1 (vector (vector 10 20) (vector 30 40))) 
      
      ;; 3. Read the mutated values
      (- 135 (+ sum 
         (+ (vector-ref (vector-ref (vector-ref tree 0) 1) 0)
            (vector-ref (vector-ref (vector-ref tree 1) 0) 1)))))))