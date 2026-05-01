(define (dummy) : Integer 0)
(let ([v1 (vector 1 2 3)])
  (let ([v2 (vector 4 5 6)])
    (let ([b-vec (vector #t #f (not #f) (and #t #f) (or #f #t))])
      (let ([matrix (vector v1 v2)])
        (let ([counter 0])
          (let ([acc 0])
            (begin
              
              ;; 1. Test while, begin, set!, <, <= on scalars
              (while (< counter 5)
                (begin
                  (set! counter (+ counter 1))
                  ;; Just a dummy operation to test <=
                  (if (<= counter 2)
                      (void)
                      (void))))
              
              ;; 2. Mutate using CONSTANT indices (Lvec compliant!)
              (if (eq? (vector-ref matrix 0) v1)
                  (begin
                    (vector-set! v1 0 (+ (vector-ref v1 0) 10))
                    (vector-set! v1 1 (+ (vector-ref v1 1) 10))
                    (vector-set! v1 2 (+ (vector-ref v1 2) 10)))
                  (void))

              (if (eq? (vector-ref matrix 1) v2)
                  (begin
                    (vector-set! v2 0 (- (vector-ref v2 0) 10))
                    (vector-set! v2 1 (- (vector-ref v2 1) 10))
                    (vector-set! v2 2 (- (vector-ref v2 2) 10)))
                  (void))
              
              ;; 3. Test boolean operators, >, and complex control flow
              ;; At this point: v1 is #(11, 12, 13) and v2 is #(-6, -5, -4)
              (if (and (eq? v1 v1) 
                       (or (eq? v1 v2) 
                           (not (> (vector-ref v2 0) 0))))
                  (set! acc (+ acc 100))
                  (set! acc (- acc 100)))

              ;; 4. Test unary minus, >=, and void
              (if (>= (vector-length b-vec) 5)
                  (begin
                    ;; v2[2] is -4, so unary minus makes it 4
                    (set! acc (+ acc (- (vector-ref v2 2)))) 
                    (void))
                  (vector-set! b-vec 0 #f))
                  
              ;; 5. Final arithmetic return
              (- (+ acc (+ (vector-ref v1 2) (vector-ref v2 1))) 82)
              
            )))))))