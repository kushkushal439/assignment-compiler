;; 1. Functions that create tuples
(define (adder [v : (Vector Integer Integer)]) : (Vector Integer Integer)
  (vector (+ (vector-ref v 0) 1) (+ (vector-ref v 1) 1)))

(define (subber [v : (Vector Integer Integer)]) : (Vector Integer Integer)
  (vector (- (vector-ref v 0) 1) (- (vector-ref v 1) 1)))

;; 2. Recursive functions, passing functions, and tail calls!
(define (ping [n : Integer]
              [f1 : ((Vector Integer Integer) -> (Vector Integer Integer))]
              [f2 : ((Vector Integer Integer) -> (Vector Integer Integer))]
              [state : (Vector Integer Integer)]
              [dummy : (Vector Integer Integer)]) : Integer
  (if (eq? n 0)
      (+ (vector-ref state 0) (vector-ref dummy 0))
      (let ([new-state (f1 state)])
        ;; Mutual tail call, swapping the function pointers!
        (pong (- n 1) f2 f1 new-state dummy))))

(define (pong [n : Integer]
              [f1 : ((Vector Integer Integer) -> (Vector Integer Integer))]
              [f2 : ((Vector Integer Integer) -> (Vector Integer Integer))]
              [state : (Vector Integer Integer)]
              [dummy : (Vector Integer Integer)]) : Integer
  (if (eq? n 0)
      (+ (vector-ref state 0) (vector-ref dummy 0))
      (let ([new-state (f1 state)])
        ;; Mutual tail call, swapping the function pointers!
        (ping (- n 1) f2 f1 new-state dummy))))

;; 3. The Gauntlet
(let ([init-state (vector 10 10)])
  (let ([init-dummy (vector 32 32)])
    ;; 10,000 iterations.
    ;; ping uses adder, pong uses subber. Net change to state is 0!
    (ping 10000 adder subber init-state init-dummy)))