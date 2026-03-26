(let ([pos 0])
  (let ([vel 1])
    (let ([ticks 0])
      (begin
        (while (< ticks 10)
          (begin
            (set! pos (+ pos vel))
            ;; The bounce logic
            (if (> pos 3)
                (set! vel (- 0 1))
                (if (< pos 0)
                    (set! vel 1)
                    (void))) ;; else do nothing (returns 0 to the void)
            (set! ticks (+ ticks 1))))
        pos))))