(let ([x (if #t 10 20)])
  (let ([y (if #f 5 15)])
    (+ x y)))