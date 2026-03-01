#lang racket
(require racket/set racket/stream)
(require graph)
(require racket/fixnum)
(require "interp-Lint.rkt")
(require "interp-Lvar.rkt")
(require "interp-Lif.rkt")
(require "interp-Cvar.rkt")
(require "interp-Cif.rkt")
(require "interp.rkt")
(require "type-check-Lvar.rkt")
(require "type-check-Lif.rkt")
(require "type-check-Cvar.rkt")
(require "type-check-Cif.rkt")
(require "utilities.rkt")
(provide (all-defined-out))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Lint examples
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The following compiler pass is just a silly one that doesn't change
;; anything important, but is nevertheless an example of a pass. It
;; flips the arguments of +. -Jeremy
(define (flip-exp e)
  (match e
    [(Var x) e]
    [(Prim 'read '()) (Prim 'read '())]
    [(Prim '- (list e1)) (Prim '- (list (flip-exp e1)))]
    [(Prim '+ (list e1 e2)) (Prim '+ (list (flip-exp e2) (flip-exp e1)))]))

(define (flip-Lint e)
  (match e
    [(Program info e) (Program info (flip-exp e))]))


;; Next we have the partial evaluation pass described in the book.
(define (pe-neg r)
  (match r
    [(Int n) (Int (fx- 0 n))]
    [else (Prim '- (list r))]))

(define (pe-add r1 r2)
  (match* (r1 r2)
    [((Int n1) (Int n2)) (Int (fx+ n1 n2))]
    [(_ _) (Prim '+ (list r1 r2))]))

(define (pe-exp e)
  (match e
    [(Int n) (Int n)]
    [(Prim 'read '()) (Prim 'read '())]
    [(Prim '- (list e1)) (pe-neg (pe-exp e1))]
    [(Prim '+ (list e1 e2)) (pe-add (pe-exp e1) (pe-exp e2))]
    [(Prim '- (list e1 e2)) (pe-add (pe-exp e1) (pe-neg (pe-exp e2)))]
    ))

(define (pe-Lint p)
  (match p
    [(Program info e) (Program info (pe-exp e))]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; HW Passes
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (shrink-exp e)
  (match e
    [(Prim 'and (list e1 e2)) 
     (If (shrink-exp e1) (shrink-exp e2) (Bool #f))]
    [(Prim 'or (list e1 e2)) 
     (If (shrink-exp e1) (Bool #t) (shrink-exp e2))]
    [(Prim op es) (Prim op (map shrink-exp es))]
    [(If e1 e2 e3) (If (shrink-exp e1) (shrink-exp e2) (shrink-exp e3))]
    [(Let x rhs body) (Let x (shrink-exp rhs) (shrink-exp body))]
    [(Bool b) (Bool b)]
    [(Int n)  (Int n)]
    [(Var x)  (Var x)]
    [else (error "shrink-exp" e)]))

(define (shrink p)
  ;;; tests in cond_test_4.rkt to cond_test_7.rkt
  (match p
    [(Program info e) (Program info (shrink-exp e))]))


(define (uniquify-exp env)
  (lambda (e)
    (match e
      [(Var x) (Var (dict-ref env x))]
      [(Int n) (Int n)]
      [(Bool b) (Bool b)]
      [(Let x e body)
          (let ([new_var (gensym x)])
            (Let new_var ((uniquify-exp env) e) ((uniquify-exp (dict-set env x new_var)) body)))]
      [(Prim op es)
       (Prim op (for/list ([e es]) ((uniquify-exp env) e)))]
      [(If e1 e2 e3) 
       (If ((uniquify-exp env) e1)
           ((uniquify-exp env) e2)
           ((uniquify-exp env) e3))])))

;; uniquify : Lvar -> Lvar
(define (uniquify p)
  ;; tests in var_test_4.rkt to var_test_8.rkt
  (match p
    [(Program info e) (Program info ((uniquify-exp '()) e))]))

(define (atomic? e)
  (match e
    [(Int _) #t]
    [(Var _) #t]
    [(Bool _) #t]
    [_ #f]))

(define (wrap bindings body)
  (foldr (λ (b acc)
           (Let (car b) (cdr b) acc))
         body
         bindings))

(define (rco_atom e)
  (let ([e* (rco_exp e)])
    (if (atomic? e*)
        (values e* '())
        (let ([t (gensym 'tmp)])
          (values (Var t)
                  (list (cons t e*)))))))

(define (rco_exp e)
  (match e
    [(Int _) e]
    [(Var _) e]
    [(Bool _) e]
    [(If e1 e2 e3) (If (rco_exp e1) (rco_exp e2) (rco_exp e3))]
    [(Let x rhs body)
     (Let x (rco_exp rhs)
          (rco_exp body))]
    [(Prim op es)
     (let loop ([es es] [atoms '()] [bindings '()])
       (if (null? es)
           (wrap bindings
                 (Prim op (reverse atoms)))
           (let-values ([(a bs) (rco_atom (car es))])
             (loop (cdr es)
                   (cons a atoms)
                   (append bindings bs)))))]))

;; remove-complex-opera* : Lvar -> Lvar^mon
(define (remove-complex-opera* p)
  ;; tests in var_test_9.rkt to var_test_11.rkt
  ;; cond tests in cond_test_8.rkt to cond_test_11.rkt
   (match p
    [(Program info e) (Program info (rco_exp e))]))

;;; global store for blocks
(define basic-blocks (make-hash))

(define (create_block tail)
  (match tail
    [(Goto label) (Goto label)]
    [else
     (let ([label (gensym 'block)])
       (hash-set! basic-blocks label tail)
       (Goto label))]))

(define (explicate_pred cnd thn els)
  (match cnd
    [(Var x)
     (let ([thn-block (create_block thn)]
           [els-block (create_block els)])
       (IfStmt (Prim 'eq? (list (Var x) (Bool #t))) thn-block els-block))]

    [(Let x rhs body)
     (explicate_assign rhs x (explicate_pred body thn els))]

    [(Prim op es)
     (match op
       ['not (explicate_pred (car es) els thn)]

       [(or 'eq? '< '<= '> '>=)
        (let ([thn-block (create_block thn)]
              [els-block (create_block els)])
          (IfStmt (Prim op es) thn-block els-block))]
       [else
        (let ([tmp (gensym 'tmp)]
              [thn-block (create_block thn)]
              [els-block (create_block els)])
          (Seq (Assign (Var tmp) (Prim op es))
               (IfStmt (Prim 'eq? (list (Var tmp) (Bool #t))) thn-block els-block)))])]
    [(If cond true-branch false-branch)
     (let ([thn-goto (create_block thn)]
           [els-goto (create_block els)])
          (explicate_pred cond 
            (explicate_pred true-branch thn-goto els-goto)
            (explicate_pred false-branch thn-goto els-goto)))]
    [(Bool b)
     (if b thn els)]
    
    [else (error "explicate_pred: unhandled condition" cnd)]))

(define (explicate_tail e)
  (match e
    [(Var x) (Return (Var x))]
    [(Int n) (Return (Int n))]
    [(Bool b) (Return (Bool b))]
    [(Let x rhs body)
     (explicate_assign rhs x (explicate_tail body))] ;; other case handled by this
    [(Prim op es) (Return (Prim op es))]
    [(If cnd thn els) 
      (explicate_pred cnd (explicate_tail thn) (explicate_tail els))]
    [else #f]))

(define (explicate_assign e x cont)
  (match e
    [(Var y) (Seq (Assign (Var x) (Var y)) cont)]
    [(Int n) (Seq (Assign (Var x) (Int n)) cont)]
    [(Bool b) (Seq (Assign (Var x) (Bool b)) cont)]
    [(Let y rhs body) (explicate_assign rhs y (explicate_assign body x cont))]
    [(Prim op es) (Seq (Assign (Var x) (Prim op es)) cont)]
    [(If cnd thn els) 
      (let ([c-block (create_block cont)])
       (explicate_pred cnd 
                       (explicate_assign thn x c-block)
                       (explicate_assign els x c-block)))]
    [else #f]))

(define (explicate-control p)
  ;; tests in var_test_12.rkt to var_test_14.rkt
  ;; L_if tests in cond_test_12.rkt to cond_test_15.rkt
  (match p
    [(Program info e)
     (set! basic-blocks (make-hash))
     (define start-tail (explicate_tail e))
     (define blocks
       (cons (cons 'start start-tail)
             (hash->list basic-blocks)))
     (CProgram info blocks)]))


;;;;; explicate end



;;; select start


(define (align16 n)
  (if (zero? (modulo n 16)) n (+ n 8)))

;;; (define (var-name-of a)
;;;   (match a
;;;     [(Var y) y]
;;;     [else #f]))

;;; (define (select-arg e)
;;;   (match e
;;;     [(Int n) (Imm n)]
;;;     [(Var x) (Var x)]
;;;     [else (error "select-arg: non-atomic" e)]))

;;; (define (select-stmt s)
;;;   (match s
;;;     [(Assign (Var x) (Prim '+ (list a1 a2)))
;;;      (cond
;;;        [(and (var-name-of a1) (eq? (var-name-of a1) x))
;;;         (list (Instr 'addq (list (select-arg a2) (Var x))))]
       
;;;        [(and (var-name-of a2) (eq? (var-name-of a2) x))
;;;         (list (Instr 'addq (list (select-arg a1) (Var x))))]
       
;;;        [else
;;;         (list (Instr 'movq (list (select-arg a1) (Var x)))
;;;               (Instr 'addq (list (select-arg a2) (Var x))))])]

;;;     [(Assign (Var x) (Prim '- (list a)))
;;;      (list (Instr 'movq (list (select-arg a) (Var x)))
;;;            (Instr 'negq (list (Var x))))]

;;;     [(Assign (Var x) (Prim 'read '()))
;;;      (list (Callq 'read_int 0)
;;;            (Instr 'movq (list (Reg 'rax) (Var x))))]

;;;     [(Assign (Var x) e)
;;;      (list (Instr 'movq (list (select-arg e) (Var x))))]))

;;; (define (select-tail t)
;;;   (match t
;;;     ;; Return of atomic values
;;;     [(Return (Var x))
;;;      (list (Instr 'movq (list (Var x) (Reg 'rax)))
;;;        (Jmp 'conclusion))]
;;;     [(Return (Int n))
;;;      (list (Instr 'movq (list (Imm n) (Reg 'rax)))
;;;        (Jmp 'conclusion))]

;;;     ;; other stuff, same as before but rax reg.
;;;     [(Return (Prim '+ (list a1 a2)))
;;;      (list (Instr 'movq (list (select-arg a1) (Reg 'rax)))
;;;        (Instr 'addq (list (select-arg a2) (Reg 'rax)))
;;;        (Jmp 'conclusion))]
;;;     [(Return (Prim '- (list a)))
;;;      (list (Instr 'movq (list (select-arg a) (Reg 'rax)))
;;;        (Instr 'negq (list (Reg 'rax)))
;;;        (Jmp 'conclusion))]
;;;     [(Return (Prim '- (list a1 a2)))
;;;      (list (Instr 'movq (list (select-arg a1) (Reg 'rax)))
;;;        (Instr 'subq (list (select-arg a2) (Reg 'rax)))
;;;        (Jmp 'conclusion))]
;;;     [(Return (Prim 'read '()))
;;;      (list (Callq 'read_int 0)
;;;        (Jmp 'conclusion))]
;;;     ;; Sequence
;;;     [(Seq s t)
;;;      (append (select-stmt s)
;;;      (select-tail t))]))


;;; ;; select-instructions : Cvar -> x86var
;;; (define (select-instructions p)
;;;   ;; tests in var_test_15.rkt, var_test_16.rkt and int_test_4.rkt
;;;   (match p
;;;     [(CProgram info blocks)
;;;      (X86Program info
;;;       (for/list ([b blocks])
;;;         (cons (car b) (Block '() (select-tail (cdr b))))))]))


(define (var-name-of a)
  (match a
    [(Var y) y]
    [else #f]))

(define (select-arg e)
  (match e
    [(Int n) (Imm n)]
    [(Var x) (Var x)]
    [(Bool #t) (Imm 1)]
    [(Bool #f) (Imm 0)]
    [else (error "select-arg: non-atomic" e)]))

(define (select-stmt s)
  (match s
    [(Assign (Var x) (Prim (and op (or 'eq? '< '<= '> '>=)) (list a1 a2)))
     (let ([cc (match op ['eq? 'e] ['< 'l] ['<= 'le] ['> 'g] ['>= 'ge])])
       (list (Instr 'cmpq (list (select-arg a2) (select-arg a1)))
             (Instr 'set (list cc (Reg 'al)))
             (Instr 'movzbq (list (Reg 'al) (Var x)))))]

    [(Assign (Var x) (Prim 'not (list a)))
     (if (and (var-name-of a) (eq? (var-name-of a) x))
         (list (Instr 'xorq (list (Imm 1) (Var x))))
         (list (Instr 'movq (list (select-arg a) (Var x)))
               (Instr 'xorq (list (Imm 1) (Var x)))))]

    [(Assign (Var x) (Prim '+ (list a1 a2)))
     (cond
       [(and (var-name-of a1) (eq? (var-name-of a1) x))
        (list (Instr 'addq (list (select-arg a2) (Var x))))]
       [(and (var-name-of a2) (eq? (var-name-of a2) x))
        (list (Instr 'addq (list (select-arg a1) (Var x))))]
       [else
        (list (Instr 'movq (list (select-arg a1) (Var x)))
              (Instr 'addq (list (select-arg a2) (Var x))))])]

    [(Assign (Var x) (Prim '- (list a)))
      (list (Instr 'movq (list (select-arg a) (Var x)))
        (Instr 'negq (list (Var x))))]

    [(Assign (Var x) (Prim '- (list a1 a2)))
      (list (Instr 'movq (list (select-arg a1) (Var x)))
        (Instr 'subq (list (select-arg a2) (Var x))))]

    [(Assign (Var x) (Prim 'read '()))
     (list (Callq 'read_int 0)
           (Instr 'movq (list (Reg 'rax) (Var x))))]

    [(Assign (Var x) e)
     (list (Instr 'movq (list (select-arg e) (Var x))))]))

(define (select-tail t)
  (match t

    [(Goto label) (list (Jmp label))]

    [(IfStmt (Prim (and op (or 'eq? '< '<= '> '>=)) (list a1 a2)) (Goto thn) (Goto els))
     (let ([cc (match op ['eq? 'e] ['< 'l] ['<= 'le] ['> 'g] ['>= 'ge])])
       (list (Instr 'cmpq (list (select-arg a2) (select-arg a1)))
             (JmpIf cc thn)
             (Jmp els)))]

    [(Return (Var x))
     (list (Instr 'movq (list (Var x) (Reg 'rax)))
           (Jmp 'conclusion))]
    [(Return (Int n))
     (list (Instr 'movq (list (Imm n) (Reg 'rax)))
           (Jmp 'conclusion))]
    [(Return (Bool b))
     (list (Instr 'movq (list (select-arg (Bool b)) (Reg 'rax)))
           (Jmp 'conclusion))]


    [(Return (Prim '+ (list a1 a2)))
     (list (Instr 'movq (list (select-arg a1) (Reg 'rax)))
           (Instr 'addq (list (select-arg a2) (Reg 'rax)))
           (Jmp 'conclusion))]
    [(Return (Prim '- (list a)))
     (list (Instr 'movq (list (select-arg a) (Reg 'rax)))
           (Instr 'negq (list (Reg 'rax)))
           (Jmp 'conclusion))]
    [(Return (Prim '- (list a1 a2)))
     (list (Instr 'movq (list (select-arg a1) (Reg 'rax)))
           (Instr 'subq (list (select-arg a2) (Reg 'rax)))
           (Jmp 'conclusion))]
    [(Return (Prim 'read '()))
     (list (Callq 'read_int 0)
           (Jmp 'conclusion))]
    [(Seq s tail)
     (append (select-stmt s)
             (select-tail tail))]))

;; select-instructions : Cvar -> x86var
(define (select-instructions p)
  (match p
    [(CProgram info blocks)
     (X86Program info
      (for/list ([b blocks])
        (cons (car b) (Block '() (select-tail (cdr b))))))]))

;;; select end

;;;;; liveness start (A3)

(define (arg-loc a)
  (match a
    [(Imm _) (set)]
    [(Var x) (set (Var x))]
    [(Reg r) (set (Reg r))]
    [else (set)]))

(define caller-saved-regs
  (set (Reg 'rax) (Reg 'rcx) (Reg 'rdx) (Reg 'rsi)
       (Reg 'rdi) (Reg 'r8) (Reg 'r9) (Reg 'r10) (Reg 'r11)))

(define arg-regs
  (list (Reg 'rdi) (Reg 'rsi) (Reg 'rdx) (Reg 'rcx) (Reg 'r8) (Reg 'r9)))

(define (call-arg-regs arity)
  (let loop ([i arity] [acc (set)])
    (if (<= i 0) acc
      ;; else :
      (loop (sub1 i) (set-union acc (set (list-ref arg-regs (sub1 i))))))))

(define (instr-R instr)
  (match instr
    [(Instr op args)
     (match op
       ['movq (arg-loc (first args))]
       ['addq (set-union (arg-loc (first args)) (arg-loc (second args)))]
       ['subq (set-union (arg-loc (first args)) (arg-loc (second args)))]
       ['negq (arg-loc (first args))]
       ['pushq (arg-loc (first args))]
       ['popq (set)]
       [else #false])]
    [(Callq _ arity) (call-arg-regs arity)]
    [(Jmp _) (set)]
    [(Retq) (set)]
    [else (set)]))

(define (instr-W instr)
  (match instr
    [(Instr op args)
     (match op
       ['movq   (arg-loc (second args))]
       ['addq   (arg-loc (second args))]
       ['subq   (arg-loc (second args))]
       ['negq   (arg-loc (first args))]
       ['pushq  (set)]
       ['popq   (arg-loc (first args))]
       [else    #false])]
    [(Callq _ _) caller-saved-regs]
    [(Jmp _) (set)]
    [(Retq) (set)]
    [else (set)]))

(define (live-after-list instrs)
  (let loop ([rev (reverse instrs)] [cur (set (Reg 'rax) (Reg 'rsp))] [acc '()])
    (if (null? rev) acc
        ;; else :
        (let* ([instr (car rev)]
               [r (instr-R instr)]
               [w (instr-W instr)]
               [nxt (set-union r (set-subtract cur w))])
          (loop (cdr rev) nxt (cons cur acc))))))

(define (uncover_live p)
  (match p
    [(X86Program info blocks)
     (define new-blocks
       (for/list ([b blocks])
         (match b
           [(cons label (Block binfo instrs))
            (let* ([las (live-after-list instrs)]
                   [new-binfo (dict-set binfo 'live-after las)])
              (cons label (Block new-binfo instrs)))])))
     (X86Program info new-blocks)]))

;; interfecne graph
(define (build-interference p)
  (match p
    [(X86Program info blocks)
     (define G (undirected-graph '()))
     (for ([b blocks])
       (match b
         [(cons label (Block binfo instrs))
          (define live-after-list (dict-ref binfo 'live-after))
          (for ([inst instrs]
                [live-set live-after-list])
            (match inst
              [(Instr 'movq (list s d))
               (for ([v live-set])
                 (unless (or (equal? v d) (equal? v s))
                   (add-edge! G d v)))]
              [else
               (for ([d (instr-W inst)])
                 (for ([v live-set])
                   (unless (equal? v d)
                     (add-edge! G d v))))]))]))
     (X86Program (dict-set info 'conflicts G) blocks)]))

;;; now need to cdo graph coloring, greedy max saturation first algorithm

(define (color->location c)
  (cond
    [(<= 0 c 10)
     (Reg (match c
            [0 'rcx] [1 'rdx] [2 'rsi] [3 'rdi] [4 'r8] [5 'r9] 
            [6 'r10] [7 'rbx] [8 'r12] [9 'r13] [10 'r14]))]
    [(>= c 11)
     (let ([extra (* -8 (- c 10))]) ;; 11 -> -8, 12 -> -16, ...
       (Deref 'rbp extra))]
    [else
     (Reg (match c [-1 'rax] [-2 'rsp] [-3 'rbp] [-4 'r11] [-5 'r15]))]))

(define (convert-arg-color a colors)
  (match a
    [(Var x) (color->location (hash-ref colors a))]
    [else a]))

(define (convert-instr-color i colors)
  (match i
    [(Instr op args)
     (Instr op (map (lambda (a) (convert-arg-color a colors)) args))]
    [else i]))

(define (apply-colors info blocks colors)
  (define max-color (for/fold ([m 0]) ([c (hash-values colors)]) (max m c)))
  (define extra (max 0 (- max-color 10)))
  (define stack-space (align16 (* 8 extra)))
  (define new-info (dict-set info 'stack-space stack-space))
  (define new-blocks
    (for/list ([b blocks])
      (match b
        [(cons label (Block binfo instrs))
         (define new-instrs (map (lambda (i) (convert-instr-color i colors)) instrs))
         (cons label (Block binfo new-instrs))])))
         
  (X86Program new-info new-blocks))

;; allocate-registers
(define (allocate-registers p)
  (match p
    [(X86Program info blocks)
     (define G (dict-ref info 'conflicts))
     (define initial-saturation (make-hash))
     (define initial-colors (make-hash))

     (define (reg->color r)
       (match r
         ['rcx 0] ['rdx 1] ['rsi 2] ['rdi 3] ['r8 4] ['r9 5] 
         ['r10 6] ['rbx 7] ['r12 8] ['r13 9] ['r14 10]
         ['rax -1] ['rsp -2] ['rbp -3] ['r11 -4] ['r15 -5]
         [else (error "Unknown register" r)]))
     ;; mark which are registers
     (for ([u (get-vertices G)])
       (match u
         [(Reg r) 
          (define c (reg->color r))
          (hash-set! initial-colors u c)
          ;; update neighbors
          (for ([v (get-neighbors G u)])
             (define s (hash-ref initial-saturation v (set)))
             (hash-set! initial-saturation v (set-add s c)))]
         [else (void)]))

     (define (get-worklist current-colors)
       (list->set (filter (lambda (v) (not (hash-has-key? current-colors v))) (get-vertices G))))

     (let loop ([W (get-worklist initial-colors)]
                [saturation initial-saturation]
                [colors initial-colors])
       (if (set-empty? W)
           (let* ([used-callee-vals (filter (lambda (c) (or (<= 7 c 10) (= c -5))) (hash-values colors))]
                  [used-callee-regs (for/set ([c used-callee-vals])
                                      (match c 
                                        [7 'rbx]
                                        [8 'r12]
                                        [9 'r13]
                                        [10 'r14]
                                        [-5 'r15]))]
                  [new-info (dict-set info 'used-callee used-callee-regs)])
             (apply-colors (dict-set new-info 'colors colors) blocks colors))
           ;; else :
           (let* ([u (pick-max-saturation W saturation)]
                  [unavailable-colors (hash-ref saturation u (set))]
                  [c (find-mex unavailable-colors)])
             (hash-set! colors u c)             
             ;; update neighbours
             (for ([v (get-neighbors G u)])
               (when (set-member? W v)
                 (define s (hash-ref saturation v (set)))
                 (hash-set! saturation v (set-add s c))))
             (loop (set-remove W u) saturation colors))))])) ;; repeat

(define (pick-max-saturation W saturation)
  (define (get-sat v) (set-count (hash-ref saturation v (set))))
  (let loop ([ws (set->list W)]
             [max-v (set-first W)]
             [max-sat -1])
    (if (null? ws)
        max-v
        (let* ([v (car ws)] [sat (get-sat v)])
          (if (> sat max-sat)
              (loop (cdr ws) v sat)
              (loop (cdr ws) max-v max-sat))))))

(define (find-mex s)
  (let loop ([c 0])
    (if (set-member? s c)
        (loop (add1 c))
        ;; else :
        c )))


;;; tests for uncover_live, build-interference, allocate registers in var_test_20 to var_test_24






(define (big-imm? a)
  (and (Imm? a)
       (> (abs (Imm-value a)) 65536)))

(define (patch-arg op args)
  (cond
    [(equal? op 'negq) (list (Instr op args))]
    [(<= (length args) 1) (list (Instr op args))]
    ;; now length 2, check if both are of type deref
    [(and (Deref? (car args)) (Deref? (cadr args)))
     ;; now both are of type deref, sus hogaya should do type by type then
     (list
      (Instr 'movq (list (car args) (Reg 'r11)))
      (Instr op (list (Reg 'r11) (cadr args))))]
    [(and (big-imm? (car args)))
    (list
      (Instr 'movq (list (car args) (Reg 'r11)))
      (Instr op (list (Reg 'r11) (cadr args))))]

    [(and (big-imm? (cadr args)))
    (list
      (Instr 'movq (list (cadr args) (Reg 'r11)))
      (Instr op (list (Reg 'r11) (car args))))]
    [else (list (Instr op args))]))

(define (patch-instr instr)
  (match instr
    [(Callq l n) (list (Callq l n))]
    [(Jmp l) (list (Jmp l))]
    [(Retq) (list (Retq))]
    [(Instr 'movq (list s d))
     (if (equal? s d)
         '()
         (patch-arg 'movq (list s d)))]
    [(Instr op args) (patch-arg op args)]))
    

(define (patch-block block)
  (match block
    [(Block info instrs)
     (Block info
            (let loop ([acc '()] [instrs instrs])
              (if (null? instrs) acc
                  (loop (append acc (patch-instr (car instrs)))
                        (cdr instrs)))))]))

;; patch-instructions : x86var -> x86int
(define (patch-instructions p)
  (match p
    [(X86Program info blocks)
     (X86Program info
       (for/list ([block-pair blocks])
         (cons (car block-pair) (patch-block (cdr block-pair)))))]))

(define (prelude-and-conclusion p)
  (match p
    [(X86Program info blocks)
     (define stack-space (dict-ref info 'stack-space 0))
     (define callee-list (set->list (dict-ref info 'used-callee (set))))
     (define callee-space (* 8 (length callee-list)))
     (define total-size (align16 (+ stack-space callee-space)))

     (define prelude-instrs
       (flatten
        (list (Instr 'pushq (list (Reg 'rbp)))
              (Instr 'movq  (list (Reg 'rsp) (Reg 'rbp)))
              (Instr 'subq  (list (Imm total-size) (Reg 'rsp)))
              (for/list ([r callee-list]
                         [i (in-naturals)])
                (let ([offset (+ stack-space (* 8 i) 8)]) 
                  (Instr 'movq (list (Reg r) (Deref 'rbp (- offset))))))
              (Jmp 'start))))

     (define conclusion-instrs
       (flatten
        (list 
         (for/list ([r callee-list]
                    [i (in-naturals)])
           (let ([offset (+ stack-space (* 8 i) 8)])
             (Instr 'movq (list (Deref 'rbp (- offset)) (Reg r)))))
         (Instr 'addq (list (Imm total-size) (Reg 'rsp)))
         (Instr 'popq (list (Reg 'rbp)))
         (Retq))))
     (define main-block (cons 'main (Block '() prelude-instrs)))
     (define conc-block (cons 'conclusion (Block '() conclusion-instrs)))
     (X86Program info (cons main-block (append blocks (list conc-block))))]))



;; Define the compiler passes to be used by interp-tests and the grader
;; Note that your compiler file (the file that defines the passes)
;; must be named "compiler.rkt"
(define compiler-passes
  `(
     ;; Uncomment the following passes as you finish them.
    ;;;  ("uniquify" ,uniquify ,interp_Lvar ,type-check-Lvar)
    ;;;  ("remove complex opera*" ,remove-complex-opera* ,interp_Lvar ,type-check-Lvar)
    ;;;  ("explicate control" ,explicate-control ,interp-Cvar ,type-check-Cvar)
    ;;;  ("instruction selection" ,select-instructions ,interp-pseudo-x86-0)
    ;;; ;;;  ("assign homes" ,assign-homes ,interp-x86-0)
    ;;;  ("uncover live" ,uncover_live ,interp-x86-0)
    ;;;  ("build interference graph" ,build-interference ,interp-x86-0)
    ;;;  ("allocate registers" ,allocate-registers ,interp-x86-0)
    ;;;  ("patch instructions" ,patch-instructions ,interp-x86-0)
    ;;;  ("prelude-and-conclusion" ,prelude-and-conclusion ,interp-x86-0)

     ("shrink" ,shrink ,interp-Lif ,type-check-Lif)
     ("uniquify" ,uniquify ,interp-Lif ,type-check-Lif)
     ("remove complex opera*" ,remove-complex-opera* ,interp-Lif ,type-check-Lif)
     ("explicate control" ,explicate-control ,interp-Cif ,type-check-Cif)
     ("select_instructions" ,select-instructions ,interp-pseudo-x86-1)
     ))