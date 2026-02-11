#lang racket
(require racket/set racket/stream)
(require graph)
(require racket/fixnum)
(require "interp-Lint.rkt")
(require "interp-Lvar.rkt")
(require "interp-Cvar.rkt")
(require "interp.rkt")
(require "type-check-Lvar.rkt")
(require "type-check-Cvar.rkt")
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
;; HW1 Passes
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (uniquify-exp env)
  (lambda (e)
    (match e
      [(Var x) (Var (dict-ref env x))]
      [(Int n) (Int n)]
      [(Let x e body)
          (let ([new_var (gensym x)])
            (Let new_var ((uniquify-exp env) e) ((uniquify-exp (dict-set env x new_var)) body)))]
      [(Prim op es)
       (Prim op (for/list ([e es]) ((uniquify-exp env) e)))])))

;; uniquify : Lvar -> Lvar
(define (uniquify p)
  ;; tests in var_test_4.rkt to var_test_8.rkt
  (match p
    [(Program info e) (Program info ((uniquify-exp '()) e))]))

(define (atomic? e)
  (match e
    [(Int _) #t]
    [(Var _) #t]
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
  ;;(error "TODO: code goes here (remove-complex-opera*)"))
  ;; tests in var_test_9.rkt to var_test_11.rkt
   (match p
    [(Program info e) (Program info (rco_exp e))]))

(define (explicate_tail e)
  (match e
    [(Var x) (Return (Var x))]
    [(Int n) (Return (Int n))]
    [(Let x rhs body)
     (explicate_assign rhs x
                       (explicate_tail body))]
    [(Prim op es) (Return (Prim op es))]
    [else #f]))

(define (explicate_assign e x cont)
  (match e
    [(Var y) (Seq (Assign (Var x) (Var y)) cont)]
    [(Int n) (Seq (Assign (Var x) (Int n)) cont)]
    [(Let y rhs body) (explicate_assign rhs y
                                        (explicate_assign body x cont))]
    [(Prim op es) (Seq (Assign (Var x) (Prim op es)) cont)]
    [else #f]))

(define (explicate-control p)
  ;; tests in var_test_12.rkt to var_test_14.rkt
  (match p
    [(Program info e)
     (CProgram info `((start . ,(explicate_tail e))))]))

(define (var-name-of a)
  (match a
    [(Var y) y]
    [else #f]))

(define (select-arg e)
  (match e
    [(Int n) (Imm n)]
    [(Var x) (Var x)]
    [else (error "select-arg: non-atomic" e)]))

(define (select-stmt s)
  (match s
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

    [(Assign (Var x) (Prim 'read '()))
     (list (Callq 'read_int 0)
           (Instr 'movq (list (Reg 'rax) (Var x))))]

    [(Assign (Var x) e)
     (list (Instr 'movq (list (select-arg e) (Var x))))]))

(define (select-tail t)
  (match t
    ;; Return of atomic values
    [(Return (Var x))
     (list (Instr 'movq (list (Var x) (Reg 'rax)))
       (Jmp 'conclusion))]
    [(Return (Int n))
     (list (Instr 'movq (list (Imm n) (Reg 'rax)))
       (Jmp 'conclusion))]

    ;; other stuff, same as before but rax reg.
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
    ;; Sequence
    [(Seq s t)
     (append (select-stmt s)
     (select-tail t))]))


;; select-instructions : Cvar -> x86var
(define (select-instructions p)
  ;; tests in var_test_15.rkt, var_test_16.rkt and int_test_4.rkt
  (match p
    [(CProgram info `((start . ,tail)))
     (X86Program info `((start . ,(Block '() (select-tail tail)))))]))

(define (convert-arg a mp)
  (match a
    [(Imm n) (Imm n)]
    [(Reg r) (Reg r)]
    [(Deref r o) (Deref r o)]
    [(Var x) (Deref 'rbp (- (dict-ref mp x)))]))

(define (convert-instr i mp)
  (match i
    [(Instr op args)
     (Instr op (map (λ (a) (convert-arg a mp)) args))]
    [(Callq l n) (Callq l n)]
    [(Jmp l) (Jmp l)]
    [(Retq) (Retq)]))

(define (convert_to_stack block mp)
  (match block
    [(Block info instrs)
     (Block info
            (map (λ (i) (convert-instr i mp)) instrs))]))

(define (getlocations lst)
  (let loop ([cur 8] [cnt 0] [mp '()] [lst lst])
    (cond
      [(equal? 0 (length lst)) mp]
      [(dict-has-key? mp (car lst)) (loop cur cnt mp (cdr lst))]
      [else (loop (+ cur 8) (+ cnt 1) (dict-set mp (car lst) cur) (cdr lst))])))

(define (align16 n)
  (if (zero? (modulo n 16)) n (+ n 8)))

;; assign-homes : x86var -> x86var
(define (assign-homes p)
  (match p
    [(X86Program info blocks)
     (define locals (dict-ref info 'locals-types))
     (define var-names (map car locals))
     ;; now we should give stack locations to variables
     ;; once thats done, change program to reflect that (use hash map to change whenever needed)
     (let* ([mp (getlocations var-names)]
            [stack-space (align16 (* 8 (length var-names)))]
            [new-info (dict-set info 'stack-space stack-space)]
            [start-block (cdar blocks)]
            [new-start-block (convert_to_stack start-block mp)]
            [new-blocks (list (cons 'start new-start-block))])
       (X86Program new-info new-blocks))]))



;;;;; liveness start

(define (arg-loc a)
  (match a
    [(Imm _) (set)]
    [(Reg r) (set (Reg r))]
    [(Var x) (set (Var x))]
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
     (let* ([label (caar blocks)]
            [block (cdar blocks)])
       (match block
         [(Block binfo instrs)
          (let* ([las (live-after-list instrs)]
                 [new-binfo (dict-set binfo 'live-after las)]
                 [new-blocks (list (cons label (Block new-binfo instrs)))])
            (X86Program info new-blocks))]))]))


;; interfecne graph
(define (build-interference p)
  (match p
    [(X86Program info blocks)
     (define G (undirected-graph '()))
     (let ([b (car blocks)])
       (match b
         [(cons label (Block binfo instrs))
          (define live-after-list (dict-ref binfo 'live-after))
          (for ([inst instrs]
                [live-set live-after-list])
            (match inst
              [(Instr 'movq (list s d))
               (for ([v live-set])
                 (if (and (not (equal? v d)) (not (equal? v s)))
                   (add-edge! G d v) (void)))]
              [else
              (let ([writes (instr-W inst)])
                 (for ([d writes])
                   (for ([v live-set])
                     (if (not (equal? v d))
                       (add-edge! G d v) 
                       (void)))))]))]
                       [else #false]))
        (X86Program (dict-set info 'conflicts G) blocks)]
      [else #false]))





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
      (Instr 'movq (list (car args) (Reg 'rax)))
      (Instr op (list (Reg 'rax) (cadr args))))]
    [(and (big-imm? (car args)))
    (list
      (Instr 'movq (list (car args) (Reg 'rdx)))
      (Instr op (list (Reg 'rdx) (cadr args))))]

    [(and (big-imm? (cadr args)))
    (list
      (Instr 'movq (list (cadr args) (Reg 'rdx)))
      (Instr op (list (Reg 'rdx) (car args))))]
    [else (list (Instr op args))]))

(define (patch-instr instr)
  (match instr
    [(Callq l n) (list (Callq l n))]
    [(Jmp l) (list (Jmp l))]
    [(Retq) (list (Retq))]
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

;; prelude-and-conclusion : x86int -> x86int
;; prelude-and-conclusion : x86int -> x86int
;; prelude-and-conclusion : x86int -> x86int
(define (prelude-and-conclusion p)
  (match p
    [(X86Program info blocks)
     (define stack-space (dict-ref info 'stack-space 0))

     (define main-block
       (cons 'main
             (Block '()
               (list
                (Instr 'pushq (list (Reg 'rbp)))
                (Instr 'movq  (list (Reg 'rsp) (Reg 'rbp)))
                (Instr 'subq  (list (Imm stack-space) (Reg 'rsp)))
                (Jmp 'start)))))

     (define conclusion-block
       (cons 'conclusion
             (Block '()
               (list
                (Instr 'addq (list (Imm stack-space) (Reg 'rsp)))
                (Instr 'popq (list (Reg 'rbp)))
                (Retq)))))

     (X86Program info
       (cons main-block
             (append blocks (list conclusion-block))))]))




;; Define the compiler passes to be used by interp-tests and the grader
;; Note that your compiler file (the file that defines the passes)
;; must be named "compiler.rkt"
(define compiler-passes
  `(
     ;; Uncomment the following passes as you finish them.
     ("uniquify" ,uniquify ,interp_Lvar ,type-check-Lvar)
     ("remove complex opera*" ,remove-complex-opera* ,interp_Lvar ,type-check-Lvar)
     ("explicate control" ,explicate-control ,interp-Cvar ,type-check-Cvar)
     ("instruction selection" ,select-instructions ,interp-pseudo-x86-0)
     ("assign homes" ,assign-homes ,interp-x86-0)
     ("patch instructions" ,patch-instructions ,interp-x86-0)
     ("prelude-and-conclusion" ,prelude-and-conclusion ,interp-x86-0)
     ))