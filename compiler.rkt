#lang racket
(require racket/set racket/stream)
(require graph)
(require racket/fixnum)
;; need multigraph.rkt 
(require "multigraph.rkt")
(require "interp-Lint.rkt")
(require "interp-Lvar.rkt")
(require "interp-Lif.rkt")
(require "interp-Lwhile.rkt")
(require "interp-Lvec.rkt")
;;; (require "interp-Lalloc.rkt")
(require "interp-Cvar.rkt")
(require "interp-Cif.rkt")
(require "interp-Cwhile.rkt")
(require "interp-Cvec.rkt")
(require "interp.rkt")
(require "type-check-Lvar.rkt")
(require "type-check-Lif.rkt")
(require "type-check-Lwhile.rkt")
(require "type-check-Lvec.rkt")
(require "type-check-Cvar.rkt")
(require "type-check-Cif.rkt")
(require "type-check-Cwhile.rkt")
(require "type-check-Cvec.rkt")
(require "type-check-Cfun.rkt")
(require "utilities.rkt")
(require "interp-Cfun.rkt")
(require "interp-Lfun.rkt")
(require "type-check-Lfun.rkt")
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

    [(Apply f args)
     (Apply (shrink-exp f) (map shrink-exp args))]

    [(Prim op es) (Prim op (map shrink-exp es))]
    [(If e1 e2 e3) (If (shrink-exp e1) (shrink-exp e2) (shrink-exp e3))]
    [(Let x rhs body) (Let x (shrink-exp rhs) (shrink-exp body))]
    [(Bool b) (Bool b)]
    [(Int n)  (Int n)]
    [(Var x)  (Var x)]
    [(Void) (Void)]
    [(SetBang var rhs) (SetBang var (shrink-exp rhs))]
    [(Begin es body) (Begin (map shrink-exp es) (shrink-exp body))]
    [(WhileLoop cnd body) (WhileLoop (shrink-exp cnd) (shrink-exp body))]
    [(HasType exp type) (HasType (shrink-exp exp) type)]
    [(GlobalValue label) (GlobalValue label)]
    [(Allocate len type) (Allocate len type)]
    [(Collect bytes) (Collect bytes)]    
    [else (error "shrink-exp unhandled:" e)]))

(define (shrink-def d)
  (match d
    [(Def name params ret-type info body)
     (Def name params ret-type info (shrink-exp body))]))

;; shrink : LFun -> LFun 
(define (shrink p)
  (match p
    [(ProgramDefsExp info defs exp)
     (define shrunk-defs (map shrink-def defs))
     (define main-def (Def 'main '() 'Integer '() (shrink-exp exp)))
     (ProgramDefs info (append shrunk-defs (list main-def)))]
    
    [(Program info exp) 
     (define main-def (Def 'main '() 'Integer '() (shrink-exp exp)))
     (ProgramDefs info (list main-def))]))


(define (uniquify-exp env)
  (lambda (e)
    (match e
      [(Var x) (Var (dict-ref env x x))] 
      [(Int n) (Int n)]
      [(Bool b) (Bool b)]
      [(Let x e body)
          (let ([new_var (gensym x)])
            (Let new_var 
                 ((uniquify-exp env) e) 
                 ((uniquify-exp (dict-set env x new_var)) body)))]
                 
      [(Apply f args)
       (Apply ((uniquify-exp env) f)
              (for/list ([arg args]) ((uniquify-exp env) arg)))]
      
      [(Prim op es)
       (Prim op (for/list ([e es]) ((uniquify-exp env) e)))]
      [(If e1 e2 e3) 
       (If ((uniquify-exp env) e1) ((uniquify-exp env) e2) ((uniquify-exp env) e3))]
      [(Void) (Void)]
      
      [(SetBang x rhs)
       (SetBang (dict-ref env x x) ((uniquify-exp env) rhs))]
       
      [(WhileLoop cnd body)
       (WhileLoop ((uniquify-exp env) cnd) ((uniquify-exp env) body))]
      [(Begin es body)
       (Begin (for/list ([e es]) ((uniquify-exp env) e)) ((uniquify-exp env) body))]
      [(HasType expr type) (HasType ((uniquify-exp env) expr) type)]
      [else (error "uniquify-exp unhandled:" e)])))

(define (uniquify-def d)
  (match d
    [(Def name params ret-type info body)
     (define env '())      
     (define new-params 
       (for/list ([param-pair params])
         (match param-pair
           [`(,x : ,t)
            (define new-x (gensym x))
            (set! env (dict-set env x new-x)) 
            `[,new-x : ,t]])))
            
     (define new-body ((uniquify-exp env) body))
     (Def name new-params ret-type info new-body)]))

;; uniquify : LFun -> LFun
(define (uniquify p)
  (match p
    [(ProgramDefs info defs) 
     (ProgramDefs info (map uniquify-def defs))]))


;;;;;;; Reveal functions A9
(define (build-arity-map defs)
  (for/hash ([d defs])
    (match d
      [(Def name params ret-type info body)
       (values name (length params))])))

(define (reveal-exp arity-map)
  (lambda (e)
    (match e
      [(Var x)
       (if (hash-has-key? arity-map x)
           (FunRef x (hash-ref arity-map x))
           (Var x))]
      
      [(Int n) (Int n)]
      [(Bool b) (Bool b)]
      [(Void) (Void)]
      [(Let x rhs body)
       (Let x ((reveal-exp arity-map) rhs) ((reveal-exp arity-map) body))]
      
      [(Apply f args)
       (Apply ((reveal-exp arity-map) f)
              (map (reveal-exp arity-map) args))]
              
      [(Prim op es)
       (Prim op (map (reveal-exp arity-map) es))]
      [(If e1 e2 e3)
       (If ((reveal-exp arity-map) e1) ((reveal-exp arity-map) e2) ((reveal-exp arity-map) e3))]
      [(Begin es body)
       (Begin (map (reveal-exp arity-map) es) ((reveal-exp arity-map) body))]
      [(WhileLoop cnd body)
       (WhileLoop ((reveal-exp arity-map) cnd) ((reveal-exp arity-map) body))]
      [(SetBang x rhs)
       (SetBang x ((reveal-exp arity-map) rhs))]
       
      [(HasType expr type) (HasType ((reveal-exp arity-map) expr) type)]
      [else (error "reveal-exp unhandled:" e)])))

(define (reveal-def arity-map d)
  (match d
    [(Def name params ret-type info body)
     (Def name params ret-type info ((reveal-exp arity-map) body))]))

;; reveal-functions : LFun -> LFunRef
(define (reveal-functions p)
  (match p
    [(ProgramDefs info defs)
     (define arity-map (build-arity-map defs))
     (ProgramDefs info (map (lambda (d) (reveal-def arity-map d)) defs))]))


;;;;;;;;;;;;;;;;;;;;;;;;;;;;;; Limit functions A9
(define (limit-exp env)
  (lambda (e)
    (match e
      [(Var x)
       (if (hash-has-key? env x)
           (let* ([tup-info (hash-ref env x)]
                  [tup-var (car tup-info)]
                  [k (cdr tup-info)])
             (Prim 'vector-ref (list (Var tup-var) (Int k))))
           (Var x))]
           
      [(FunRef f n)
       (if (> n 6)
           (FunRef f 6)
           (FunRef f n))]
           
      [(Int n) (Int n)]
      [(Bool b) (Bool b)]
      [(Void) (Void)]
      [(Let x rhs body)
       (Let x ((limit-exp env) rhs) ((limit-exp env) body))]
       
      [(Apply f args)
       (define new-f ((limit-exp env) f))
       (define new-args (map (limit-exp env) args))
       (if (> (length new-args) 6)
           (let* ([kept-args (take new-args 5)]
                  [rest-args (drop new-args 5)]
                  [tup-arg (Prim 'vector rest-args)])
             (Apply new-f (append kept-args (list tup-arg))))
           (Apply new-f new-args))]

      
      [(Prim op es)
       (Prim op (map (limit-exp env) es))]
      [(If e1 e2 e3)
       (If ((limit-exp env) e1) ((limit-exp env) e2) ((limit-exp env) e3))]
      [(Begin es body)
       (Begin (map (limit-exp env) es) ((limit-exp env) body))]
      [(WhileLoop cnd body)
       (WhileLoop ((limit-exp env) cnd) ((limit-exp env) body))]
      [(SetBang x rhs)
       (SetBang x ((limit-exp env) rhs))]
      [(HasType expr type) (HasType ((limit-exp env) expr) type)]

      [else (error "limit-exp unhandled:" e)])))

(define (limit-def d)
  (match d
    [(Def name params ret-type info body)
     (if (> (length params) 6)
         (let* ([kept-params (take params 5)]
                [rest-params (drop params 5)]
                [tup-var (gensym 'tup)]
                [rest-types (for/list ([p rest-params]) 
                              (match p [`(,x : ,t) t]))]
                [tup-type `(Vector ,@rest-types)]
                [new-params (append kept-params (list `[,tup-var : ,tup-type]))]
                [env (make-hash)])
           
           (for ([p rest-params]
                 [k (in-naturals)])
             (match p [`(,x : ,t) (hash-set! env x (cons tup-var k))]))
             
           (Def name new-params ret-type info ((limit-exp env) body)))
         (Def name params ret-type info ((limit-exp (make-hash)) body)))]))

;; limit-functions : LFunRef -> LFunRef
(define (limit-functions p)
  (match p
    [(ProgramDefs info defs)
     (ProgramDefs info (map limit-def defs))]))

;;;;;;;;;;;;;;;;;;;; limit end

(define (collect-set! e)
  (match e
    [(Var x) (set)]
    [(Int n) (set)]
    [(Bool b) (set)]
    [(Void) (set)]


    [(FunRef f n) (set)] 
    [(Apply f args)
     (foldl set-union (collect-set! f) (map collect-set! args))]
    
    [(Let x rhs body)
     (set-union (collect-set! rhs) (collect-set! body))]
    [(SetBang var rhs)
     (set-union (set var) (collect-set! rhs))]
    [(Prim op es)
     (foldl set-union (set) (map collect-set! es))]
    [(If e1 e2 e3)
     (set-union (collect-set! e1) 
                (set-union (collect-set! e2) (collect-set! e3)))]
    [(Begin es body)
     (set-union (foldl set-union (set) (map collect-set! es))
                (collect-set! body))]
    [(WhileLoop cnd body)
     (set-union (collect-set! cnd) (collect-set! body))]
     
    [(HasType expr type) (collect-set! expr)]
    [else (error "collect-set!: unhandled expression" e)]))


(define ((uncover-get!-exp set!-vars) e)
  (match e
    [(Var x)
     (if (set-member? set!-vars x)
         (GetBang x)
         (Var x))]
    [(Int n) (Int n)]
    [(Bool b) (Bool b)]
    [(Void) (Void)]
    
    [(FunRef f n) (FunRef f n)]
    [(Apply f args)
     (Apply ((uncover-get!-exp set!-vars) f)
            (map (uncover-get!-exp set!-vars) args))]


    [(Let x rhs body)
     (Let x 
          ((uncover-get!-exp set!-vars) rhs) 
          ((uncover-get!-exp set!-vars) body))]
    [(SetBang var rhs)
     (SetBang var ((uncover-get!-exp set!-vars) rhs))]
    [(Prim op es)
     (Prim op (map (uncover-get!-exp set!-vars) es))]
    [(If e1 e2 e3)
     (If ((uncover-get!-exp set!-vars) e1) 
         ((uncover-get!-exp set!-vars) e2) 
         ((uncover-get!-exp set!-vars) e3))]
    [(Begin es body)
     (Begin (map (uncover-get!-exp set!-vars) es) 
            ((uncover-get!-exp set!-vars) body))]
    [(WhileLoop cnd body)
     (WhileLoop ((uncover-get!-exp set!-vars) cnd) 
                ((uncover-get!-exp set!-vars) body))]
                
    [(HasType expr type) (HasType ((uncover-get!-exp set!-vars) expr) type)]
    [else (error "uncover-get!-exp: unhandled expression" e)]))


(define (uncover-get!-def d)
  (match d
    [(Def name params ret-type info body)
     (define set!-vars (collect-set! body))
     (Def name params ret-type info ((uncover-get!-exp set!-vars) body))]))


;; uncover-get! : LFunRef -> LFunRef
(define (uncover-get! p)
  (match p
    [(ProgramDefs info defs)
     (ProgramDefs info (map uncover-get!-def defs))]))


;;;;;;;;;;;;;;;;;;;;;;;;; uncoverget end

(define (expose-alloc-exp e)
  (match e
    [(HasType (Prim 'vector es) type)
     (define len (length es))
     (define bytes (+ 8 (* 8 len)))
     (define xs (for/list ([_ es]) (gensym 'vecinit)))
     (define alloc-var (gensym 'alloc))
     ;; recurse
     (define es* (map expose-alloc-exp es))

     (define init-body
       (let loop ([vars xs] [i 0])
         (if (null? vars)
             (Var alloc-var)
             (Let (gensym '_)
                  (Prim 'vector-set! (list (Var alloc-var) (Int i) (Var (car vars))))
                  (loop (cdr vars) (add1 i))))))

     (define alloc-let
       (Let alloc-var (Allocate len type) init-body))

     (define gc-check
       (Let (gensym '_)
            (If (Prim '< (list (Prim '+ (list (GlobalValue 'free_ptr) (Int bytes)))
                               (GlobalValue 'fromspace_end)))
                (Void)
                (Collect bytes))
            alloc-let))

     (foldr (lambda (x expr acc) (Let x expr acc))
            gc-check
            xs
            es*)]

    [(HasType e t) (HasType (expose-alloc-exp e) t)]

    [(FunRef f n) (FunRef f n)]
    [(Apply f args)
     (Apply (expose-alloc-exp f) (map expose-alloc-exp args))]

    [(Let x rhs body) (Let x (expose-alloc-exp rhs) (expose-alloc-exp body))]
    [(If c t e-f) (If (expose-alloc-exp c) (expose-alloc-exp t) (expose-alloc-exp e-f))]
    [(Begin es body) (Begin (map expose-alloc-exp es) (expose-alloc-exp body))]
    [(WhileLoop c b) (WhileLoop (expose-alloc-exp c) (expose-alloc-exp b))]
    [(SetBang x rhs) (SetBang x (expose-alloc-exp rhs))]
    [(Prim op es) (Prim op (map expose-alloc-exp es))]
    [(GetBang x) (GetBang x)]
    [(Var x) (Var x)]
    [(Int n) (Int n)]
    [(Bool b) (Bool b)]
    [(Void) (Void)]
    
    [else (error "expose-allocation unhandled:" e)]))

(define (expose-alloc-def d)
  (match d
    [(Def name params ret-type info body)
     (Def name params ret-type info (expose-alloc-exp body))]))

;; expose-allocation : LFunRef -> LAlloc
(define (expose-allocation p)
  (match p
    [(ProgramDefs info defs) 
     (ProgramDefs info (map expose-alloc-def defs))]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (atomic? e)
  (match e
    [(Int _) #t]
    [(Var _) #t]
    [(Bool _) #t]
    [(Void) #t]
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
    [(Void) e]

    [(GlobalValue x) e]
    [(Allocate len type) e]
    [(Collect bytes) e]

    [(GetBang x) (GetBang x)]
    [(SetBang x rhs)
     (SetBang x (rco_exp rhs))]
    [(Begin es body)
     (Begin (map rco_exp es) (rco_exp body))]
    [(WhileLoop cnd body)
     (WhileLoop (rco_exp cnd) (rco_exp body))]

    [(If e1 e2 e3) (If (rco_exp e1) (rco_exp e2) (rco_exp e3))]
    [(Let x rhs body)
     (Let x (rco_exp rhs) (rco_exp body))]


    [(FunRef f n) (FunRef f n)]
    [(Apply f args)
     (let loop ([es (cons f args)] [atoms '()] [bindings '()])
       (if (null? es)
           (let* ([rev-atoms (reverse atoms)]
                  [f-atm (car rev-atoms)]
                  [args-atm (cdr rev-atoms)])
             (wrap bindings (Apply f-atm args-atm)))
           (let-values ([(a bs) (rco_atom (car es))])
             (loop (cdr es)
                   (cons a atoms)
                   (append bindings bs)))))]


    [(Prim op es)
     (let loop ([es es] [atoms '()] [bindings '()])
       (if (null? es)
           (wrap bindings
                 (Prim op (reverse atoms)))
           (let-values ([(a bs) (rco_atom (car es))])
             (loop (cdr es)
                   (cons a atoms)
                   (append bindings bs)))))]
                   
    [(HasType expr type) (HasType (rco_exp expr) type)]
    [else (error "rco_exp unhandled:" e)]))

(define (rco_def d)
  (match d
    [(Def name params ret-type info body)
     (Def name params ret-type info (rco_exp body))]))

;; remove-complex-opera* : LAlloc -> LmonRef
(define (remove-complex-opera* p)
   (match p
    [(ProgramDefs info defs) 
     (ProgramDefs info (map rco_def defs))]))


;;;;;;;;;;;;;;;;; explicate start A9


;;; global store for blocks
(define basic-blocks (make-hash))

(define (create_block tail)
  (match tail
    [(Goto label) (Goto label)]
    [else
     (let ([label (gensym 'block)])
       (hash-set! basic-blocks label tail)
       (Goto label))]))

(define (explicate_effect e cont)
  (match e
    [(Var _) cont]
    [(Int _) cont]
    [(Bool _) cont]
    [(Void) cont]
    [(GetBang _) cont]

    [(FunRef _ _) cont]
    [(Apply f args)
     (let ([dummy (gensym '_)])
       (Seq (Assign (Var dummy) (Call f args)) cont))]

    [(GlobalValue _) cont]
    [(Allocate _ _) cont]
    [(Collect bytes) (Seq (Collect bytes) cont)]

    [(Prim op es)
     (if (or (eq? op 'read) (eq? op 'vector-set!))
         (Seq (Prim op es) cont)
         cont)]
         
    [(Let x rhs body) 
     (explicate_assign rhs x (explicate_effect body cont))]
    [(SetBang var rhs) 
     (explicate_assign rhs var cont)]
    [(If cnd thn els)
     (let ([cont-block (create_block cont)])
       (explicate_pred cnd
                       (explicate_effect thn cont-block)
                       (explicate_effect els cont-block)))]
    [(Begin es body)
     (foldr (lambda (expr acc) (explicate_effect expr acc))
            (explicate_effect body cont)
            es)]
    [(WhileLoop cnd body)
     (let* ([loop-label (gensym 'loop)]
            [loop-goto (Goto loop-label)]
            [body-code (explicate_effect body loop-goto)]
            [body-block (create_block body-code)]
            [cont-block (create_block cont)]
            [loop-code (explicate_pred cnd body-block cont-block)])
       (hash-set! basic-blocks loop-label loop-code)
       loop-goto)]
       
    [else (error "explicate_effect: unhandled expression" e)]))


(define (explicate_pred cnd thn els)
  (match cnd
    [(Var x)
     (let ([thn-block (create_block thn)]
           [els-block (create_block els)])
       (IfStmt (Prim 'eq? (list (Var x) (Bool #t))) thn-block els-block))]

    [(Let x rhs body)
     (explicate_assign rhs x (explicate_pred body thn els))]


    [(Apply f args)
     (let ([tmp (gensym 'tmp)]
           [thn-block (create_block thn)]
           [els-block (create_block els)])
       (Seq (Assign (Var tmp) (Call f args))
            (IfStmt (Prim 'eq? (list (Var tmp) (Bool #t))) thn-block els-block)))]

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
       
    [(GetBang x)
     (let ([thn-block (create_block thn)]
           [els-block (create_block els)])
       (IfStmt (Prim 'eq? (list (Var x) (Bool #t))) thn-block els-block))]

    [(Begin es body)
     (foldr (lambda (expr acc) (explicate_effect expr acc))
            (explicate_pred body thn els)
            es)]
    
    [else (error "explicate_pred: unhandled condition" cnd)]))


(define (explicate_tail e)
  (match e
    [(Var x) (Return (Var x))]
    [(Int n) (Return (Int n))]
    [(Bool b) (Return (Bool b))]
    [(Void) (Return (Void))]

    [(FunRef f n) (Return (FunRef f n))]
    [(Apply f args) (TailCall f args)]

    [(GlobalValue name) (Return (GlobalValue name))]
    [(Allocate len type) (Return (Allocate len type))]
    [(Collect bytes) (Seq (Collect bytes) (Return (Void)))]

    [(Let x rhs body)
     (explicate_assign rhs x (explicate_tail body))]
    [(Prim op es) (Return (Prim op es))]
    [(If cnd thn els) 
      (explicate_pred cnd (explicate_tail thn) (explicate_tail els))]

    [(GetBang x) (Return (Var x))]
    [(SetBang var rhs)
     (explicate_assign rhs var (Return (Void)))]
    [(Begin es body)
     (foldr (lambda (expr acc) (explicate_effect expr acc))
            (explicate_tail body)
            es)]
    [(WhileLoop cnd body)
     (explicate_effect e (Return (Void)))]

    [else #f]))


(define (explicate_assign e x cont)
  (match e
    [(Var y) (Seq (Assign (Var x) (Var y)) cont)]
    [(Int n) (Seq (Assign (Var x) (Int n)) cont)]
    [(Bool b) (Seq (Assign (Var x) (Bool b)) cont)]
    [(Void) (Seq (Assign (Var x) (Void)) cont)]

    [(FunRef f n) (Seq (Assign (Var x) (FunRef f n)) cont)]
    [(Apply f args) (Seq (Assign (Var x) (Call f args)) cont)]

    [(GlobalValue name) (Seq (Assign (Var x) (GlobalValue name)) cont)]
    [(Allocate len type) (Seq (Assign (Var x) (Allocate len type)) cont)]
    [(Collect bytes) (Seq (Collect bytes) (Seq (Assign (Var x) (Void)) cont))]

    [(Let y rhs body) (explicate_assign rhs y (explicate_assign body x cont))]
    [(Prim op es) (Seq (Assign (Var x) (Prim op es)) cont)]
    [(If cnd thn els) 
      (let ([c-block (create_block cont)])
       (explicate_pred cnd 
                       (explicate_assign thn x c-block)
                       (explicate_assign els x c-block)))]
                       
    [(GetBang y) (Seq (Assign (Var x) (Var y)) cont)]
    [(SetBang var rhs)
     (explicate_assign rhs var (Seq (Assign (Var x) (Void)) cont))]
    [(Begin es body)
     (foldr (lambda (expr acc) (explicate_effect expr acc))
            (explicate_assign body x cont) es)]
    [(WhileLoop cnd body)
     (explicate_effect e (Seq (Assign (Var x) (Void)) cont))]
     
    [else (error "explicate_assign unhandled" e)]))

(define (explicate-def d)
  (match d
    [(Def name params ret-type info body)
     (set! basic-blocks (make-hash))     
     (define start-tail (explicate_tail body))
     (define start-label (string->symbol (format "~a_start" name)))     
     (define blocks
       (cons (cons start-label start-tail)
             (hash->list basic-blocks)))             
     (Def name params ret-type info blocks)]))

;; explicate-control : LmonRef -> CFun
(define (explicate-control p)
  (match p
    [(ProgramDefs info defs)
     (ProgramDefs info (map explicate-def defs))]))

;;;;;;;;;;;;;;;;;;;;;;



;;; select start

(define (align16 n)
  (if (zero? (modulo n 16)) n (+ n 8)))

(define (var-name-of a)
  (match a
    [(Var y) y]
    [else #f]))

(define (compute-tag type)
  (match type
    [`(Vector ,ts ...)
     (define len (length ts))
     (define ptr-mask
       (for/fold ([mask 0]) ([t ts] [i (in-naturals)])
         (match t
           [`(Vector ,_ ...) (bitwise-ior mask (arithmetic-shift 1 i))]
           [_ mask])))
     (bitwise-ior 1 
                  (arithmetic-shift len 1) 
                  (arithmetic-shift ptr-mask 7))]
    [_ (error "compute-tag: expected Vector type, got" type)]))

(define (select-arg e)
  (match e
    [(Int n) (Imm n)]
    [(Var x) (Var x)]
    [(Bool #t) (Imm 1)]
    [(Bool #f) (Imm 0)]
    [(Void) (Imm 0)]
    [else (error "select-arg: non-atomic" e)]))

(define (select-stmt s)
  (match s

    [(Assign (Var x) (FunRef f n))
     (list (Instr 'leaq (list (Global f) (Var x))))]
    [(Assign (Var x) (Call f args))
     (append
      (for/list ([arg args] [r arg-registers])
        (Instr 'movq (list (select-arg arg) (Reg r))))
      (list (IndirectCallq (select-arg f) (length args))
            (Instr 'movq (list (Reg 'rax) (Var x)))))]
            
    [(Call f args)
     (append
      (for/list ([arg args] [r arg-registers])
        (Instr 'movq (list (select-arg arg) (Reg r))))
      (list (IndirectCallq (select-arg f) (length args))))]


    [(Assign (Var x) (GlobalValue label))
     (list (Instr 'movq (list (Global label) (Var x))))]
  
    [(Assign (Var x) (Allocate len type))
     (let ([tag (compute-tag type)])
       (list (Instr 'movq (list (Global 'free_ptr) (Reg 'r11)))
             (Instr 'addq (list (Imm (* 8 (+ len 1))) (Global 'free_ptr)))
             (Instr 'movq (list (Imm tag) (Deref 'r11 0)))
             (Instr 'movq (list (Reg 'r11) (Var x)))))]

    [(Assign (Var x) (Prim 'vector-ref (list tup (Int n))))
     (list (Instr 'movq (list (select-arg tup) (Reg 'r11)))
           (Instr 'movq (list (Deref 'r11 (* 8 (+ n 1))) (Var x))))]

    [(Assign (Var x) (Prim 'vector-set! (list tup (Int n) rhs)))
     (list (Instr 'movq (list (select-arg tup) (Reg 'r11)))
           (Instr 'movq (list (select-arg rhs) (Deref 'r11 (* 8 (+ n 1)))))
           (Instr 'movq (list (Imm 0) (Var x))))]

    [(Assign (Var x) (Prim 'vector-length (list tup)))
     (list (Instr 'movq (list (select-arg tup) (Reg 'r11)))
           (Instr 'movq (list (Deref 'r11 0) (Var x)))
           (Instr 'sarq (list (Imm 1) (Var x)))
           (Instr 'andq (list (Imm 63) (Var x))))]

    [(Prim 'vector-set! (list tup (Int n) rhs))
     (list (Instr 'movq (list (select-arg tup) (Reg 'r11)))
           (Instr 'movq (list (select-arg rhs) (Deref 'r11 (* 8 (+ n 1))))))]

    [(Collect bytes)
     (list (Instr 'movq (list (Reg 'r15) (Reg 'rdi)))
           (Instr 'movq (list (Imm bytes) (Reg 'rsi)))
           (Callq 'collect 2))]

    [(Prim 'read '()) (list (Callq 'read_int 0))]

    [(Assign (Var x) (Prim (and op (or 'eq? '< '<= '> '>=)) (list a1 a2)))
      (let ([cc (match op ['eq? 'e] ['< 'l] ['<= 'le] ['> 'g] ['>= 'ge])])
        (list (Instr 'cmpq (list (select-arg a2) (select-arg a1)))
              (Instr 'set (list cc (ByteReg 'al)))
              (Instr 'movzbq (list (ByteReg 'al) (Var x)))))]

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

(define (select-tail t concl-label)
  (match t

    [(TailCall f args)
     (append
      (for/list ([arg args] [r arg-registers])
        (Instr 'movq (list (select-arg arg) (Reg r))))
      (list (TailJmp (select-arg f) (length args))))]
      
    [(Return (FunRef f n))
     (list (Instr 'leaq (list (Global f) (Reg 'rax)))
           (Jmp concl-label))]

    [(Return (GlobalValue label))
     (list (Instr 'movq (list (Global label) (Reg 'rax)))
           (Jmp concl-label))]

    [(Return (Allocate len type))
     (let ([tag (compute-tag type)])
       (list (Instr 'movq (list (Global 'free_ptr) (Reg 'r11))) 
             (Instr 'addq (list (Imm (* 8 (+ len 1))) (Global 'free_ptr)))
             (Instr 'movq (list (Imm tag) (Deref 'r11 0)))
             (Instr 'movq (list (Reg 'r11) (Reg 'rax)))
             (Jmp concl-label)))]

    [(Return (Prim 'vector-ref (list tup (Int n))))
     (list (Instr 'movq (list (select-arg tup) (Reg 'r11)))
           (Instr 'movq (list (Deref 'r11 (* 8 (+ n 1))) (Reg 'rax)))
           (Jmp concl-label))]

    [(Return (Prim 'vector-set! (list tup (Int n) rhs)))
     (list (Instr 'movq (list (select-arg tup) (Reg 'r11)))
           (Instr 'movq (list (select-arg rhs) (Deref 'r11 (* 8 (+ n 1)))))
           (Instr 'movq (list (Imm 0) (Reg 'rax)))
           (Jmp concl-label))]

    [(Return (Prim 'vector-length (list tup)))
     (list (Instr 'movq (list (select-arg tup) (Reg 'r11)))
           (Instr 'movq (list (Deref 'r11 0) (Reg 'rax)))
           (Instr 'sarq (list (Imm 1) (Reg 'rax)))
           (Instr 'andq (list (Imm 63) (Reg 'rax)))
           (Jmp concl-label))]
    [(Goto label) (list (Jmp label))]

    [(IfStmt (Prim (and op (or 'eq? '< '<= '> '>=)) (list a1 a2)) (Goto thn) (Goto els))
     (let ([cc (match op ['eq? 'e] ['< 'l] ['<= 'le] ['> 'g] ['>= 'ge])])
       (list (Instr 'cmpq (list (select-arg a2) (select-arg a1)))
             (JmpIf cc thn)
             (Jmp els)))]

    [(Return (Var x))
     (list (Instr 'movq (list (Var x) (Reg 'rax)))
           (Jmp concl-label))]
    [(Return (Int n))
     (list (Instr 'movq (list (Imm n) (Reg 'rax)))
           (Jmp concl-label))]
    [(Return (Bool b))
     (list (Instr 'movq (list (select-arg (Bool b)) (Reg 'rax)))
           (Jmp concl-label))]
    [(Return (Void))
        (list (Instr 'movq (list (Imm 0) (Reg 'rax)))
              (Jmp concl-label))]
    [(Return (Prim '+ (list a1 a2)))
     (list (Instr 'movq (list (select-arg a1) (Reg 'rax)))
           (Instr 'addq (list (select-arg a2) (Reg 'rax)))
           (Jmp concl-label))]
    [(Return (Prim '- (list a)))
     (list (Instr 'movq (list (select-arg a) (Reg 'rax)))
           (Instr 'negq (list (Reg 'rax)))
           (Jmp concl-label))]
    [(Return (Prim '- (list a1 a2)))
     (list (Instr 'movq (list (select-arg a1) (Reg 'rax)))
           (Instr 'subq (list (select-arg a2) (Reg 'rax)))
           (Jmp concl-label))]
    [(Return (Prim 'read '()))
     (list (Callq 'read_int 0)
           (Jmp concl-label))]
    [(Seq s tail)
     (append (select-stmt s)
             (select-tail tail concl-label))]))

(define (select-def d)
  (match d
    [(Def name params ret-type info blocks)
     (define concl-label (string->symbol (format "~a_conclusion" name)))
     (define start-label (string->symbol (format "~a_start" name)))
     (define param-moves
       (for/list ([p params] [r arg-registers])
         (match p
           [`(,x : ,t)
            (Instr 'movq (list (Reg r) (Var x)))])))

     (define new-blocks
       (for/list ([b blocks])
         (match b
           [(cons label tail)
            (define instrs (select-tail tail concl-label))
            (define final-instrs
              (if (eq? label start-label)
                  (append param-moves instrs)
                  instrs))
            (cons label (Block '() final-instrs))])))
     (define new-info (dict-set info 'num-params (length params)))
     (Def name '() ret-type new-info new-blocks)]))

;; select-instructions : CFun -> x86Def_callq*
(define (select-instructions p)
  (match p
    [(ProgramDefs info defs)
     (X86ProgramDefs info (map select-def defs))]))


;;; select end


;;;; liveness start (A7);;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (arg-loc a)
  (match a
    [(Var x) (set (Var x))]
    [(Reg r) (set (Reg r))]

    [(Deref r _) (set (Reg r))]
    [(ByteReg r)
     (set (Reg (match r
                 [(or 'ah 'al) 'rax]
                 [(or 'bh 'bl) 'rbx]
                 [(or 'ch 'cl) 'rcx]
                 [(or 'dh 'dl) 'rdx])))]
    [else (set)]))

(define caller-saved-regs
  (set (Reg 'rax) (Reg 'rcx) (Reg 'rdx) (Reg 'rsi)
       (Reg 'rdi) (Reg 'r8) (Reg 'r9) (Reg 'r10) (Reg 'r11)))

(define arg-regs
  (list (Reg 'rdi) (Reg 'rsi) (Reg 'rdx) (Reg 'rcx) (Reg 'r8) (Reg 'r9)))

(define (call-arg-regs arity)
  (let loop ([i arity] [acc (set)])
    (if (<= i 0) acc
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
       ['cmpq (set-union (arg-loc (first args)) (arg-loc (second args)))]
       ['xorq (set-union (arg-loc (first args)) (arg-loc (second args)))]
       ['set (set)]
       ['movzbq (arg-loc (first args))]
       ['leaq (arg-loc (first args))]
       ['sarq (set-union (arg-loc (first args)) (arg-loc (second args)))]
       ['andq (set-union (arg-loc (first args)) (arg-loc (second args)))]
       [else (set)])]
    [(Callq _ arity) (call-arg-regs arity)]    
    [(IndirectCallq target arity)
     (set-union (arg-loc target) (call-arg-regs arity))]
    [(TailJmp target arity)
     (set-union (arg-loc target) (call-arg-regs arity))]
     
    [(Jmp _) (set)]
    [(JmpIf _ _) (set)]
    [(Retq) (set)]
    [else (set)]))

(define (instr-W instr)
  (match instr
    [(Instr op args)
     (match op
       ['movq (arg-loc (second args))]
       ['addq (arg-loc (second args))]
       ['subq (arg-loc (second args))]
       ['negq (arg-loc (first args))]
       ['popq (arg-loc (first args))]
       ['xorq (arg-loc (second args))]
       ['set (arg-loc (second args))] 
       ['movzbq (arg-loc (second args))]

       ['leaq (arg-loc (second args))]

       ['sarq (arg-loc (second args))]
       ['andq (arg-loc (second args))]
       [else (set)])]

    [(Callq _ _) caller-saved-regs]
    [(IndirectCallq _ _) caller-saved-regs]
    [(TailJmp _ _) (set)] 
    
    [(Jmp _) (set)]
    [(JmpIf _ _) (set)]
    [(Retq) (set)]
    [else (set)]))

(define (analyze-block instrs live-after)
  (let loop ([rev (reverse instrs)]
             [cur live-after]
             [acc '()])
    (if (null? rev)
        (values cur acc)
        (let* ([instr (car rev)])
          (match instr
            [(Jmp label)
             (loop (cdr rev) cur (cons cur acc))]
            [(JmpIf cc label)
             (loop (cdr rev) cur (cons cur acc))]
            [_
             (define r (instr-R instr))
             (define w (instr-W instr))
             (define nxt (set-union r (set-subtract cur w)))
             (loop (cdr rev) nxt (cons cur acc))])))))

(define (analyze_dataflow G transfer bottom join)
  (define initial-state
    (for/fold ([h (hash)]) ([v (get-vertices G)])
      (hash-set h v bottom)))

  (define initial-worklist (list->set (get-vertices G)))
  
  (let loop ([wl initial-worklist]
             [state initial-state])
    (if (set-empty? wl) state
        ;; else
        (let* ([u (set-first wl)]
               [rest-wl (set-rest wl)]
               [preds-in-G (get-neighbors (transpose G) u)]

               [in-state (for/fold ([acc bottom]) ([p preds-in-G])
                           (join acc (hash-ref state p bottom)))]
                           
               [old-out (hash-ref state u bottom)]
               [new-out (transfer u in-state)])
               
          (if (equal? old-out new-out)
              (loop rest-wl state)
              (let ([succs-in-G (get-neighbors G u)])
                (loop (set-union rest-wl (list->set succs-in-G))
                      (hash-set state u new-out))))))))


(define (uncover-live-def d)
  (match d
    [(Def name params ret-type info blocks)
     (define concl-label (string->symbol (format "~a_conclusion" name)))
     (define cfg (multigraph (make-hash)))

     (for ([b blocks])
       (add-vertex! cfg (car b)))
     (add-vertex! cfg concl-label) 
     
     (for ([b blocks])
       (define u (car b))
       (match (cdr b)
         [(Block _ instrs)
          (for ([inst instrs])
            (match inst
              [(Jmp v) (add-directed-edge! cfg u v)]
              [(JmpIf _ v) (add-directed-edge! cfg u v)]
              [_ (void)]))]))

     (define tcfg (transpose cfg))
     (define new-blocks-alist (make-hash))

     (define (transfer label live-after)
       (if (eq? label concl-label)
           (set (Reg 'rax) (Reg 'rsp))

           (match (dict-ref blocks label #f)
             [(Block binfo instrs)
              (define-values (new-live-before live-afters) 
                (analyze-block instrs live-after))
              (define new-binfo (dict-set binfo 'live-after live-afters))
              (hash-set! new-blocks-alist label (Block new-binfo instrs))
              new-live-before]
             [#f (set)])))

     (analyze_dataflow tcfg transfer (set) set-union)     
     (define final-blocks
       (for/list ([b blocks])
         (define label (car b))
         (cons label (hash-ref new-blocks-alist label))))
         
     (Def name params ret-type info final-blocks)]))

(define (uncover_live p)
  (match p
    [(X86ProgramDefs info defs)
     (X86ProgramDefs info (map uncover-live-def defs))]))


;;;;;;;;;;;;;;;;;;;;;;


(define (build-interference-def d)
  (match d
    [(Def name params ret-type info blocks)
     (define G (undirected-graph '()))
     (define locals-types (dict-ref info 'locals-types '()))
     (define (is-tuple-type? var)
       (match var
         [(Var x)
          (match (dict-ref locals-types x #f)
            [(cons 'Vector _) #t]
            [_ #f])]
         [_ #f]))
     (for ([r '(rax rcx rdx rsi rdi r8 r9 r10 r11 rbx r12 r13 r14 r15 rbp rsp)])
       (add-vertex! G (Reg r)))

     (for ([b blocks])
       (match b
         [(cons label (Block binfo instrs))
          (define live-after-list (dict-ref binfo 'live-after))

          (for ([live-set live-after-list])
            (for ([v live-set])
              (add-vertex! G v)))

          (for ([inst instrs]
                [live-set live-after-list])
            (match inst
              [(Instr (or 'movq 'movzbq) (list s d))
               (for ([d-loc (arg-loc d)]) 
                 (for ([v live-set])
                   (unless (or (equal? v d-loc) 
                               (set-member? (arg-loc s) v))
                     (add-edge! G d-loc v))))]

              [(or (Callq _ _) (IndirectCallq _ _))
               (for ([v live-set])
                 (when (is-tuple-type? v)
                   (for ([r '(rbx r12 r13 r14)])
                     (add-edge! G v (Reg r)))))                    
               (for ([d-loc (instr-W inst)])
                 (for ([v live-set])
                   (unless (equal? v d-loc)
                     (add-edge! G d-loc v))))]

              [else
               (for ([d-loc (instr-W inst)])
                 (for ([v live-set])
                   (unless (equal? v d-loc)
                     (add-edge! G d-loc v))))]))]))
                     
     (define new-info (dict-set info 'conflicts G))
     (Def name params ret-type new-info blocks)]))

;; build-interference : x86Def_callq* -> x86Def_callq*
(define (build-interference p)
  (match p
    [(X86ProgramDefs info defs)
     (X86ProgramDefs info (map build-interference-def defs))]))

;;; now need to cdo graph coloring, greedy max saturation first algorithm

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
        c)))

(define (apply-colors d colors)
  (match d
    [(Def name params ret-type info blocks)
     (define locals-types (dict-ref info 'locals-types '()))
     
     (define (is-tuple-type? var)
       (match var
         [(Var x)
          (match (dict-ref locals-types x #f)
            [(cons 'Vector _) #t]
            [_ #f])]
         [_ #f]))

     (define (convert-arg-color a)
       (match a
         [(Var x)
          (define c (hash-ref colors a))
          (cond
            [(<= 0 c 10)
             (Reg (match c
                    [0 'rcx] [1 'rdx] [2 'rsi] [3 'rdi] [4 'r8] [5 'r9] 
                    [6 'r10] [7 'rbx] [8 'r12] [9 'r13] [10 'r14]))]
            [(>= c 11)
             (if (is-tuple-type? a)
                 (let ([offset (* -8 (- c 10))]) (Deref 'r15 offset))
                 (let ([extra (* -8 (- c 10))]) (Deref 'rbp extra)))]
            [else
             (Reg (match c [-1 'rax] [-2 'rsp] [-3 'rbp] [-4 'r11] [-5 'r15]))])]
         [else a]))

     ;; Count spills
     (define max-color-regular -1)
     (define max-color-root -1)
     (for ([(v c) (in-hash colors)])
       (when (>= c 11)
         (if (is-tuple-type? v)
             (set! max-color-root (max max-color-root c))
             (set! max-color-regular (max max-color-regular c)))))

     (define root-spills (if (>= max-color-root 11) (+ 1 (- max-color-root 11)) 0))
     (define regular-spills (if (>= max-color-regular 11) (+ 1 (- max-color-regular 11)) 0))
     (define stack-space (align16 (* 8 regular-spills)))


      (define used-callee-vals (filter (lambda (c) (<= 7 c 10)) (hash-values colors)))
      (define used-callee-regs (for/set ([c used-callee-vals])
                                (match c 
                                  [7 'rbx] [8 'r12] [9 'r13] [10 'r14])))

     (define new-info (dict-set* info 
                                 'stack-space stack-space
                                 'num-root-spills root-spills
                                 'used-callee used-callee-regs))
                                 
     (define new-blocks
       (for/list ([b blocks])
         (match b
           [(cons label (Block binfo instrs))
            (define new-instrs
              (map (lambda (i)
                     (match i
                       [(Instr op args)
                        (Instr op (map convert-arg-color args))]
                       [(IndirectCallq target arity)
                        (IndirectCallq (convert-arg-color target) arity)]
                       [(TailJmp target arity)
                        (TailJmp (convert-arg-color target) arity)]
                       [else i]))
                   instrs))
            (cons label (Block binfo new-instrs))])))            
     (Def name params ret-type new-info new-blocks)]))

(define (allocate-def d)
  (match d
    [(Def name params ret-type info blocks)
     (define G (dict-ref info 'conflicts))
     (define initial-saturation (make-hash))
     (define initial-colors (make-hash))

     (define (reg->color r)
       (match r
         ['rcx 0] ['rdx 1] ['rsi 2] ['rdi 3] ['r8 4] ['r9 5] 
         ['r10 6] ['rbx 7] ['r12 8] ['r13 9] ['r14 10]
         ['rax -1] ['rsp -2] ['rbp -3] ['r11 -4] ['r15 -5]
         [else (error "Unknown register" r)]))
         
     (for ([u (get-vertices G)])
       (match u
         [(Reg r) 
          (define c (reg->color r))
          (hash-set! initial-colors u c)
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
           (apply-colors d colors)
           ;; else :
           (let* ([u (pick-max-saturation W saturation)]
                  [unavailable-colors (hash-ref saturation u (set))]
                  [c (find-mex unavailable-colors)])
             (hash-set! colors u c)            
             (for ([v (get-neighbors G u)])
               (when (set-member? W v)
                 (define s (hash-ref saturation v (set)))
                 (hash-set! saturation v (set-add s c))))
             (loop (set-remove W u) saturation colors))))]))

(define (allocate-registers p)
  (match p
    [(X86ProgramDefs info defs)
     (X86ProgramDefs info (map allocate-def defs))]))




;;;; liveness end (A7);;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (big-imm? a)
  (and (Imm? a)
       (> (abs (Imm-value a)) 65536)))

(define (patch-arg op args)
  (if (<= (length args) 1)
      (list (Instr op args))
      ;; else:
      (let ([a1 (first args)]
            [a2 (second args)])
        (cond
          [(and (eq? op 'leaq) (not (Reg? a2)))
           (list (Instr 'leaq (list a1 (Reg 'rax)))
                 (Instr 'movq (list (Reg 'rax) a2)))]

          [(and (eq? op 'movzbq) (Deref? a2))
           (list (Instr 'movzbq (list a1 (Reg 'rax)))
                 (Instr 'movq (list (Reg 'rax) a2)))]

          [(and (eq? op 'cmpq) (Imm? a2))
          (list (Instr 'movq (list a2 (Reg 'rax)))
                (Instr op (list a1 (Reg 'rax))))]

          [(and (Deref? a1) (Deref? a2))
           (list (Instr 'movq (list a1 (Reg 'rax)))
                 (Instr op (list (Reg 'rax) a2)))]

          [(big-imm? a1)
           (list (Instr 'movq (list a1 (Reg 'rax)))
                 (Instr op (list (Reg 'rax) a2)))]

          [(big-imm? a2)
           (list (Instr 'movq (list a2 (Reg 'rax)))
                 (Instr op (list a1 (Reg 'rax))))]                 
          [else (list (Instr op args))]))))

(define (patch-instr instr)
  (match instr
    [(Callq l n) (list (Callq l n))]
    
    [(IndirectCallq t n) (list (IndirectCallq t n))]

    [(TailJmp t n)
     (if (equal? t (Reg 'rax))
         (list (TailJmp t n))
         (list (if (Global? t)
                   (Instr 'leaq (list t (Reg 'rax)))
                   (Instr 'movq (list t (Reg 'rax))))
               (TailJmp (Reg 'rax) n)))]
               
    [(Jmp l) (list (Jmp l))]
    [(JmpIf cc l) (list (JmpIf cc l))]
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

(define (patch-def d)
  (match d
    [(Def name params ret-type info blocks)
     (define new-blocks
       (for/list ([b blocks])
         (cons (car b) (patch-block (cdr b)))))
     (Def name params ret-type info new-blocks)]))

;; patch-instructions : x86Def_callq* -> x86Def_callq*
(define (patch-instructions p)
  (match p
    [(X86ProgramDefs info defs)
     (X86ProgramDefs info (map patch-def defs))]))


;;;;;;;;;;;;;;;
(define (prelude-and-conclusion p)
  (match p
    [(X86ProgramDefs info defs)
     (define all-blocks
       (apply append
              (for/list ([d defs])
                (match d
                  [(Def name params ret-type d-info blocks)
                   (define stack-space (dict-ref d-info 'stack-space 0))
                   (define callee-list (set->list (dict-ref d-info 'used-callee (set))))
                   (define callee-space (* 8 (length callee-list)))
                   (define total-size (align16 (+ stack-space callee-space)))

                   (define root-spills (dict-ref d-info 'num-root-spills 0))
                   (define root-space (* 8 root-spills))

                   (define prelude-label name) 
                   (define start-label (string->symbol (format "~a_start" name)))
                   (define conc-label (string->symbol (format "~a_conclusion" name)))

                   (define main-init
                     (if (eq? name 'main)
                         (list (Instr 'movq (list (Imm 65536) (Reg 'rdi)))
                               (Instr 'movq (list (Imm 65536) (Reg 'rsi)))
                               (Callq 'initialize 2)
                               (Instr 'movq (list (Global 'rootstack_begin) (Reg 'r15))))
                         '()))

                   (define pop-frame-instrs
                     (flatten
                      (list (Instr 'subq (list (Imm root-space) (Reg 'r15)))
                            (for/list ([r callee-list] [i (in-naturals)])
                              (let ([offset (+ stack-space (* 8 i) 8)])
                                (Instr 'movq (list (Deref 'rbp (- offset)) (Reg r)))))
                            (Instr 'addq (list (Imm total-size) (Reg 'rsp)))
                            (Instr 'popq (list (Reg 'rbp))))))

                   (define prelude-instrs
                     (flatten
                      (list (Instr 'pushq (list (Reg 'rbp)))
                            (Instr 'movq  (list (Reg 'rsp) (Reg 'rbp)))
                            (Instr 'subq  (list (Imm total-size) (Reg 'rsp)))
                            (for/list ([r callee-list] [i (in-naturals)])
                              (let ([offset (+ stack-space (* 8 i) 8)])
                                (Instr 'movq (list (Reg r) (Deref 'rbp (- offset))))))                            
                            main-init 
                            (for/list ([i (in-range root-spills)])
                              (Instr 'movq (list (Imm 0) (Deref 'r15 (* 8 i)))))
                            (Instr 'addq (list (Imm root-space) (Reg 'r15)))
                            (Jmp start-label))))

                   (define conclusion-instrs
                     (append pop-frame-instrs (list (Retq))))

                   (define patched-blocks
                     (for/list ([b blocks])
                       (match b
                         [(cons label (Block binfo instrs))
                          (define new-instrs
                            (flatten
                             (for/list ([inst instrs])
                               (match inst
                                 [(TailJmp t arity)
                                  (append pop-frame-instrs (list (IndirectJmp t)))]
                                 [else inst]))))
                          (cons label (Block binfo new-instrs))])))

                   (append (list (cons prelude-label (Block '() prelude-instrs)))
                           patched-blocks
                           (list (cons conc-label (Block '() conclusion-instrs))))]))))                   
     (X86Program info all-blocks)]))



;; Define the compiler passes to be used by interp-tests and the grader
;; Note that your compiler file (the file that defines the passes)
;; must be named "compiler.rkt"
(define compiler-passes
  `(

    ("shrink" ,shrink ,interp-Lfun ,type-check-Lfun)
    ("uniquify" ,uniquify ,interp-Lfun ,type-check-Lfun)
    ("reveal-functions" ,reveal-functions ,#f ,#f)
    ("limit-functions" ,limit-functions ,#f ,#f)
    ("uncover-get!" ,uncover-get! ,#f ,#f)
    ("has-type" ,type-check-Lfun-has-type ,#f ,#f)
    ("expose allocation" ,expose-allocation ,#f ,#f)
    ("remove complex opera*" ,remove-complex-opera* ,#f ,#f)
    ("explicate control" ,explicate-control ,interp-Cfun ,type-check-Cfun)
    ("select_instructions" ,select-instructions ,interp-pseudo-x86-3)
    ("uncover_live" ,uncover_live ,interp-pseudo-x86-3)
    ("build interference graph" ,build-interference ,interp-x86-3)
    ("allocate registers" ,allocate-registers ,interp-x86-3)
    ("patch instructions" ,patch-instructions ,interp-x86-3)
    ("prelude-and-conclusion" ,prelude-and-conclusion ,#f ,#f)
    ))