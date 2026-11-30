import C99.Proof.VCGen.State

/-!
# Annotated AST for Functional VCGen (`C99.Proof.VCGen.AnnAST`)

Mirrors `C99.CStmt` with optional loop invariants/measures (`whileLoop`,
`doWhileLoop`) and linear control-flow join annotations (`ifJoin`), plus a
zero-overhead structural wrapper `ofCStmt` for loop-free blocks (`DO16`, `switch`,
straight-line code). 100% zlib-agnostic.
-/

namespace C99.Proof.VCGen

open C99

inductive AnnStmt where
  | nop
  | expr (e : CExpr)
  | decl (d : VarDecl)
  | decls (ds : List VarDecl)
  | block (ss : List AnnStmt)
  | ifStmt (c : CExpr) (t : AnnStmt) (f? : Option AnnStmt)
  | ifJoin (c : CExpr) (t : AnnStmt) (f? : Option AnnStmt) (J : SymState → Prop)
  | whileLoop (c : CExpr) (body : AnnStmt) (Inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
  | doWhileLoop (body : AnnStmt) (c : CExpr) (Inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
  | forLoop (init? : Option CExpr) (cond? : Option CExpr) (step? : Option CExpr)
      (body : AnnStmt) (Inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat)
  | switchStmt (scrut : CExpr) (body : AnnStmt)
  | caseStmt (val : Int) (body : AnnStmt)
  | defaultStmt (body : AnnStmt)
  | breakStmt
  | continueStmt
  | returnStmt (val? : Option CExpr)

namespace AnnStmt

mutual
def erase : AnnStmt → CStmt
  | .nop => .nop
  | .expr e => .expr e
  | .decl d => .decl d
  | .decls ds => .decls ds
  | .block ss => .block (eraseList ss)
  | .ifStmt c t f? => .ifStmt c (erase t) (match f? with | none => none | some f => some (erase f))
  | .ifJoin c t f? _ => .ifStmt c (erase t) (match f? with | none => none | some f => some (erase f))
  | .whileLoop c body _ _ => .whileStmt c (erase body)
  | .doWhileLoop body c _ _ => .doWhileStmt (erase body) c
  | .forLoop init? cond? step? body _ _ => .forStmt init? cond? step? (erase body)
  | .switchStmt scrut body => .switchStmt scrut (erase body)
  | .caseStmt v body => .caseStmt v (erase body)
  | .defaultStmt body => .defaultStmt (erase body)
  | .breakStmt => .breakStmt
  | .continueStmt => .continueStmt
  | .returnStmt val? => .returnStmt val?

def eraseList : List AnnStmt → List CStmt
  | [] => []
  | s :: ss => erase s :: eraseList ss
end

mutual
def ofCStmt : CStmt → AnnStmt
  | .nop => .nop
  | .expr e => .expr e
  | .decl d => .decl d
  | .decls ds => .decls ds
  | .block ss => .block (ofCStmtList ss)
  | .ifStmt c t f? => .ifStmt c (ofCStmt t) (match f? with | none => none | some f => some (ofCStmt f))
  | .switchStmt scrut body => .switchStmt scrut (ofCStmt body)
  | .caseStmt v body => .caseStmt v (ofCStmt body)
  | .defaultStmt body => .defaultStmt (ofCStmt body)
  | .breakStmt => .breakStmt
  | .continueStmt => .continueStmt
  | .returnStmt val? => .returnStmt val?
  | .whileStmt c body => .whileLoop c (ofCStmt body) (fun _ _ _ => False) (fun _ => 0)
  | .doWhileStmt body c => .doWhileLoop (ofCStmt body) c (fun _ _ _ => False) (fun _ => 0)
  | .forStmt init? c? stp? body => .forLoop init? c? stp? (ofCStmt body) (fun _ _ _ => False) (fun _ => 0)
  -- Unsupported statements fail the source-body equality required by vcFn_call_sound.
  | .labelStmt _ _ | .gotoStmt _ | .asmStmt .. => .nop

def ofCStmtList : List CStmt → List AnnStmt
  | [] => []
  | s :: ss => ofCStmt s :: ofCStmtList ss
end

@[simp] theorem erase_nop : erase .nop = .nop := rfl
@[simp] theorem erase_expr (e : CExpr) : erase (.expr e) = .expr e := rfl
@[simp] theorem erase_decl (d : VarDecl) : erase (.decl d) = .decl d := rfl
@[simp] theorem erase_decls (ds : List VarDecl) : erase (.decls ds) = .decls ds := rfl
@[simp] theorem erase_block (ss : List AnnStmt) : erase (.block ss) = .block (eraseList ss) := rfl
@[simp] theorem erase_ifStmt (c : CExpr) (t : AnnStmt) (f? : Option AnnStmt) :
    erase (.ifStmt c t f?) = .ifStmt c (erase t) (f?.map erase) := by
  cases f? <;> rfl
@[simp] theorem erase_ifJoin (c : CExpr) (t : AnnStmt) (f? : Option AnnStmt) (J : SymState → Prop) :
    erase (.ifJoin c t f? J) = .ifStmt c (erase t) (f?.map erase) := by
  cases f? <;> rfl
@[simp] theorem erase_whileLoop (c : CExpr) (body : AnnStmt) (Inv : SymState → Nat → SymState → Prop)
    (meas : SymState → Nat) :
    erase (.whileLoop c body Inv meas) = .whileStmt c (erase body) := rfl
@[simp] theorem erase_doWhileLoop (body : AnnStmt) (c : CExpr) (Inv : SymState → Nat → SymState → Prop)
    (meas : SymState → Nat) :
    erase (.doWhileLoop body c Inv meas) = .doWhileStmt (erase body) c := rfl
@[simp] theorem erase_forLoop (init? cond? step? : Option CExpr) (body : AnnStmt)
    (Inv : SymState → Nat → SymState → Prop) (meas : SymState → Nat) :
    erase (.forLoop init? cond? step? body Inv meas) = .forStmt init? cond? step? (erase body) := rfl
@[simp] theorem erase_switchStmt (scrut : CExpr) (body : AnnStmt) :
    erase (.switchStmt scrut body) = .switchStmt scrut (erase body) := rfl
@[simp] theorem erase_caseStmt (v : Int) (body : AnnStmt) :
    erase (.caseStmt v body) = .caseStmt v (erase body) := rfl
@[simp] theorem erase_defaultStmt (body : AnnStmt) :
    erase (.defaultStmt body) = .defaultStmt (erase body) := rfl
@[simp] theorem erase_breakStmt : erase .breakStmt = .breakStmt := rfl
@[simp] theorem erase_continueStmt : erase .continueStmt = .continueStmt := rfl
@[simp] theorem erase_returnStmt (val? : Option CExpr) : erase (.returnStmt val?) = .returnStmt val? := rfl

@[simp] theorem eraseList_nil : eraseList [] = [] := rfl
@[simp] theorem eraseList_cons (s : AnnStmt) (ss : List AnnStmt) :
    eraseList (s :: ss) = erase s :: eraseList ss := rfl

mutual
def findSwitchAnnList (scrut : Int) (wantDef : Bool) : List AnnStmt → Option (List AnnStmt)
  | [] => none
  | hd :: tl => match findSwitchAnn scrut wantDef hd with
    | some found => some (found :: tl)
    | none => findSwitchAnnList scrut wantDef tl

def findSwitchAnn (scrut : Int) (wantDef : Bool) : AnnStmt → Option AnnStmt
  | .caseStmt v body =>
    if !wantDef && v == scrut then some body else findSwitchAnn scrut wantDef body
  | .defaultStmt body =>
    if wantDef then some body else findSwitchAnn scrut wantDef body
  | .block ss => (findSwitchAnnList scrut wantDef ss).map .block
  | _ => none
end

def findSwitchAnnTarget (scrut : Int) (s : AnnStmt) : Option AnnStmt :=
  (findSwitchAnn scrut false s).orElse fun _ => findSwitchAnn scrut true s

private theorem findSwitchAnn_sizeOf_aux (scrut : Int) (wantDef : Bool) :
    (x : AnnStmt ⊕ List AnnStmt) →
      match x with
      | .inl s => ∀ tgt, findSwitchAnn scrut wantDef s = some tgt → sizeOf tgt < sizeOf s
      | .inr ss => ∀ tgts, findSwitchAnnList scrut wantDef ss = some tgts → sizeOf tgts < sizeOf ss
  | .inl s => by
    dsimp only
    intro tgt h
    cases s with
    | caseStmt v body =>
      unfold findSwitchAnn at h
      by_cases hc : (!wantDef && v == scrut) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at h
        subst h; simp +arith
      · have hcf : (!wantDef && v == scrut) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h
        have hlt := findSwitchAnn_sizeOf_aux scrut wantDef (.inl body) tgt h
        simp only [caseStmt.sizeOf_spec]
        omega
    | defaultStmt body =>
      unfold findSwitchAnn at h
      cases wantDef
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hlt := findSwitchAnn_sizeOf_aux scrut false (.inl body) tgt h
        simp only [defaultStmt.sizeOf_spec]
        omega
      · simp only [↓reduceIte, Option.some.injEq] at h
        subst h; simp +arith
    | block ss =>
      unfold findSwitchAnn at h
      cases hs : findSwitchAnnList scrut wantDef ss with
      | none => simp [hs] at h
      | some res =>
        simp only [hs, Option.map_some, Option.some.injEq] at h
        subst h
        have hlt := findSwitchAnn_sizeOf_aux scrut wantDef (.inr ss) res hs
        simp +arith [hlt]
    | nop | expr _ | decl _ | decls _ | ifStmt _ _ _ | ifJoin _ _ _ _
    | whileLoop _ _ _ _ | doWhileLoop _ _ _ _ | forLoop _ _ _ _ _ _ | switchStmt _ _
    | breakStmt | continueStmt | returnStmt _ => cases h
  | .inr ss => by
    dsimp only
    intro tgts h
    cases ss with
    | nil => cases h
    | cons hd tl =>
      unfold findSwitchAnnList at h
      cases h1 : findSwitchAnn scrut wantDef hd with
      | some found =>
        simp only [h1, Option.some.injEq] at h
        subst h
        have hlt := findSwitchAnn_sizeOf_aux scrut wantDef (.inl hd) found h1
        simp only [List.cons.sizeOf_spec]
        omega
      | none =>
        simp only [h1] at h
        have hlt := findSwitchAnn_sizeOf_aux scrut wantDef (.inr tl) tgts h
        simp only [List.cons.sizeOf_spec]
        omega
termination_by x => match x with | .inl s => sizeOf s | .inr ss => sizeOf ss

theorem findSwitchAnnTarget_sizeOf_lt {scrut : Int} {s tgt : AnnStmt}
    (h : findSwitchAnnTarget scrut s = some tgt) :
    sizeOf tgt < sizeOf s := by
  unfold findSwitchAnnTarget Option.orElse at h
  cases hf : findSwitchAnn scrut false s with
  | some res =>
    simp only [hf, Option.some.injEq] at h
    have hlt := findSwitchAnn_sizeOf_aux scrut false (.inl s) res hf
    rwa [← h]
  | none =>
    simp only [hf] at h
    exact findSwitchAnn_sizeOf_aux scrut true (.inl s) tgt h

end AnnStmt

end C99.Proof.VCGen
