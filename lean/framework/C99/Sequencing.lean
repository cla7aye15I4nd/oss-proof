import C99.Threads

/-! Dynamic scalar access ranges of unsequenced expression operands. -/

namespace C99.Sem.BinarySequencing

open Machine

structure Access where
  bid : BlockId
  firstBit : Int
  pastLastBit : Int
  writes : Bool

def Access.ofPlace (writes : Bool) (tags : TypeEnv) (b : BlockId) (off : Int64) (ty : CTy) :
    Option Access :=
  if !writes && ty.isArray then none else
  let base := off.toInt * 8
  let (start, bits) := match ty.unqual with
    | .bitField _ width shift => (base + shift, width)
    | _ => (base, sizeofTy tags ty * 8)
  if bits == 0 then none else some ⟨b, start, start + bits, writes⟩

def Access.conflicts (a b : Access) : Bool :=
  (a.writes || b.writes) && a.bid == b.bid && a.firstBit < b.pastLastBit && b.firstBit < a.pastLastBit

/-- Accesses of the completed siblings and of the operand currently being evaluated. -/
structure Operand where
  previous : List Access
  current : List Access

def Operand.record (a : Access) (group : Operand) : Option Operand := do
  guard (!group.previous.any (a.conflicts ·))
  return { group with current := a :: group.current }

/-- An assignment store or selected-element load belongs to enclosing operands.
A compound assignment also reads its original destination as a left operand. -/
def regroup (tags : TypeEnv) (es : ExprState) (history : List Operand) : List Operand :=
  match es with
  | .eval .rval (.binary ..) _ | .eval .rval (.assign ..) _ | .eval _ (.index ..) _ | .eval .rval (.call ..) _ => ⟨[], []⟩ :: history
  | .ret (.lval b off ty ..) (.assignLhsF op _ :: _) => history.modifyHead fun g =>
    let old := if op == .eq then none else Access.ofPlace false tags b off ty
    ⟨old.toList ++ g.current ++ g.previous, []⟩
  | .ret _ (.binLhsF .. :: _) | .ret _ (.indexBaseF .. :: _)
  | .ret _ (.callFnF (_ :: _) :: _)
  | .ret _ (.callArgF _ _ _ (_ :: _) :: _) => history.modifyHead fun g => ⟨g.current ++ g.previous, []⟩
  | .ret _ (.binRhsF .. :: _) | .ret _ (.assignRhsF .. :: _) | .ret _ (.indexIdxF .. :: _)
  | .ret _ (.callFnF [] :: _) | .ret _ (.callArgF _ _ _ [] :: _) => history.tail
  | _ => history

def nextHistory (prog : Prog) (cfg : PointerConfig) (env : Env) (m : Mem)
    (es : ExprState) (history : List Operand) : Option (List Operand) :=
  let active := regroup prog.tags es history
  let event := foldExprAccess none (Access.ofPlace false) (Access.ofPlace true) (Access.ofPlace true) prog cfg env m es
  match event with | some a => active.mapM (Operand.record a) | none => some active

def callDepth : Cont → Nat
  | .stop _ => 0
  | .callFrame _ _ _ _ _ _ k => callDepth k + 1
  | .stmts _ k | .blockEnd _ _ k | .loop _ _ _ _ k | .switchCont k => callDepth k

/-- Histories by call depth. Arguments belong to the caller and a callee starts fresh. -/
abbrev History := Nat → List Operand

def advance (p : Prog) (cfg : PointerConfig) (h : History) : RunState → Option History
  | .running (.expr es _ _) env _ m _ k => do
    let n := callDepth k
    let active ← nextHistory p cfg env m es (h n)
    return fun d => if d == n then active else if d < n then h d else []
  | _ => some h

/-- Follow the core step, sending an operand conflict to UB. -/
def Step (p : Prog) (cfg : PointerConfig) (ext : ExtHandler) (s t : RunState × History) : Prop :=
  ∃ out, Sem.Step p cfg ext s.1 out ∧ t = (advance p cfg s.2 s.1).elim (.ub, s.2) (out, ·)

/-- Start at a public call state before the first source expression is evaluated. -/
def Safe (p : Prog) (cfg : PointerConfig) (ext : ExtHandler) (s : RunState) : Prop :=
  ∀ t, Star (Step p cfg ext) (s, fun _ => []) t → t.1 ≠ .ub

end C99.Sem.BinarySequencing
