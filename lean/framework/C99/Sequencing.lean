import C99.Threads

/-! Access tracking for the two unsequenced operands of an ordinary binary
operator. The tracked ranges use the addresses resolved by the expression
machine, including loads and stores through pointers. -/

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

/-- One entry per enclosing ordinary binary operator. The left operand collects
its accesses. Each access by the right operand is checked against that list. -/
inductive Operand where
  | left (seen : List Access)
  | right (seen : List Access)

private def record (a : Access) : List Operand → Option (List Operand)
  | [] => some []
  | .left seen :: outer => return .left (a :: seen) :: (← record a outer)
  | .right seen :: outer => do
    guard (!(seen.any (a.conflicts ·)))
    return .right seen :: (← record a outer)

def nextHistory (prog : Prog) (cfg : PointerConfig) (env : Env) (m : Mem)
    (es : ExprState) (history : List Operand) : Option (List Operand) := do
  let event := foldExprAccess none (Access.ofPlace false) (Access.ofPlace true) (Access.ofPlace true) prog cfg env m es
  let history ← match event with | some a => record a history | none => some history
  match es, history with
  | .eval .rval (.binary ..) _, hist => some (.left [] :: hist)
  | .ret _ (.binLhsF .. :: _), .left seen :: outer => some (.right seen :: outer)
  | .ret _ (.binRhsF .. :: _), .right _ :: outer => some outer
  | .ret _ (.binLhsF .. :: _), _ | .ret _ (.binRhsF .. :: _), _ => none
  | _, hist => some hist

private def callDepth : Cont → Nat
  | .stop _ => 0
  | .callFrame _ _ _ _ _ _ k => callDepth k + 1
  | .stmts _ k | .blockEnd _ _ k | .loop _ _ _ _ k | .switchCont k => callDepth k

/-- Histories of active binary operands for each internal call. An argument
expression belongs to the caller. The body of the function starts a fresh
history; returning resumes any binary operands still active in the caller. -/
abbrev History := Nat → List Operand

def advance (p : Prog) (cfg : PointerConfig) (h : History) : RunState → Option History
  | .running (.expr es _ _) env _ m _ k => do
    let n := callDepth k
    let active ← nextHistory p cfg env m es (h n)
    return fun d => if d == n then active else if d < n then h d else []
  | _ => some h

/-- Follow an actual machine transition, including internal calls, allocations
and nondeterministic reads. A conflict at the current redex leads to UB. -/
def Step (p : Prog) (cfg : PointerConfig) (ext : ExtHandler) (s t : RunState × History) : Prop :=
  ∃ out, Sem.Step p cfg ext s.1 out ∧ t = (advance p cfg s.2 s.1).elim (.ub, s.2) (out, ·)

/-- Start at a public call state before the first source expression is evaluated. -/
def Safe (p : Prog) (cfg : PointerConfig) (ext : ExtHandler) (s : RunState) : Prop :=
  ∀ t, Star (Step p cfg ext) (s, fun _ => []) t → t.1 ≠ .ub

end C99.Sem.BinarySequencing
