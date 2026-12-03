import C99.Threads

/-! Access tracking for the two unsequenced operands of an ordinary binary
operator. The tracked ranges use the addresses resolved by the expression
machine, including loads and stores through pointers. -/

namespace C99.Sem

open Machine

namespace BinarySequencing

structure Access where
  bid : BlockId
  firstBit : Int
  pastLastBit : Int
  writes : Bool

private def access (writes : Bool) (tags : TypeEnv) (b : BlockId) (off : Int64) (ty : CTy) :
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
  let event := foldExprAccess none (access false) (access true) (access true) prog cfg env m es
  let history ← match event with | some a => record a history | none => some history
  match es, history with
  | .eval .rval (.binary ..) _, hist => some (.left [] :: hist)
  | .ret _ (.binLhsF .. :: _), .left seen :: outer => some (.right seen :: outer)
  | .ret _ (.binRhsF .. :: _), .right _ :: outer => some outer
  | .ret _ (.binLhsF .. :: _), _ | .ret _ (.binRhsF .. :: _), _ => none
  | _, hist => some hist

/-- Start with an empty frame list and an empty operand history. Keep the
returned history for the next step. The final store of an assignment is
sequenced after the value computations of its operands and is visible to
any enclosing binary operator. -/
def step (prog : Prog) (cfg : PointerConfig) (env : Env) (m : Mem) (mods : ModSet)
    (es : ExprState) (history : List Operand) :
    Option (ExprState × Mem × ModSet × List Operand) := do
  let (es', m', mods') ← stepExprPure prog cfg env m mods es
  let history ← nextHistory prog cfg env m es history
  return (es', m', mods', history)

end BinarySequencing
end C99.Sem
