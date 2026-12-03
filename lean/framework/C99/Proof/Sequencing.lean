import C99.Sequencing

namespace C99.Sem.BinarySequencing

open Machine

/-- Projecting a successful checked step gives exactly the original expression
transition, including its memory and write history. -/
theorem step_projects {prog cfg env m mods es hist es' m' mods' hist'}
    (h : step prog cfg env m mods es hist = some (es', m', mods', hist')) :
    stepExprPure prog cfg env m mods es = some (es', m', mods') := by
  unfold step at h
  generalize hp : stepExprPure prog cfg env m mods es = out at h
  cases out with
  | none => cases h
  | some res =>
    rcases res with ⟨es₁, m₁, mods₁⟩
    cases hhist : nextHistory prog cfg env m es hist with
    | none => simp [hhist] at h
    | some history =>
      simp [hhist] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl

private inductive Observation where
  | value (n : Nat)
  | stuck
  | fuelExhausted
  | unexpectedResult
  deriving DecidableEq, Inhabited

private def observe (env : Env) : Nat → ExprState → Mem → ModSet → List Operand → Observation
  | 0, _, _, _, _ => .fuelExhausted
  | _ + 1, .ret (.rval (.int _ v) _) [], _, _, [] => .value v.toNat
  | _ + 1, .ret _ [], _, _, _ => .unexpectedResult
  | fuel + 1, es, m, mods, history =>
    match step (progOfTUs []) {} env m mods es history with
    | some (es', m', mods', history') => observe env fuel es' m' mods' history'
    | none => .stuck

private def evaluate (e : CExpr) (qOffset : Int64 := 0) : Observation :=
  let (b, m) := Mem.empty.alloc 8 4 .rw .stack 16 (fun _ => .byte 0) (by decide) (by decide) (by decide)
  let (p, m) := m.alloc 8 8 .rw .stack 24 (fun i => (Mem.encodePtr b 0)[i]?.getD .undef)
    (by decide) (by decide) (by decide)
  let (q, m) := m.alloc 8 8 .rw .stack 32 (fun i => (Mem.encodePtr b qOffset)[i]?.getD .undef)
    (by decide) (by decide) (by decide)
  observe [("i", b, .int .i32), ("p", p, .ptr (.int .i32)), ("q", q, .ptr (.int .i32))]
    64 (.eval .rval e []) m [] []

private def i : CExpr := .var "i"
private def inc (e : CExpr) : CExpr := .incDec .postInc e
private def add (l r : CExpr) : CExpr := .binary .add l r
private def pVal : CExpr := .deref (.var "p")
private def qVal : CExpr := .deref (.var "q")

#guard evaluate (add i (inc i)) == .stuck
#guard evaluate (add (inc i) i) == .stuck
#guard evaluate (.assign .eq i (add i (.lit 1))) == .value 1
#guard evaluate (.comma (inc i) i) == .value 1
#guard evaluate (.logAnd (.lit 0) (add i (inc i))) == .value 0
#guard evaluate (add i (.comma (.lit 1) (inc i))) == .stuck
#guard evaluate (add pVal (inc qVal)) == .stuck
#guard evaluate (add pVal (inc qVal)) 4 == .value 0

end C99.Sem.BinarySequencing
