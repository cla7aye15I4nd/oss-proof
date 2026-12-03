import C99.Semantics

namespace C99.Sem.SequencingTests

open Machine

example {prog cfg ext x bop how fs ctx mods env blks m os k} :
    Step prog cfg ext (.running (.expr (.eval .rval
      (.binary bop (.var x) (.incDec how (.var x))) fs) ctx mods) env blks m os k) .ub := by
  apply Step.det_ub
  change Option.map _ (stepExprPure prog cfg env m mods
    (.eval .rval (.binary bop (.var x) (.incDec how (.var x))) fs)) = none
  simp [stepExprPure, readsThenModifies, bareOperand]

-- A call can diverge before the assignment has updated its destination.
example {prog cfg env m mods x f fs} :
    stepExprPure prog cfg env m mods (.eval .rval
      (.binary .add (.var x) (.assign .eq (.var x) (.call (.var f) []))) fs) =
      some (.eval .rval (.var x) (.binLhsF .add (.assign .eq (.var x) (.call (.var f) [])) :: fs), m, mods) :=
  rfl

private inductive Result where
  | value (n : Nat)
  | ub
  | other
  deriving DecidableEq

/-- Observe deterministic transitions of the actual statement machine. On a
running state, failure of stepDet is exactly the premise of Step.det_ub. -/
private def run : Nat → RunState → Result
  | _, .ub => .ub
  | _, .returned (.int _ n) _ _ => .value n.toNat
  | fuel + 1, s@(.running ..) =>
    match stepDet (progOfTUs []) {} s with
    | none => .ub
    | some (.next s') => run fuel s'
    | _ => .other
  | _, _ => .other

private def eval (e : CExpr) : Result :=
  let alloc (m : Mem) (base : UInt64) (ha : base.toNat % 4 = 0) :=
    m.alloc 4 4 .rw .stack base (fun _ => .byte 0) (by decide) (by decide) ha
  let (i, m) := alloc Mem.empty 16 (by decide)
  let (j, m) := alloc m 20 (by decide)
  run 64 (.running (.stmt (.returnStmt (some e)))
    [("i", i, .int .i32), ("j", j, .int .i32)] [] m ⟨0, none, none⟩ (.stop (.int .i32)))

private def i : CExpr := .var "i"
private def j : CExpr := .var "j"
private def inc (e : CExpr) : CExpr := .incDec .postInc e

#guard eval (.binary .add i (inc i)) == .ub
#guard eval (.binary .add (inc i) i) == .ub
#guard eval (.binary .add (.paren i) (.paren (.incDec .preDec (.paren i)))) == .ub
#guard eval (.binary .add i (.assign .eq i (.lit 1))) == .ub
#guard eval (.binary .add i (inc j)) == .value 0
#guard eval (.assign .eq i (.binary .add i (.lit 1))) == .value 1
#guard eval (.comma (inc i) i) == .value 1
#guard eval (.logAnd (.lit 0) (.binary .add i (inc i))) == .value 0

end C99.Sem.SequencingTests
