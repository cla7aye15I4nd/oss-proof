import Lean
import SepLogic.Calls
import SepLogic.Rules

/-!
# Small-step proof surface for symbolic `SafeN` proofs

This module provides the small body-proof vocabulary used by the C99.Logic symbolic
heap rules. `SepLogic.AutoWP` already defines `c_step` for `WPTerm` goals; the SafeN
stepper is therefore exposed as scoped syntax. Use `open scoped SepLogic.Stepper` in a
proof module that wants the SafeN interpretation.

The stepper is deliberately conservative: it handles deterministic reductions and the
core scalar/control rules, and leaves calls, memory side conditions, and loop invariants
to the caller or to the domain-specific rules.
-/

namespace C99.Logic

open Machine C99 C99.Sem C99.Proof

/-! ## Heap and function-body helpers -/

theorem PopSlots.nil {tags : TypeEnv} {atoms : List HProp} :
    PopSlots tags [] atoms atoms := rfl

theorem PopSlots.cons {tags : TypeEnv} {b : BlockId} {bs : List BlockId} {A : HProp}
    {atoms atoms' : List HProp} {i : Nat}
    (hi : nth? atoms i = some A) (hA : IsBlock b A)
    (h : PopSlots tags bs (removeAt atoms i) atoms') :
    PopSlots tags (b :: bs) atoms atoms' := ⟨i, A, hi, hA, h⟩

open Lean Elab Tactic Meta in
/-- Find an atom at any position in the known portion of the symbolic heap. -/
elab "c_nth_find" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let_expr Eq _ lhs rhs := target | throwError "expected a lookup equality"
  unless lhs.isAppOfArity ``nth? 3 do throwError "expected an atom lookup"
  let args := lhs.getAppArgs
  let index := args[2]!
  let mut spine := args[1]!
  let mut i := 0
  repeat
    let xs ← whnf spine
    let cons := xs.isAppOfArity ``List.cons 3
    unless cons || xs.isAppOfArity ``List.nil 1 do break
    let value ← if cons then mkAppM ``some #[xs.getAppArgs[1]!] else
      pure (mkApp (mkConst ``Option.none [.zero]) args[0]!)
    if ← withoutModifyingState (isDefEq value rhs) then
      let saved ← saveState
      try
        if ← isDefEq index (mkNatLit i) then
          goal.refl
          replaceMainGoal []
          return
      catch _ => pure ()
      saved.restore
    unless cons do break
    spine := xs.getAppArgs[2]!
    i := i + 1
  throwError "atom lookup did not match the symbolic heap"

macro "c_nth" : tactic => `(tactic| first | assumption | c_nth_find)

macro "c_pop" : tactic =>
  `(tactic| repeat (first
    | exact PopSlots.nil
    | (apply PopSlots.cons; c_nth; exact isBlock_slot)))

macro "c_lookup" : tactic => `(tactic| repeat (first
  | assumption
  | rfl
  | (apply lookup_cons_eq; rfl)
  | (apply lookup_paramEnv_eq; rfl)))

set_option hygiene false in
macro "c_intro" : tactic =>
  `(tactic| intro args argVals g h F m os env blks fs ctx k hco hpre hro hH hG hk)

set_option hygiene false in
macro "c_open" pat:rcasesPat : tactic =>
  `(tactic| (obtain ⟨_, $pat, hre⟩ := hS.head_elim
             replace hS := St.flat_head (hre _ hl)
             clear hre hl
             simp only [List.cons_append, List.nil_append] at hS
             try dsimp only at *))

set_option hygiene false in
macro "c_exit" post:term : tactic =>
  `(tactic| (try dsimp [paramSlotsC, removeAt] at *;
             try simp only [sepList, emp] at *;
             exact body_exit hk hS $post))

/-! ## Minimal deterministic SafeN stepper -/

open Lean Elab Tactic in
set_option hygiene false in
/-- One step of the SafeN executor. Rich memory operations and calls intentionally remain
explicit obligations; projects can add scoped extension rules beside this module. -/
elab "c_logic_step" : tactic => do
  let alternatives : Array (Array Syntax) := #[
    #[← `(tactic| apply SafeN.branch_int),
      ← `(tactic| all_goals (intro hc; first | exact absurd hc (by decide) | skip))],
    #[← `(tactic| apply SafeN.loop_cond_int),
      ← `(tactic| all_goals (intro hc; first | exact absurd hc (by decide) | skip))],
    #[← `(tactic| apply SafeN.read_var (hS := hS)), ← `(tactic| c_lookup),
      ← `(tactic| c_nth), ← `(tactic| first | assumption | rfl),
      ← `(tactic| first | assumption | rfl)],
    #[← `(tactic| apply SafeN.assign (hS := hS)), ← `(tactic| c_nth),
      ← `(tactic| first | assumption | rfl), ← `(tactic| first | assumption | rfl),
      ← `(tactic| first | assumption | rfl), ← `(tactic| first | assumption | rfl),
      ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.decl_none (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | rfl), ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.decl_storage (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | (simp only [sizeofTy, sizeofAux, sizeofStructFields, alignofAux]; decide)),
      ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.decl_some (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| rfl), ← `(tactic| intro; rfl), ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.return_void (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | rfl), ← `(tactic| c_pop),
      ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.return_val (hS := hS)), ← `(tactic| rfl),
      ← `(tactic| first | assumption | rfl), ← `(tactic| first | assumption | rfl),
      ← `(tactic| c_pop), ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.fall_off (hS := hS)), ← `(tactic| c_pop),
      ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.block_end (hS := hS)), ← `(tactic| c_pop),
      ← `(tactic| clear hS; intro _ hS)],
    #[← `(tactic| apply SafeN.of_exprPure rfl)],
    #[← `(tactic| apply SafeN.of_det rfl)]]
  for tac in alternatives do
    let saved ← saveState
    try
      for step in tac do
        evalTactic step
        if (← getGoals).isEmpty then return
      return
    catch _ =>
      saved.restore
  throwError "c_logic_step: no SafeN small-step rule applies at the current goal"

macro "c_logic_steps" : tactic => `(tactic| repeat c_logic_step)

macro "c_steps" : tactic => `(tactic| c_logic_steps)

/- `c_step` is already an unscoped tactic for AutoWP's WPTerm language. Scoped aliases
   make the SafeN version available only where explicitly requested. -/
end C99.Logic

namespace SepLogic.Stepper

scoped syntax (priority := 2000) "c_step" : tactic
scoped macro_rules
  | `(tactic| c_step) => `(tactic| c_logic_step)

end SepLogic.Stepper
