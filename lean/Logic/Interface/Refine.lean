import Logic.Interface.WPRules

/-!
# Two-Stage Refinement Interface (`Logic.Interface.Refine`)

Pillar 4: Decouples language-level safety/refinement (`Proof/`) from pure functional
mathematical models and invariants (`Math/`).
- `Math/` NEVER imports `Core/`, `Semantics/`, or `Logic/`.
- `Proof/` proves that C code refines a pure `PureModel` via `Logic.Interface`.
-/

namespace Logic.Interface

open Core

/-- Pure mathematical transition system (Stage 2 lives purely in `Math/`). -/
structure PureModel (State Input Output : Type) where
  inv : State → Prop
  step : State → Input → Output × State
  preserves : ∀ s inp, inv s → inv (step s inp).2

/-- Stage-1 refinement certificate connecting a C statement in `L` to a `PureModel`. -/
structure StmtRefines (L : CProgramLogic) {S I O : Type}
    (M : PureModel S I O) (rep : S → Assert L.Heap)
    (prog : Program) (fn : FnDef) (body : Stmt) : Prop where
  refines :
    ∀ s inp env,
      M.inv s →
      IProp.entails
        (rep s env)
        (L.wp prog fn body (rep (M.step s inp).2) (fun _ => fun _ => False) env)

/-- Stage-1 loop refinement: a `while` loop whose body refines `M.step` preserves `M.inv`
for arbitrarily many iterations without touching operational semantics. -/
theorem while_refines (L : CProgramLogic) {S I O : Type}
    (M : PureModel S I O) (rep : S → Assert L.Heap)
    (prog : Program) (fn : FnDef) (cond : Expr) (body : Stmt)
    (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap)
    (hstep : ∀ s env h, M.inv s → rep s env h →
      ∃ v b, PureEval.evalExpr env cond = some v ∧ PureEval.isTruthy v = some b ∧
        (if b then
          ∃ inp : I, L.wp prog fn body (rep (M.step s inp).2) R env h
         else Q env h)) :
    ∀ s env, M.inv s →
      IProp.entails (rep s env) (L.wp prog fn (.whileLoop cond body) Q R env) := by
  intro s0 env0 hs0 h0 hrep0
  let Inv : Assert L.Heap := fun e h => ∃ s, M.inv s ∧ rep s e h
  apply L.wp_while prog fn cond body Inv Q R env0
  · intro env' h ⟨s, hinv, hrep⟩
    obtain ⟨v, b, he, ht, hbr⟩ := hstep s env' h hinv hrep
    refine ⟨v, b, he, ht, ?_⟩
    cases b with
    | false => exact hbr
    | true =>
      obtain ⟨inp, hwp⟩ := hbr
      exact L.wp_conseq prog fn body (rep (M.step s inp).2) Inv R R env'
        (fun e' h' hrep' => ⟨(M.step s inp).2, M.preserves s inp hinv, hrep'⟩)
        (fun _ => IProp.entails_refl _) h hwp
  · exact ⟨s0, hs0, hrep0⟩

end Logic.Interface
