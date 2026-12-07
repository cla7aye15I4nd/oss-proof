import Logic.Interface.WPRules

/-!
# Two-Stage Refinement Interface (`Logic.Interface.Refine`)

Pillar 4: Decouples language-level safety/refinement (`Proof/`) from pure functional
mathematical models and invariants (`Math/`).
- `Math/` NEVER imports `Core/`, `Semantics/`, or `Logic/`.
- `Proof/` proves that C code refines a pure `ModelStep` via `Logic.Interface`.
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
    (M : PureModel S I O) (rep : S → IProp L.Heap)
    (prog : Program) (fn : SymRef) (retTy : CTy) (body : Stmt) : Prop where
  refines :
    ∀ s inp env,
      M.inv s →
      IProp.entails
        (rep s)
        (L.wp prog fn retTy body (fun _ => rep (M.step s inp).2) (fun _ => rep (M.step s inp).2) env)

end Logic.Interface
