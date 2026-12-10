import Iris

/-!
# Notation priority for Iris next to the old logic (`Logic.Notation`)

`Logic.Interface.SepAlg` declares global notations `∗`, `-∗`, `⌜ ⌝`, `⊢` for the first-order logic
that the Iris layer replaces. While both layers exist, a module that sees both would find every
Iris term ambiguous, and the `iprop(…)` macros do not look through the resulting choice nodes.
The higher-priority copies of the four Iris notations below win that ambiguity. This file goes
away together with `Logic/Interface`.
-/

namespace Iris.BI
open Lean

/-- `⌜φ⌝` at high priority: the Iris embedding of a pure proposition. -/
syntax (name := pureHi) (priority := high) "⌜" term "⌝" : term
/-- `P ∗ Q` at high priority: Iris separating conjunction. -/
syntax:35 (name := sepHi) (priority := high) term:36 " ∗ " term:35 : term
/-- `P -∗ Q` at high priority: Iris magic wand. -/
syntax:25 (name := wandHi) (priority := high) term:26 " -∗ " term:25 : term

macro_rules
  | `(iprop(⌜$φ⌝)) => ``(BIBase.pure $φ)
  | `(iprop($P ∗ $Q)) => ``(BIBase.sep iprop($P) iprop($Q))
  | `(iprop($P -∗ $Q)) => ``(BIBase.wand iprop($P) iprop($Q))

/-- `P ⊢ Q` at high priority: Iris entailment. -/
macro:25 (priority := high) P:term:29 " ⊢ " Q:term:25 : term =>
  ``(BIBase.Entails (PROP := bi%) iprop($P) iprop($Q))

end Iris.BI
