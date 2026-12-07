/-!
# Pure Mathematical Model for `DemoCli` (`DemoCli.Math`)

Pillar 4 (Stage 2): 100% pure mathematics.
Enforced by `check-arch`: this module MUST NOT import `Core`, `Semantics`, `Logic`, or `Spec`.
-/

namespace DemoCli.Math

/-- Pure exit-code validity predicate (zero C semantics dependency). -/
def validExitCode (rc : Int) : Prop := 0 ≤ rc ∧ rc ≤ 255

theorem zero_valid : validExitCode 0 := by
  exact ⟨by decide, by decide⟩

end DemoCli.Math
