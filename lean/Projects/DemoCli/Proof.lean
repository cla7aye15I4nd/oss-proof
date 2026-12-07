import Logic.Interface
import DemoCli.Code
import DemoCli.Math

/-!
# Opaque-Barrier Proof for `DemoCli` (`DemoCli.Proof`)

Pillar 1 & 3: Proved strictly against the abstract `L : CProgramLogic` using the
pure-math reflective `VCGen`. NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace DemoCli.Proof

open Core Logic.Interface Logic.Interface.VCGen DemoCli.Code

theorem demo_all_contracts_abstract (L : CProgramLogic) :
    AllContractsHold L tus := by
  intro c hc
  simp only [tus, demoTU, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_singleton] at hc
  subst hc
  apply L.contract_of_wp_trivial_post _ mainFn mainContract
  · rfl
  · rfl
  · rfl
  · rfl
  · -- Discharge strictly via pure-math proof-producing VCGen!
    apply genPureVCs_sound L _ mainFn.sym mainFn.retTy mainFn.body [IntKind.i32.inRange 0 = true]
    · rfl
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      decide

end DemoCli.Proof
