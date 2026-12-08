import Logic.Soundness
import DemoCli.Proof

/-!
# Final Soundness Assembly for `DemoCli` (`DemoCli.FinalTheorem`)

Tiny (~15 LOC) assembly plugging concrete `Logic.Soundness.c99Logic` into the
abstract barrier proof and lifting via `adequacy` to `Spec.ContractSafety`.
-/

namespace DemoCli.Final

open Semantics Spec Logic.Soundness

theorem safety (pol : SemPolicy) (ext : ExtHandler) :
    ContractSafety DemoCli.Code.tus DemoCli.Code.contracts pol ext :=
  adequacy DemoCli.Code.tus DemoCli.Code.contracts pol ext
    (DemoCli.Proof.demo_all_contracts_abstract (c99Logic pol ext))

end DemoCli.Final
