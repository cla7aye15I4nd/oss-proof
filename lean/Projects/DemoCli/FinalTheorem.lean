import Logic.Soundness
import DemoCli.Proof

/-!
# Final Soundness Assembly for `DemoCli` (`DemoCli.FinalTheorem`)

Tiny (~15 LOC) assembly plugging concrete `Logic.Soundness.c99Logic` into the
abstract barrier proof and lifting via `adequacy` to `Spec.ContractSafety`.
-/

namespace DemoCli.Final

open Semantics Spec Logic.Soundness

theorem safety (ext : ExtFn) :
    ContractSafety DemoCli.Code.tus DemoCli.Code.contracts ext :=
  adequacy DemoCli.Code.tus DemoCli.Code.contracts ext
    (DemoCli.Proof.demo_all_contracts_abstract (c99Logic (extRel ext)))

end DemoCli.Final
