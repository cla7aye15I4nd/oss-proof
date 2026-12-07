import Logic.Soundness
import Curl.Proof

/-!
# Final Soundness Assembly for `Curl` (`Curl.FinalTheorem`)

Plugs concrete `Logic.Soundness.c99Logic` into `Curl.Proof` via `adequacy`.
Status: Profile 0 skeleton (0 TUs registered yet; populated in Phase 3–4).
-/

namespace Curl.Final

open Semantics Spec Logic.Soundness

theorem safety (pol : SemPolicy) (ext : ExtHandler) :
    ContractSafety Curl.Code.tus pol ext :=
  adequacy Curl.Code.tus pol ext
    (Curl.Proof.curl_all_contracts_abstract (c99Logic pol ext))

end Curl.Final
