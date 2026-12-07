import Logic.Interface
import Curl.Code
import Curl.Math

/-!
# Opaque-Barrier Proofs for `Curl` (`Curl.Proof`)

Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.
-/

namespace Curl.Proof

open Core Logic.Interface Curl.Code

theorem curl_all_contracts_abstract (L : CProgramLogic) :
    AllContractsHold L tus := by
  intro c hc
  simp [tus] at hc

end Curl.Proof
