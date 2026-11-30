import Example.Proof.MaxU
import Example.Proof.Fill

/-!
# Proof of the Example Safety Statement (`Example.Proof`)

`Example.Proof.safety : Example.Spec.Goal.safety`, from one `ContractSafe` theorem per contract.
-/

namespace Example.Proof

open C99 Machine C99.Sem Example.Spec

theorem safety : Example.Spec.Goal.safety := by
  intro globBase staticBase strBase errnoBase prog gEnv m0 os0 h c hc
  have hcs : Example.allContracts = [Example.Bytes.max_u_contract, Example.Bytes.fill_contract] := rfl
  rw [hcs] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact max_u_safe h
  · exact fill_safe h

end Example.Proof
