import Brotli.Safety

namespace Brotli.Proof
open Brotli.Context Brotli.Spec

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem values_range :
    contextTU_vals__kBrotliContextLookupTable.toList.all (fun x => decide (0 ≤ x ∧ x < 64)) = true := by
  rfl

theorem contextLookup : Goal.contextLookup := by
  let values := contextTU_vals__kBrotliContextLookupTable
  have size : values.size = 2048 := rfl
  refine ⟨values, rfl, size, ?_⟩
  intro mode previous second
  have entry (i : Nat) (h : i < 2048) :
      ∃ a : Nat, values[i]? = some (a : Int) ∧ a < 64 := by
    have hi : i < values.size := by rw [size]; exact h
    have member : values[i] ∈ values.toList := Array.getElem_mem_toList hi
    have bound := of_decide_eq_true (List.all_eq_true.mp values_range values[i] member)
    refine ⟨values[i].toNat, ?_, by omega⟩
    rw [Array.getElem?_eq_getElem hi, Int.toNat_of_nonneg bound.1]
  obtain ⟨a, ha, ba⟩ := entry (mode.val * 512 + previous.val) (by omega)
  obtain ⟨b, hb, bb⟩ := entry (mode.val * 512 + 256 + second.val) (by omega)
  exact ⟨a, b, ha, hb, Nat.or_lt_two_pow (n := 6) ba bb⟩

end Brotli.Proof
