import C99.Spec

/-!
# Slot Invariant for `suffix_merge_duplicates`

The C loop compacts `v->entry` in place. Slots before `v->cur` are live entries, slots
at or after the cursor are still pending entries, and the interval between the retained
prefix and cursor can contain pointers that the loop has already freed. This module records
that invariant and proves the two cursor transitions used by the source loop.
-/

namespace Libpsl.Proof.Loader

open C99 Machine

/-- The live prefix and unprocessed suffix of the vector at one merge-loop iteration. -/
structure MergeSlots (kept pending : List BlockId) (it : Nat) (slots : Nat → Option Val) : Prop where
  separated : kept.length ≤ it
  keptSlot : ∀ i (hi : i < kept.length), slots i = some (.ptr kept[i] 0)
  pendingSlot : ∀ j (hj : j < pending.length), slots (it + j) = some (.ptr pending[j] 0)

/-- A comparator-equal entry is released, so the cursor advances while the live prefix stays put. -/
theorem MergeSlots.discard {kept tail : List BlockId} {b : BlockId} {it slots}
    (h : MergeSlots kept (b :: tail) it slots) : MergeSlots kept tail (it + 1) slots := by
  refine ⟨by have := h.separated; omega, h.keptSlot, ?_⟩
  intro j hj
  rw [show it + 1 + j = it + (j + 1) by omega]
  exact h.pendingSlot (j + 1) (by simpa using hj)

/-- A nonduplicate entry is retained at the end of the live prefix. -/
theorem MergeSlots.keep {kept tail : List BlockId} {b : BlockId} {it slots}
    (h : MergeSlots kept (b :: tail) it slots) :
    MergeSlots (kept ++ [b]) tail (it + 1)
      (fun i => if i = kept.length then some (.ptr b 0) else slots i) := by
  refine ⟨by simpa using h.separated, ?_, ?_⟩
  · intro i hi
    by_cases old : i < kept.length
    · have ne : i ≠ kept.length := by omega
      simp only [ne, ↓reduceIte]
      rw [List.getElem_append_left old]
      exact h.keptSlot i old
    · have atEnd : i = kept.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      subst i
      simp
  · intro j hj
    have ne : kept.length ≠ it + 1 + j := by
      have := h.separated
      omega
    have ne' : it + 1 + j ≠ kept.length := Ne.symm ne
    simp only [ne', ↓reduceIte]
    rw [show it + 1 + j = it + (j + 1) by omega]
    exact h.pendingSlot (j + 1) (by simpa using hj)

end Libpsl.Proof.Loader
