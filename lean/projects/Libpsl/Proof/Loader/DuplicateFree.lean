import Libpsl.Proof.Loader.Slots
import Libpsl.Proof.External.Contracts
import VCGen.LibcSpecs

/-! The duplicate arm releases the allocation in the current source slot. -/

namespace Libpsl.Proof.Loader

open C99 Machine C99.Spec Libpsl.External

/-- The compacted prefix and pending suffix retain distinct entry allocations after releasing
the head of the pending suffix. This applies at the call to `free`, after merging the flags. -/
theorem MergeCursorState.freeDuplicate {tags : TypeEnv} {m : Mem} {os : OSState}
    {ext : ExtHandler} (hc : CoreLibcContracts ext)
    {h : MergeHeader tags m} {kept tail : List MergeEntry} {r : MergeEntry} {it : Nat}
    (s : MergeCursorState tags m h kept (r :: tail) it)
    (hvec : h.vector ≠ r.object) (hstorage : h.storage ≠ r.object) :
    Libpsl.Contract.vectorSlot? tags m (.ptr h.storage 0) it = some (.ptr r.object 0) ∧
    ¬ext "free" [.ptr r.object 0] m os .ub ∧
    ∃ m', m.free r.object = some m' ∧ ext "free" [.ptr r.object 0] m os (.ok .void m' os) ∧
      (∀ ret after state, ext "free" [.ptr r.object 0] m os (.ok ret after state) →
        ret = .void ∧ after = m' ∧ state = os) ∧
      ∃ h' : MergeHeader tags m', h'.vector = h.vector ∧ h'.storage = h.storage ∧
        h'.capacity = h.capacity ∧ h'.count = h.count ∧ MergeCursorState tags m' h' kept tail (it + 1) := by
  have live := s.pendingLive r (by simp)
  obtain ⟨b, blk, heq, hb, hkind, _, _⟩ := live.1
  cases heq
  have hasFree : (m.free r.object).isSome := by simp [Mem.free, hb, hkind]
  obtain ⟨m', hfree⟩ := Option.isSome_iff_exists.mp hasFree
  have hslot := s.pendingSlot 0 (by simp)
  change Libpsl.Contract.vectorSlot? tags m (.ptr h.storage 0) (it + 0) = some (.ptr r.object 0) at hslot
  refine ⟨hslot, free_noUB hc (.inr ⟨_, m', rfl, hfree⟩),
    m', hfree, (hc.free _ _ _ _).mpr (Libc.ExtOk.free_ok _ _ _ _ hfree), ?_, ?_⟩
  · intro ret after state out
    obtain ⟨rv, hos, release⟩ := VCGen.extOk_free_ptr_inv ((hc.free _ _ _ _).mp out)
    exact ⟨rv, Option.some.inj (release.symm.trans hfree), hos⟩
  have hd := s.distinctLive
  rw [List.map_append, List.map_cons] at hd
  obtain ⟨_, right, disjoint⟩ := List.nodup_append.mp hd
  have deleted : ((kept ++ tail).map MergeEntry.object).Nodup := by
    apply List.Sublist.nodup _ s.distinctLive
    exact List.Sublist.map _ ((List.Sublist.cons r (List.Sublist.refl tail)).append_left kept)
  apply s.discardFreeFrame hfree hvec hstorage _ deleted
  intro e he
  rcases List.mem_append.mp he with hk | ht
  · exact MergeEntry.live_free_preserved (s.keptLive e hk) hfree
      (disjoint e.object (List.mem_map.mpr ⟨e, hk, rfl⟩) r.object (by simp))
  · have hne : e.object ≠ r.object := by
      intro eq
      exact (List.nodup_cons.mp right).1 (List.mem_map.mpr ⟨e, ht, eq⟩)
    exact MergeEntry.live_free_preserved (s.pendingLive e (List.mem_cons_of_mem r ht)) hfree hne

end Libpsl.Proof.Loader
