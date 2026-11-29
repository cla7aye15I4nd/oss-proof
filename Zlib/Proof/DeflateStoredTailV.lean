import Zlib.Proof.DeflateStoredTailU
import Zlib.Proof.DeflateStoredInvSs

/-!
# `deflate_stored` tail: the tail state across `read_buf` into the window (`Zlib.Proof.DeflateStoredTailV`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- `ds_foot` when no output was produced (the footprint is the owned blocks). -/
theorem ds_foot_own {tags : TypeEnv} {gEnv : Env} {mE m : Mem} {os : OSState} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {nOE : Val} {aOut aOE : Nat}
    (hc : DsCanon mE m os sb soff (fun b => b ∈ dw.ownedList))
    (hinv : DeflateStateInv tags gEnv m (.ptr sb soff) dw)
    (hsoff : 0 ≤ soff.toInt) (hsbo : sb ∉ dw.ownedList) :
    PreservesOutsideRange mE m sb soff 112 ∧
    FramePreserved mE m (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) ∧
    StackPostPreserved mE m (fun b => b = sb ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) ∧
    NoHeapLeak mE m (fun _ => False) ∧
    ∃ mr mb, LocalEffect mE m os os mr mb (fun _ => False) (fun _ => False) ∧
      (∀ b, (TouchesBlock mr b ∨ mb b) → b = sb ∨ b ∈ dw.ownedList ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) := by
  refine ⟨LocalEffect.to_preservesOutsideRange hc (fun h => hsbo h) id (fun i hi => ?_),
    LocalEffect.to_framePreserved hc (fun b _ hna => ⟨fun ht => hna (Or.inl (fw_touches_single ht)),
      fun hS => hna (Or.inr (Or.inl hS)), id⟩) (fun _ _ _ h => h),
    ⟨hc.1, fun b blk hb hk => ?_⟩, LocalEffect.to_noHeapLeak hc (fun _ h => h), _, _, hc, fun b h => ?_⟩
  · rcases hi with ⟨r, hr, hrb, h1, h2⟩
    simp only [List.mem_singleton] at hr
    subst hr
    simp only at h1 h2
    constructor <;> omega
  · have hnown : b ∉ dw.ownedList := by
      intro hown
      obtain ⟨blk', hb', hk', _⟩ := hinv.owned_heap b hown
      obtain ⟨blk'', hb'', hmeta, _⟩ := hc.2.2.2.1 b blk hb (Or.inr hown) id
      rw [hb'] at hb''; cases hb''
      rw [hmeta.2.2.2.1, hk] at hk'; cases hk'
    refine ⟨fun hnm => ?_, ?_⟩
    · have hbs : b ≠ sb := fun e => hnm (Or.inl e)
      rw [hc.2.2.1 b (by rw [hb]; rfl) (fun ht => hbs (fw_touches_single ht)) hnown id]; exact hb
    · by_cases ht : TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b ∨ b ∈ dw.ownedList
      · obtain ⟨blk', hb', hmeta, _⟩ := hc.2.2.2.1 b blk hb ht id
        exact ⟨blk', hb', hmeta.2.2.2.1.trans hk⟩
      · rw [hc.2.2.1 b (by rw [hb]; rfl) (fun h => ht (Or.inl h)) (fun h => ht (Or.inr h)) id]
        exact ⟨blk, hb, hk⟩
  · rcases h with h | h
    · exact Or.inl (fw_touches_single h)
    · exact Or.inr (Or.inl h)

end Zlib.Proof
