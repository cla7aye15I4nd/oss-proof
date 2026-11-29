import Zlib.Proof.DeflateStoredTailV

/-!
# `deflate_stored` C1 fill: the state after the fill body (`Zlib.Proof.DeflateStoredTailX`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_inv_ins {tags : TypeEnv} {gEnv : Env} {m : Mem} {sp : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m sp dw) :
    ∃ ins ss, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧ ins ≤ ss := by
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, ssS, _, _, _, _, _, _, _, insV, _, _, _, _, _, _, _, q5,
    _, _, _, _, _, _, _, rins, _, _, c1, _⟩
  exact ⟨insV, ssS, rins, q5, c1⟩

/-- Normal form of the `high_water` update. -/
theorem ds_hwstep_norm {tags : TypeEnv} {stBid : BlockId} {m mF : Mem} {hw ss : Nat}
    (hhw : readNatField? tags m (.ptr stBid 0) "internal_state" "high_water" = some hw)
    (hss : readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hstep : DsHwStep tags stBid m mF) :
    MemMutRange m mF stBid 5952 5960 ∧
    readNatField? tags mF (.ptr stBid 0) "internal_state" "high_water" = some (max hw ss) ∧
    ∀ fld, fld ≠ "high_water" → readField? tags mF (.ptr stBid 0) "internal_state" fld =
      readField? tags m (.ptr stBid 0) "internal_state" fld := by
  obtain ⟨hw', ss', e1, e2, hcase⟩ := hstep
  have ehw : hw' = hw := Option.some.inj (e1.symm.trans hhw)
  have ess : ss' = ss := Option.some.inj (e2.symm.trans hss)
  subst hw' ss'
  rcases hcase with ⟨hle, rfl⟩ | ⟨hlt, hmut, hnew, hrest⟩
  · exact ⟨MemMutRange.refl _ _ _ _, by rw [Nat.max_eq_left hle]; exact hhw, fun _ _ => rfl⟩
  · exact ⟨hmut, by rw [Nat.max_eq_right (Nat.le_of_lt hlt)]; exact hnew, hrest⟩

end Zlib.Proof
