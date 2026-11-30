import Zlib.Proof.Deflate.Fill.WindowNoSlide

/-!
# `fill_window`: the hash chain after `slide_hash` (`Zlib.Proof.DeflateFillWindowSlideChain`)

`slide_hash` maps every `head`/`prev` entry `v` to `v - w_size` (or `0`).  A chain that is valid
for bound `strstart` before the slide is valid for bound `strstart - w_size` afterwards.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- The `slide_hash` map on one 16-bit entry. -/
def fwSl (w : Nat) (v : BitVec 16) : BitVec 16 :=
  if w ≤ v.toNat then BitVec.ofNat 16 (v.toNat - w) else 0#16

theorem fwSl_toNat (w : Nat) (v : BitVec 16) :
    (fwSl w v).toNat = if w ≤ v.toNat then v.toNat - w else 0 := by
  unfold fwSl
  by_cases h : w ≤ v.toNat
  · simp only [h, ↓reduceIte, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.isLt)
  · simp only [h, ↓reduceIte]; rfl

theorem fw_prevReachable_pos {tags : TypeEnv} {m : Mem} {hb pb : BlockId} {hsize w bound p : Nat}
    (h : PrevReachable tags m hb pb hsize w bound p) : 0 < p := by
  cases h with
  | head _ h0 _ _ _ => exact h0
  | step _ h0 _ _ _ => exact h0

theorem fw_prevReachable_slide {tags : TypeEnv} {m m' : Mem} {hb pb : BlockId} {hsize w s : Nat}
    (hv : ValidPrevChain tags m hb pb hsize w s) (hsw : w ≤ s)
    (hhead : ∀ i < hsize, ∀ v : BitVec 16,
      Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 v) →
      Sem.readVal tags m' hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 (fwSl w v)))
    (hprev : ∀ j < w, ∀ v : BitVec 16,
      Sem.readVal tags m pb (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 v) →
      Sem.readVal tags m' pb (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 (fwSl w v)))
    {p : Nat} (hr : PrevReachable tags m' hb pb hsize w (s - w) p) :
    PrevReachable tags m hb pb hsize w s (p + w) := by
  induction hr with
  | @head i hv' hi h0 hle hlt hrd =>
    obtain ⟨v0, hrd0, hle0⟩ := hv.1 i hi
    have e := hhead i hi v0 hrd0
    rw [hrd] at e
    have e' : hv' = fwSl w v0 := by injection e with e1; injection e1
    subst e'
    rw [fwSl_toNat] at h0 hle hlt ⊢
    by_cases hw : w ≤ v0.toNat
    · simp only [hw, ↓reduceIte] at h0 hle hlt ⊢
      have : v0.toNat - w + w = v0.toNat := Nat.sub_add_cancel hw
      rw [this]
      exact .head hi (by omega) hle0 (by omega) hrd0
    · simp only [hw, ↓reduceIte] at h0; exact absurd h0 (Nat.lt_irrefl 0)
  | @step q pv' _ h0 hle hlt hrd ih =>
    have hwpos : 0 < w := by
      rcases Nat.eq_zero_or_pos w with hw0 | hw0
      · subst hw0; rw [Nat.mod_zero] at hrd
        exact absurd h0 (by omega)
      · exact hw0
    obtain ⟨v0, hrd0, hlt0⟩ := hv.2 (q + w) ih
    rw [Nat.add_mod_right] at hrd0
    have e := hprev (q % w) (Nat.mod_lt _ hwpos) v0 hrd0
    rw [hrd] at e
    have e' : pv' = fwSl w v0 := by injection e with e1; injection e1
    subst e'
    rw [fwSl_toNat] at h0 hle hlt ⊢
    by_cases hw : w ≤ v0.toNat
    · simp only [hw, ↓reduceIte] at h0 hle hlt ⊢
      have : v0.toNat - w + w = v0.toNat := Nat.sub_add_cancel hw
      rw [this]
      refine .step ih (by omega) (by omega) (by omega) ?_
      rw [Nat.add_mod_right]; exact hrd0
    · simp only [hw, ↓reduceIte] at h0; exact absurd h0 (Nat.lt_irrefl 0)

theorem fw_validPrevChain_slide {tags : TypeEnv} {m m' : Mem} {hb pb : BlockId} {hsize w s : Nat}
    (hv : ValidPrevChain tags m hb pb hsize w s) (hsw : w ≤ s)
    (hhead : ∀ i < hsize, ∀ v : BitVec 16,
      Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 v) →
      Sem.readVal tags m' hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 (fwSl w v)))
    (hprev : ∀ j < w, ∀ v : BitVec 16,
      Sem.readVal tags m pb (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 v) →
      Sem.readVal tags m' pb (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 (fwSl w v))) :
    ValidPrevChain tags m' hb pb hsize w (s - w) := by
  refine ⟨fun i hi => ?_, fun p hr => ?_⟩
  · obtain ⟨v0, hrd0, hle0⟩ := hv.1 i hi
    refine ⟨fwSl w v0, hhead i hi v0 hrd0, ?_⟩
    rw [fwSl_toNat]; split <;> omega
  · have hp := fw_prevReachable_pos hr
    have hr0 := fw_prevReachable_slide hv hsw hhead hprev hr
    have hwpos : 0 < w := by
      rcases Nat.eq_zero_or_pos w with hw0 | hw0
      · subst hw0
        cases hr with
        | head _ _ hle hlt _ => omega
        | step _ _ hle hlt _ => omega
      · exact hw0
    obtain ⟨v0, hrd0, hlt0⟩ := hv.2 (p + w) hr0
    rw [Nat.add_mod_right] at hrd0
    refine ⟨fwSl w v0, hprev (p % w) (Nat.mod_lt _ hwpos) v0 hrd0, ?_⟩
    rw [fwSl_toNat]; split <;> omega

end Zlib.Proof
