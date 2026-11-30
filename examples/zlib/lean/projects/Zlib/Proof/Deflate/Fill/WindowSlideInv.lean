import Zlib.Proof.Deflate.Fill.WindowSlideWin

/-!
# `fill_window`: `DeflateWindowInv'` after the window slide (`Zlib.Proof.DeflateFillWindowSlideInv`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem fw_slide_arith_strict {hv ins s w : Nat} (h : hv = 0 ∨ hv + ins < s) (hws : w ≤ s) :
    (if w ≤ hv then hv - w else 0) = 0 ∨ (if w ≤ hv then hv - w else 0) + min ins (s - w) < s - w := by
  split <;> omega

theorem fwSl_lt {w : Nat} {v : BitVec 16} (h : v.toNat < 2 * w) (hw : 0 < w) : (fwSl w v).toNat < w := by
  rw [fwSl_toNat]; split <;> omega

theorem fw_slidOnce_after {tags : TypeEnv} {m m' : Mem} {hb pb : BlockId} {hsize w s' ins' : Nat}
    (hw : 0 < w)
    (hhd : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧ hv.toNat < 2 * w)
    (hH : ∀ i < hsize, ∀ v : BitVec 16,
      Sem.readVal tags m hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 v) →
      Sem.readVal tags m' hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 (fwSl w v))) :
    SlidOnceValid tags m' hb pb hsize w s' ins' := by
  have hlt : ∀ i < hsize, ∀ v : BitVec 16,
      Sem.readVal tags m' hb (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 v) → v.toNat < w := by
    intro i hi v hv
    obtain ⟨v0, hr0, hl0⟩ := hhd i hi
    rw [hH i hi v0 hr0] at hv
    have e : fwSl w v0 = v := by injection hv with e1; injection e1
    rw [← e]; exact fwSl_lt hl0 hw
  refine ⟨fun i hi => ?_, fun p hr => ?_⟩
  · obtain ⟨v0, hr0, hl0⟩ := hhd i hi
    exact ⟨fwSl w v0, hH i hi v0 hr0, Or.inl (Nat.le_of_lt (fwSl_lt hl0 hw))⟩
  · exfalso
    induction hr with
    | head hi h1 _ _ hrd => exact absurd (hlt _ hi _ hrd) (by omega)
    | step _ _ _ _ _ ih => exact ih

theorem fw_bs_slide {bks : Int} {w : Nat} (h1 : -(2 ^ 62 : Int) ≤ bks) (h2 : bks < 2 ^ 62) (hw : w ≤ 32768) :
    (BitVec.ofInt 64 bks - BitVec.ofInt 64 (w : Int)).toInt = bks - w := by
  have e1 : bks.bmod (2 ^ 64) = bks := Int.bmod_eq_of_le (by omega) (by omega)
  have e2 : (w : Int).bmod (2 ^ 64) = w := Int.bmod_eq_of_le (by omega) (by omega)
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, e1, e2]
  exact Int.bmod_eq_of_le (by omega) (by omega)

end Zlib.Proof
