import Zlib.Proof.DeflateStoredTailT

/-!
# `deflate_stored` C1 slide, first part: `block_start -= w_size; strstart -= w_size;`
(`Zlib.Proof.DeflateStoredTailU`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_memMut_widen {m m' : Mem} {b : BlockId} {lo hi lo' hi' : Nat} (h : MemMutRange m m' b lo hi)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : MemMutRange m m' b lo' hi' := by
  refine ⟨h.1, h.2.1, fun blk hb => ?_⟩
  obtain ⟨blk', hb', hmeta, hbytes⟩ := h.2.2 blk hb
  exact ⟨blk', hb', hmeta, fun i hi => hbytes i (by omega)⟩

theorem ds_bs_sub_side (bs : Int) (w : BitVec IntKind.u32.bits) (h0 : 0 ≤ bs) (h1 : bs < 2 ^ 62) :
    (vcIntBinOp .sub .i64 (BitVec.ofInt IntKind.i64.bits bs) .u32 w).1 := by
  show IntKind.i64.signed = true → IntKind.i64.inRange
    (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bs))) -
      valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .u32 w))) = true
  intro _
  have hl : w.toNat < 4294967296 := w.isLt
  have e63 : (2 : Int) ^ (IntKind.i64.bits - 1) = 2 ^ 63 := rfl
  have e1 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bs) = bs :=
    BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)
  have e2 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum .u32 w)) = (w.toNat : Int) := by
    show (BitVec.ofInt IntKind.i64.bits (w.toNat : Int)).toInt = _
    exact BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)
  rw [e1, e1, e2]
  simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq]
  show -(2 ^ 63 : Int) ≤ _ ∧ _ ≤ (2 ^ 63 : Int) - 1
  omega

theorem ds_bs_sub_val (bs : Int) (w : BitVec IntKind.u32.bits) (h0 : 0 ≤ bs) (h1 : bs < 2 ^ 62) :
    (BitVec.ofInt IntKind.i64.bits (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits
      (valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bs)) -
        BitVec.ofInt IntKind.i64.bits (valIntNum .u32 w)))).toInt = bs - w.toNat := by
  have hl : w.toNat < 4294967296 := w.isLt
  have e63 : (2 : Int) ^ (IntKind.i64.bits - 1) = 2 ^ 63 := rfl
  have e1 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bs) = bs :=
    BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)
  have e2 : valIntNum .u32 w = (w.toNat : Int) := rfl
  have e4 : (BitVec.ofInt IntKind.i64.bits (w.toNat : Int)).toInt = (w.toNat : Int) :=
    BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)
  rw [e2, e1]
  have e3 : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits bs - BitVec.ofInt IntKind.i64.bits (w.toNat : Int)) =
      bs - w.toNat := by
    show (BitVec.ofInt IntKind.i64.bits bs - BitVec.ofInt IntKind.i64.bits (w.toNat : Int)).toInt = _
    rw [BitVec.toInt_sub, BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega), e4,
      ← BitVec.toInt_ofInt, BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)]
  rw [e3]
  exact BitVec.toInt_ofInt_eq_self (by decide) (by rw [e63]; omega) (by rw [e63]; omega)

theorem ds_u32_subcast2 (x y : BitVec IntKind.u32.bits) (h : y.toNat ≤ x.toNat) :
    (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 x) -
      BitVec.ofInt IntKind.u32.bits (valIntNum .u32 y)))).toNat = x.toNat - y.toNat := by
  rw [ds_u32_cast_toNat, ds_u32_cast_id, ds_u32_cast_id]
  exact ds_toNat_sub x y h

end Zlib.Proof
