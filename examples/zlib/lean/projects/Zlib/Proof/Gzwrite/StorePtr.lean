import Zlib.Proof.Gzwrite.Vacate.VC2

/-! # `p->fld += n` for a byte-pointer struct field and a nonnegative `int` (`Zlib.Proof.GzwriteStorePtr`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem vcBinary_ptr_add_byte_i32 {tags : TypeEnv} {m : Mem} {b : BlockId} {xOff k : Nat} {n : BitVec 32}
    {blk : Block} {el : CTy} (hn : n.toInt = (k : Int)) (hel : max 1 (sizeofTy tags el) = 1)
    (hb : m.blocks b = some blk) (hle : xOff + k ≤ blk.size) {K : Val → CTy → Prop}
    (hk : K (.ptr b (Int64.ofNat (xOff + k))) (.ptr el)) :
    vcBinary zlibPointerConfig tags m .add (.ptr b (Int64.ofNat xOff)) (.ptr el) (.int .i32 n) (.int .i32) K := by
  change match Option.map (·, CTy.ptr el) (Sem.evalPtrAdd zlibPointerConfig tags m (.ptr b (Int64.ofNat xOff)) el
      (valIntNum .i32 n)) with
    | some (rv, rt) => K rv rt | none => False
  have hv : valIntNum .i32 n = (k : Int) := by simp only [valIntNum, IntKind.signed, ↓reduceIte]; exact hn
  rw [hv]
  unfold Sem.evalPtrAdd
  by_cases hn0 : k = 0
  · subst hn0
    have hz : ((↑(0 : Nat) : Int) == 0 && true) = true := rfl
    simpa only [zlibPointerConfig, hz, ↓reduceIte, Option.map, Nat.add_zero] using hk
  · have hnz : ((↑k : Int) == 0 && true) = false := by simp [beq_false_of_ne (by omega : (↑k : Int) ≠ 0)]
    have hxo : (Int64.ofNat xOff).toInt = (xOff : Int) :=
      int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt (by omega) (block_size_lt_2_63 blk))
    have hsz1 : (max 1 (sizeofTy tags el) : Int) = 1 := by omega
    have hg : (0 ≤ (xOff : Int) + ↑k && (xOff : Int) + ↑k ≤ ↑blk.size) = true := by simp; omega
    have hadd : Int64.ofInt ((xOff : Int) + ↑k) = Int64.ofNat (xOff + k) := by
      have hc : (xOff : Int) + ↑k = ↑(xOff + k) := by omega
      rw [hc]; exact congrArg Int64.ofBitVec (BitVec.ofInt_natCast 64 _)
    simpa only [zlibPointerConfig, hnz, Bool.false_eq_true, ↓reduceIte, hb, hxo, hsz1, Int.mul_one,
      bind, Option.bind, guard, hg, pure, Pure.pure, Option.map, hadd] using hk

end Zlib.Proof
