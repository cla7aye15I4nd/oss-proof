import Zlib.Proof.Gzwrite.Vacate.VC2

/-! # Byte-pointer difference and `long`/`int` comparison VC lemmas (`Zlib.Proof.GzwritePtrArith`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Proof.GzlibCore

theorem vcBinary_ptr_sub_byte {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId} {o1 o2 : Nat}
    {blk : Block} {el1 el2 : CTy} (hel : max 1 (sizeofTy tags el1) = 1) (hb : m.blocks b = some blk)
    (h1 : o1 ≤ blk.size) (h2 : o2 ≤ blk.size) {K : Val → CTy → Prop}
    (hk : K (.int .i64 (BitVec.ofInt 64 ((o1 : Int) - o2))) (.int .i64)) :
    vcBinary cfg tags m .sub (.ptr b (Int64.ofNat o1)) (.ptr el1) (.ptr b (Int64.ofNat o2)) (.ptr el2) K := by
  have hx1 := int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt h1 (block_size_lt_2_63 blk))
  have hx2 := int64_ofNat_toInt_of_lt (Nat.lt_of_le_of_lt h2 (block_size_lt_2_63 blk))
  have hlt := block_size_lt_2_63 blk
  have hel' : (max 1 (sizeofTy tags el1) : Int) = 1 := by omega
  have hbin : Sem.applyBinary cfg tags m .sub (.ptr b (Int64.ofNat o1)) (.ptr el1) (.ptr b (Int64.ofNat o2)) (.ptr el2) =
      some (.int .i64 (BitVec.ofInt 64 ((o1 : Int) - o2)), .int .i64) := by
    unfold Sem.applyBinary
    simp only [CTy.isPtr, CTy.unqual, Bool.true_or, Bool.and_self, ↓reduceIte]
    have hr : IntKind.i64.inRange ((o1 : Int) - o2) = true := by
      simp [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits]; omega
    simp [Sem.evalPtrDiff, hb, hx1, hx2, guard, hel', Sem.ofIntExact, IntKind.signed, hr, h1, h2]
    rfl
  have hne : (BinOp.sub == BinOp.eq || BinOp.sub == BinOp.ne) = false := rfl
  unfold vcBinary
  simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hbin]
  exact hk

theorem vcBinary_i64_gt_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 64} {b : BitVec 32}
    {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .gt a.toInt b.toInt = true then (1 : BitVec IntKind.i32.bits) else 0)) (.int .i32)) :
    vcBinary cfg tags m .gt (.int .i64 a) (.int .i64) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.i64.usualArith IntKind.i32 = .i64 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte]
  have e1 : (BitVec.ofInt 64 a.toInt).toInt = a.toInt := congrArg BitVec.toInt (BitVec.ofInt_toInt (x := a))
  have e2 : (BitVec.ofInt 64 b.toInt).toInt = b.toInt := by
    rw [BitVec.toInt_ofInt]
    have := b.toInt_le; have := b.le_toInt
    exact Int.bmod_eq_of_le (by simp at *; omega) (by simp at *; omega)
  refine ⟨trivial, ?_⟩
  erw [e1, e2]; exact hk

end Zlib.Proof
