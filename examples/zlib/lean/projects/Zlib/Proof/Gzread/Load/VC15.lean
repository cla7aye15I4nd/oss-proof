import Zlib.Proof.Gzread.Load.VC14

/-! # `gz_load` error block (`Zlib.Proof.GzreadLoadVC15`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The raw `*have != 0` value produced by the VC. -/
abbrev gzNeZeroVal (a : BitVec 32) : BitVec 32 :=
  if Sem.cmpOrd .ne ((BitVec.ofInt 32 (a.toNat : Int)).toNat : Int)
      ((BitVec.ofInt 32 (BitVec.ofInt 32 (0 : Int) : BitVec 32).toInt).toNat : Int) then 1 else 0

theorem gzNeZeroVal_ne {a : BitVec 32} (ha : a.toNat ≠ 0) : gzNeZeroVal a ≠ 0 := by
  have e1 : (BitVec.ofInt 32 (a.toNat : Int)).toNat = a.toNat := by simp
  have e0 : (BitVec.ofInt 32 (BitVec.ofInt 32 (0 : Int) : BitVec 32).toInt).toNat = 0 := by decide
  unfold gzNeZeroVal; rw [e1, e0]; simp [Sem.cmpOrd, ha]

theorem gzNeZeroVal_eq {a : BitVec 32} (ha : a.toNat = 0) : gzNeZeroVal a = 0 := by
  have e1 : (BitVec.ofInt 32 (a.toNat : Int)).toNat = a.toNat := by simp
  have e0 : (BitVec.ofInt 32 (BitVec.ofInt 32 (0 : Int) : BitVec 32).toInt).toNat = 0 := by decide
  unfold gzNeZeroVal; rw [e1, e0]; simp [Sem.cmpOrd, ha]

theorem vcBinary_u32_ne_zero_gr {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec 32}
    {K : Val → CTy → Prop}
    (hk : K (.int .i32 (gzNeZeroVal a)) (.int .i32)) :
    vcBinary cfg tags m .ne (.int .u32 a) (.int .u32) (.int .i32 (BitVec.ofInt 32 0)) (.int .i32) K := by
  have hua : IntKind.u32.usualArith IntKind.i32 = .u32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, hk⟩

end Zlib.Proof
