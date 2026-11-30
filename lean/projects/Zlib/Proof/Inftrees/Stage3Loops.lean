import Zlib.Proof.Inftrees.Stage2

/-!
# `inflate_table` Stage 3 Helpers, Post-Loop-7 Epilogue, & Loops 8–9 (`Zlib.Proof.InftreesStage3Loops`)
-/

namespace Zlib.Proof.InftreesStage3

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inftrees Zlib.Proof.Math.Inftrees

/-! ## Section 2 — Stage 3 C99 Arithmetic, Pointer, and VCGen Helpers -/

section Stage3Helpers

theorem val_u8_ofNat_eq (n : Nat) :
    Val.int .u8 (BitVec.ofNat 8 n) = Val.int .u8 (BitVec.ofNat IntKind.u8.bits n) := rfl

theorem val_u16_ofNat_eq (n : Nat) :
    Val.int .u16 (BitVec.ofNat 16 n) = Val.int .u16 (BitVec.ofNat IntKind.u16.bits n) := rfl

theorem val_u32_ofNat_eq (n : Nat) :
    Val.int .u32 (BitVec.ofNat 32 n) = Val.int .u32 (BitVec.ofNat IntKind.u32.bits n) := rfl

theorem val_i32_ofInt_eq (z : Int) :
    Val.int .i32 (BitVec.ofInt 32 z) = Val.int .i32 (BitVec.ofInt IntKind.i32.bits z) := rfl

theorem val_u32_ofInt_eq (z : Int) :
    Val.int .u32 (BitVec.ofInt 32 z) = Val.int .u32 (BitVec.ofInt IntKind.u32.bits z) := rfl

theorem val_u32_ne_undef (v : BitVec 32) : Val.int .u32 v ≠ Val.undef := fun h => by cases h

theorem valScalarTyped_int_eq (k : IntKind) (bv : BitVec k.bits) :
    ValScalarTyped (.int k) (.int k bv) = True := by
  simp [ValScalarTyped, CTy.unqual]

theorem valScalarTyped_ptr_eq (ty : CTy) (b : BlockId) (o : Int64) :
    ValScalarTyped (.ptr ty) (.ptr b o) = True := by
  simp [ValScalarTyped, CTy.unqual]

theorem valScalarTyped_null_eq (ty : CTy) :
    ValScalarTyped (.ptr ty) .null = True := by
  simp [ValScalarTyped, CTy.unqual]

theorem valScalarTyped_u8_eq (bv : BitVec IntKind.u8.bits) :
    ValScalarTyped (.int .u8) (.int .u8 bv) = True := eq_true ⟨bv, rfl⟩

theorem valScalarTyped_u16_eq (bv : BitVec IntKind.u16.bits) :
    ValScalarTyped (.int .u16) (.int .u16 bv) = True := eq_true ⟨bv, rfl⟩

theorem valScalarTyped_u32_eq (bv : BitVec IntKind.u32.bits) :
    ValScalarTyped (.int .u32) (.int .u32 bv) = True := eq_true ⟨bv, rfl⟩

theorem bv32_ite_decide_ne_zero (P : Prop) [Decidable P] :
    ((if decide P = true then (1 : BitVec IntKind.i32.bits) else 0) ≠ 0) ↔ P := by
  by_cases h : P <;> simp [h, IntKind.bits]

theorem bv32_ite_decide_eq_zero (P : Prop) [Decidable P] :
    ((if decide P = true then (1 : BitVec IntKind.i32.bits) else 0) = 0) ↔ ¬ P := by
  by_cases h : P <;> simp [h, IntKind.bits]

theorem vcExprR_incDec_paren_mk {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {mv mh}
    {op : IncDecOp} {e : CExpr} {K} :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh
        (.incDec op (.paren e)) K =
      vcExprL prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } mv mh (.paren e)
        fun blk off lty s1 mv1 mh1 => vcIncDecPlaceFinish prog cfg op s1 mv1 mh1 blk off lty K := by
  conv => lhs; unfold vcExprR

theorem vcPureCast_u8_of_u32 {n : Nat} (hn : n < 2 ^ 8) :
    vcPureCast? (.int .u8) (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) =
      some (.int .u8 (BitVec.ofNat IntKind.u8.bits n)) := by
  unfold vcPureCast? valIntNum
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]
  rfl

theorem vcPureCast_u8_of_u16_bv (bv : BitVec IntKind.u16.bits) :
    vcPureCast? (.int .u8) (.int .u16 bv) =
      some (.int .u8 (BitVec.ofNat IntKind.u8.bits bv.toNat)) := by
  unfold vcPureCast? valIntNum Sem.ofIntCast
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits]
  rfl

theorem vcPureCast_u8_of_u8 (bv : BitVec IntKind.u8.bits) :
    vcPureCast? (.int .u8) (.int .u8 bv) = some (.int .u8 bv) := by
  unfold vcPureCast? valIntNum Sem.ofIntCast
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits]
  congr 2; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  exact Nat.mod_eq_of_lt (BitVec.isLt bv)

theorem vcPureCast_u16_of_i64 {n : Nat} (hn : n < 2 ^ 16) :
    vcPureCast? (.int .u16) (.int .i64 (BitVec.ofInt IntKind.i64.bits (n : Int))) =
      some (.int .u16 (BitVec.ofNat IntKind.u16.bits n)) := by
  unfold vcPureCast? valIntNum
  have hbmod : (n : Int).bmod (2 ^ 64) = (n : Int) := Int.bmod_eq_of_le (by omega) (by omega)
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits, BitVec.toInt_ofInt, hbmod]
  rfl

theorem vcPureCast_u32_of_u16 {n : Nat} (hn : n < 2 ^ 16) :
    vcPureCast? (.int .u32) (.int .u16 (BitVec.ofNat IntKind.u16.bits n)) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) := by
  unfold vcPureCast? valIntNum
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rfl

theorem vcBinary_u32_sub_u32 {cfg tags m} {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 32)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) (.int .u32)
      (.int .u32 (BitVec.ofNat IntKind.u32.bits b)) (.int .u32) K ↔
    K (.int .u32 (BitVec.ofNat IntKind.u32.bits (a - b))) (.int .u32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  have hsub : BitVec.ofInt 32 (a : Int) - BitVec.ofInt 32 (b : Int) = BitVec.ofNat 32 (a - b) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have ham : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
    have hbm : ((b : Int) % ((2 ^ 32 : Nat) : Int)).toNat = b := by omega
    rw [ham, hbm]; omega
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    false_implies, true_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)]
  change K (.int .u32 (BitVec.ofInt 32 (a : Int) - BitVec.ofInt 32 (b : Int))) (.int .u32) ↔
    K (.int .u32 (BitVec.ofNat 32 (a - b))) (.int .u32)
  rw [hsub]

theorem vcBinary_u32_add_u32 {cfg tags m} {a b : Nat} (hab : a + b < 2 ^ 32)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) (.int .u32)
      (.int .u32 (BitVec.ofNat IntKind.u32.bits b)) (.int .u32) K ↔
    K (.int .u32 (BitVec.ofNat IntKind.u32.bits (a + b))) (.int .u32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  have hadd : BitVec.ofInt 32 (a : Int) + BitVec.ofInt 32 (b : Int) = BitVec.ofNat 32 (a + b) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have ham : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
    have hbm : ((b : Int) % ((2 ^ 32 : Nat) : Int)).toNat = b := by omega
    rw [ham, hbm]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    false_implies, true_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)]
  change K (.int .u32 (BitVec.ofInt 32 (a : Int) + BitVec.ofInt 32 (b : Int))) (.int .u32) ↔
    K (.int .u32 (BitVec.ofNat 32 (a + b))) (.int .u32)
  rw [hadd]

theorem vcBinary_u32_shr_u32 {cfg tags m} {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 32)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .shr (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) (.int .u32)
      (.int .u32 (BitVec.ofNat IntKind.u32.bits b)) (.int .u32) K ↔
    K (.int .u32 (BitVec.ofNat IntKind.u32.bits (a >>> b))) (.int .u32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
  rw [show IntKind.u32.promote = .u32 from rfl]
  have hb_lt : b < 2 ^ 32 := Nat.lt_trans hb (by decide)
  have hlt32 : (b : Int) < ((32 : Nat) : Int) := by omega
  have hge0 : (0 : Int) ≤ (b : Int) := by omega
  have hshr : BitVec.ofInt 32 (a : Int) >>> b = BitVec.ofNat 32 (a >>> b) := by
    apply BitVec.eq_of_toNat_eq
    have ham : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
    have hlt : a >>> b < 2 ^ 32 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self a _) ha
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, BitVec.toNat_ofNat, ham, Nat.mod_eq_of_lt hlt]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb_lt, Int.toNat_natCast, hge0, hlt32, true_and]
  change K (.int .u32 (BitVec.ofInt 32 (a : Int) >>> b)) (.int .u32) ↔
    K (.int .u32 (BitVec.ofNat 32 (a >>> b))) (.int .u32)
  rw [hshr]

theorem vcBinary_u32_shr_i32_one {cfg tags m} {a : Nat} (ha : a < 2 ^ 32)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .shr (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) (.int .u32)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) K ↔
    K (.int .u32 (BitVec.ofNat IntKind.u32.bits (a / 2))) (.int .u32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
  rw [show IntKind.u32.promote = .u32 from rfl]
  have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
  have hlt32 : (1 : Int) < ((32 : Nat) : Int) := by omega
  have hge0 : (0 : Int) ≤ (1 : Int) := by omega
  have hshr : BitVec.ofInt 32 (a : Int) >>> (1 : Int).toNat = BitVec.ofNat 32 (a / 2) := by
    apply BitVec.eq_of_toNat_eq
    have ham : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, BitVec.toNat_ofNat, ham, Int.toNat_one,
      Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.mod_eq_of_lt (show a / 2 < 2 ^ 32 by omega)]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, h1, hge0, hlt32, true_and]
  change K (.int .u32 (BitVec.ofInt 32 (a : Int) >>> (1 : Int).toNat)) (.int .u32) ↔
    K (.int .u32 (BitVec.ofNat 32 (a / 2))) (.int .u32)
  rw [hshr]

theorem vcBinary_u32_bitAnd_u32 {cfg tags m} {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .bitAnd (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) (.int .u32)
      (.int .u32 (BitVec.ofNat IntKind.u32.bits b)) (.int .u32) K ↔
    K (.int .u32 (BitVec.ofNat IntKind.u32.bits (a &&& b))) (.int .u32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  have hand : BitVec.ofInt 32 (a : Int) &&& BitVec.ofInt 32 (b : Int) = BitVec.ofNat 32 (a &&& b) := by
    apply BitVec.eq_of_toNat_eq
    have ham : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
    have hbm : ((b : Int) % ((2 ^ 32 : Nat) : Int)).toNat = b := by omega
    have hlt : a &&& b < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left ha
    simp only [BitVec.toNat_and, BitVec.toNat_ofInt, BitVec.toNat_ofNat, ham, hbm, Nat.mod_eq_of_lt hlt]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    true_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  change K (.int .u32 (BitVec.ofInt 32 (a : Int) &&& BitVec.ofInt 32 (b : Int))) (.int .u32) ↔
    K (.int .u32 (BitVec.ofNat 32 (a &&& b))) (.int .u32)
  rw [hand]

theorem vcBinary_u32_lt_u32 {cfg tags m} {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .lt (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) (.int .u32)
      (.int .u32 (BitVec.ofNat IntKind.u32.bits b)) (.int .u32) K ↔
    K (.int .i32 (if decide (a < b) then 1 else 0)) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.cmpOrd]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  have ham : ((a : Int) % (4294967296 : Int)).toNat = a := by omega
  have hbm : ((b : Int) % (4294967296 : Int)).toNat = b := by omega
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    true_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, BitVec.toNat_ofInt]
  change K (.int .i32 (if decide ((((a : Int) % (4294967296 : Int)).toNat : Int) <
        ((b : Int) % (4294967296 : Int)).toNat) then 1 else 0)) (.int .i32) ↔ _
  rw [ham, hbm]; by_cases h : a < b <;> simp [h]

theorem vcBinary_u32_gt_u32 {cfg tags m} {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .gt (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) (.int .u32)
      (.int .u32 (BitVec.ofNat IntKind.u32.bits b)) (.int .u32) K ↔
    K (.int .i32 (if decide (a > b) then 1 else 0)) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.cmpOrd]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  have ham : ((a : Int) % (4294967296 : Int)).toNat = a := by omega
  have hbm : ((b : Int) % (4294967296 : Int)).toNat = b := by omega
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    true_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, BitVec.toNat_ofInt]
  change K (.int .i32 (if decide ((((a : Int) % (4294967296 : Int)).toNat : Int) >
        ((b : Int) % (4294967296 : Int)).toNat) then 1 else 0)) (.int .i32) ↔ _
  rw [ham, hbm]; by_cases h : a > b <;> simp [h]

theorem vcBinary_u32_eq_u32 {cfg tags m} {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .eq (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) (.int .u32)
      (.int .u32 (BitVec.ofNat IntKind.u32.bits b)) (.int .u32) K ↔
    K (.int .i32 (if decide (a = b) then 1 else 0)) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.cmpOrd]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  have ham : ((a : Int) % (4294967296 : Int)).toNat = a := by omega
  have hbm : ((b : Int) % (4294967296 : Int)).toNat = b := by omega
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    true_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, BitVec.toNat_ofInt]
  change K (.int .i32 (if decide ((((a : Int) % (4294967296 : Int)).toNat : Int) =
        ((b : Int) % (4294967296 : Int)).toNat) then 1 else 0)) (.int .i32) ↔ _
  rw [ham, hbm]; by_cases h : a = b <;> simp [h, Int.ofNat_inj]

theorem vcBinary_u32_ne_u32 {cfg tags m} {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ne (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) (.int .u32)
      (.int .u32 (BitVec.ofNat IntKind.u32.bits b)) (.int .u32) K ↔
    K (.int .i32 (if decide (a ≠ b) then 1 else 0)) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.cmpOrd]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  have ham : ((a : Int) % (4294967296 : Int)).toNat = a := by omega
  have hbm : ((b : Int) % (4294967296 : Int)).toNat = b := by omega
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    true_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, BitVec.toNat_ofInt]
  change K (.int .i32 (if decide ((((a : Int) % (4294967296 : Int)).toNat : Int) ≠
        ((b : Int) % (4294967296 : Int)).toNat) then 1 else 0)) (.int .i32) ↔ _
  rw [ham, hbm]; by_cases h : a = b <;> simp [h, Int.ofNat_inj]

theorem vcBinary_u32_eq_i32_zero {cfg tags m} {a : Nat} (ha : a < 2 ^ 32)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .eq (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) (.int .u32)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) (.int .i32) K ↔
    K (.int .i32 (if decide (a = 0) then 1 else 0)) (.int .i32) := by
  have h := vcBinary_u32_eq_i32 (cfg := cfg) (tags := tags) (m := m)
    (a := BitVec.ofNat IntKind.u32.bits a) (b := 0) (by omega) (by omega) (K := K)
  simpa [IntKind.bits, Nat.mod_eq_of_lt ha, Int.natCast_eq_zero] using h

theorem vcBinary_u16_add_u32_one {cfg tags m} {v : Nat} (hv : v < 2 ^ 16)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .u16 (BitVec.ofNat 16 v)) (.int .u16)
      (.int .u32 (BitVec.ofInt IntKind.u32.bits 1)) (.int .u32) K ↔
    K (.int .u32 (BitVec.ofNat IntKind.u32.bits (v + 1))) (.int .u32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
  rw [show IntKind.u16.usualArith .u32 = .u32 from rfl]
  have h1 : (BitVec.ofInt 32 1).toNat = 1 := by decide
  have hbv : BitVec.ofInt 32 (v : Int) + BitVec.ofInt 32 1 = BitVec.ofNat 32 (v + 1) := by
    apply BitVec.eq_of_toNat_eq; simp
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    false_implies, true_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, h1]
  change K (.int .u32 (BitVec.ofInt 32 (v : Int) + BitVec.ofInt 32 1)) (.int .u32) ↔
    K (.int .u32 (BitVec.ofNat 32 (v + 1))) (.int .u32)
  rw [hbv]

theorem vcBinary_u16_ge_u32 {cfg tags m} {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 32)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ge (.int .u16 (BitVec.ofNat 16 a)) (.int .u16)
      (.int .u32 (BitVec.ofNat IntKind.u32.bits b)) (.int .u32) K ↔
    K (.int .i32 (if decide (a ≥ b) then 1 else 0)) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.cmpOrd]
  rw [show IntKind.u16.usualArith .u32 = .u32 from rfl]
  have ham : ((a : Int) % (4294967296 : Int)).toNat = a := by omega
  have hbm : ((b : Int) % (4294967296 : Int)).toNat = b := by omega
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    true_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, BitVec.toNat_ofInt]
  change K (.int .i32 (if decide ((((a : Int) % (4294967296 : Int)).toNat : Int) ≥
        ((b : Int) % (4294967296 : Int)).toNat) then 1 else 0)) (.int .i32) ↔ _
  rw [ham, hbm]; by_cases h : a ≥ b <;> simp [h]

theorem vcBinary_u16_sub_u32 {cfg tags m} {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 16)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub (.int .u16 (BitVec.ofNat 16 a)) (.int .u16)
      (.int .u32 (BitVec.ofNat IntKind.u32.bits b)) (.int .u32) K ↔
    K (.int .u32 (BitVec.ofNat IntKind.u32.bits (a - b))) (.int .u32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
  rw [show IntKind.u16.usualArith .u32 = .u32 from rfl]
  have hsub : BitVec.ofInt 32 (a : Int) - BitVec.ofInt 32 (b : Int) = BitVec.ofNat 32 (a - b) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have ham : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
    have hbm : ((b : Int) % ((2 ^ 32 : Nat) : Int)).toNat = b := by omega
    rw [ham, hbm]; omega
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    false_implies, true_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)]
  change K (.int .u32 (BitVec.ofInt 32 (a : Int) - BitVec.ofInt 32 (b : Int))) (.int .u32) ↔
    K (.int .u32 (BitVec.ofNat 32 (a - b))) (.int .u32)
  rw [hsub]

theorem vcBinary_u16_add_neg_one {cfg tags m} {v : Nat} (h1 : 1 ≤ v) (hv : v < 2 ^ 16)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .u16 (BitVec.ofNat 16 v)) (.int .u16)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (-1))) (.int .i32) K ↔
    K (.int .i32 (BitVec.ofInt IntKind.i32.bits ((v - 1 : Nat) : Int))) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
  rw [show IntKind.u16.usualArith .i32 = .i32 from rfl]
  have hbv : (BitVec.ofInt 32 (v : Int)).toInt = (v : Int) := by
    rw [BitVec.toInt_ofInt]; exact int_bmod_pow32 (by omega) (by omega)
  have hm1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
  have hrg : IntKind.i32.inRange ((v : Int) + -1) = true := by
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal
    dsimp only [IntKind.signed, IntKind.bits]; simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hadd : BitVec.ofInt 32 (v : Int) + BitVec.ofInt 32 (-1) = BitVec.ofInt 32 ((v - 1 : Nat) : Int) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_add, hbv, hm1, BitVec.toInt_ofInt, int_bmod_pow32 (by omega) (by omega)]
    rw [int_bmod_pow32 (by omega) (by omega)]; omega
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, hbv, hm1, hrg, true_implies, true_and]
  change K (.int .i32 (BitVec.ofInt 32 (v : Int) + BitVec.ofInt 32 (-1))) (.int .i32) ↔
    K (.int .i32 (BitVec.ofInt 32 ((v - 1 : Nat) : Int))) (.int .i32)
  rw [hadd]

theorem vcBinary_i32_u16_eq_zero {cfg tags m} {n : Nat} (hn : n < 2 ^ 16)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .eq (.int .i32 (BitVec.ofInt IntKind.i32.bits (n : Int))) (.int .u16)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) (.int .i32) K ↔
    K (.int .i32 (if decide (n = 0) then 1 else 0)) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.cmpOrd]
  have hnb : (BitVec.ofInt 32 (n : Int)).toInt = (n : Int) := by
    rw [BitVec.toInt_ofInt]; exact int_bmod_pow32 (by omega) (by omega)
  have h0b : (BitVec.ofInt 32 0).toInt = 0 := by decide
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, hnb, h0b, true_and]
  by_cases h : n = 0 <;> simp [h]

theorem vcBinary_i32_le_zero {cfg tags m} {z : Int}
    (hlo : -(2 ^ 31 : Int) ≤ z) (hhi : z < 2 ^ 31) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .le (.int .i32 (BitVec.ofInt IntKind.i32.bits z)) (.int .i32)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) (.int .i32) K ↔
    K (.int .i32 (if decide (z ≤ 0) then 1 else 0)) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.cmpOrd]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  have hzb : (BitVec.ofInt 32 z).toInt = z := by rw [BitVec.toInt_ofInt]; exact int_bmod_pow32 hlo hhi
  have h0b : (BitVec.ofInt 32 0).toInt = 0 := by decide
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, hzb, h0b, true_and]

theorem vcBinary_i32_shl_u32 {cfg tags m} {k : Nat} (hk : k ≤ 30)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .shl (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32)
      (.int .u32 (BitVec.ofNat IntKind.u32.bits k)) (.int .u32) K ↔
    K (.int .i32 (BitVec.ofInt IntKind.i32.bits ((2 ^ k : Nat) : Int))) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
  rw [show IntKind.i32.promote = .i32 from rfl]
  have h1b : (BitVec.ofInt 32 1).toInt = 1 := by decide
  have hk_lt : k < 2 ^ 32 := Nat.lt_of_le_of_lt hk (by decide)
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hrg : IntKind.i32.inRange ((2 ^ k : Nat) : Int) = true := by
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal
    dsimp only [IntKind.signed, IntKind.bits]
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    have hlo : (0 : Int) ≤ ((2 ^ k : Nat) : Int) := Int.natCast_nonneg _
    have hhi : ((2 ^ k : Nat) : Int) ≤ ((2 ^ 30 : Nat) : Int) := Int.ofNat_le.mpr hpow
    exact ⟨by omega, by omega⟩
  have hmul : (1 : Int) * (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by simp [Int.natCast_pow]
  have h1ge : (0 : Int) ≤ 1 := by omega
  have hkge : (0 : Int) ≤ (k : Int) := by omega
  have hklt : (k : Int) < ((32 : Nat) : Int) := by omega
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt, h1b, Int.toNat_natCast, h1ge, hkge, hklt,
    hmul, hrg, true_and]

theorem vcBinary_ptr_add_u32 {cfg tags m} {b : BlockId} {off off' : Int64} {idx : Nat}
    (hidx : idx < 2 ^ 32)
    (hadd : Sem.evalPtrAdd cfg tags m (.ptr b off) codeCTy idx = some (.ptr b off'))
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.ptr b off) codeCTy.ptr
      (.int .u32 (BitVec.ofNat IntKind.u32.bits idx)) (.int .u32) K ↔
    K (.ptr b off') codeCTy.ptr := by
  have hbin : Sem.applyBinary cfg tags m .add (.ptr b off) codeCTy.ptr
      (.int .u32 (BitVec.ofNat IntKind.u32.bits idx)) (.int .u32) =
      some (.ptr b off', codeCTy.ptr) := by
    unfold Sem.applyBinary
    simp only [CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, valAsInt_u32_bits idx hidx]
    simpa using congrArg (Option.map fun x => (x, codeCTy.ptr)) hadd
  have hne : (BinOp.add == BinOp.eq || BinOp.add == BinOp.ne) = false := rfl
  unfold vcBinary
  simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hbin]

theorem vcBinary_ptr_sub_ptr {cfg tags m} {b : BlockId} {off1 off2 : Int64} {idx : Nat}
    (hdiff : Sem.evalPtrDiff cfg tags m (.ptr b off1) (.ptr b off2) codeCTy =
      some (.int .i64 (BitVec.ofInt 64 idx)))
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub (.ptr b off1) codeCTy.ptr (.ptr b off2) codeCTy.ptr K ↔
    K (.int .i64 (BitVec.ofInt IntKind.i64.bits idx)) (.int .i64) := by
  have hbin : Sem.applyBinary cfg tags m .sub (.ptr b off1) codeCTy.ptr (.ptr b off2) codeCTy.ptr =
      some (.int .i64 (BitVec.ofInt IntKind.i64.bits idx), .int .i64) := by
    unfold Sem.applyBinary
    simp only [CTy.isPtr, CTy.unqual, Bool.true_or, Bool.and_self, ↓reduceIte]
    simpa [IntKind.bits] using congrArg (Option.map fun x => (x, CTy.int .i64)) hdiff
  have hne : (BinOp.sub == BinOp.eq || BinOp.sub == BinOp.ne) = false := rfl
  unfold vcBinary
  simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hbin]

theorem freeStack_three_eq_dropBlks {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} {ctx : TableCtx prog gEnv m0 os0 m_init os}
    (fr : TableFrame ctx) {m : Mem} (heff : fr.eff m) :
    m.freeStack [fr.offsBid, fr.countBid, fr.hereBid] =
      dropBlks m [fr.offsBid, fr.countBid, fr.hereBid] := by
  have hstk_cur : ∀ b ∈ ([fr.offsBid, fr.countBid, fr.hereBid] : List BlockId),
      ∃ blk, m.blocks b = some blk ∧ blk.kind = .stack := by
    intro b hb
    obtain ⟨blk0, hb0, hk0⟩ := fr.hslot.is_stack b hb
    have hmb : fr.stkSet b := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> simp [TableFrame.stkSet]
    obtain ⟨blk', hb', hmeta, _⟩ := heff.2.2.2.1 b blk0 hb0 (Or.inr hmb) id
    exact ⟨blk', hb', hmeta.2.2.2.1.trans hk0⟩
  cases m with
  | mk blks nb frs =>
    simp only [Mem.freeStack, dropBlks]; congr 1; funext b
    by_cases hm : b ∈ ([fr.offsBid, fr.countBid, fr.hereBid] : List BlockId)
    · obtain ⟨blk, hb, hk⟩ := hstk_cur b hm; dsimp only at hb; simp [hm, hb, hk]
    · simp [hm]

theorem exitBlock_table_noop {hereBid countBid offsBid : BlockId} {m : Mem} {os : OSState}
    (r r0 : RegEnv) (stk0 : Env) (hr : r.length = 24) (hr0 : r0.length = 24) (hstk0 : stk0.length = 3) :
    ({ regs := r, stack := mkTableStack hereBid countBid offsBid, mem := m, os := os } : SymState).exitBlock
      r0.length stk0.length =
    ⟨r, mkTableStack hereBid countBid offsBid, m, os⟩ := by
  unfold SymState.exitBlock
  have hfl : (mkTableStack hereBid countBid offsBid).length = 3 := rfl
  simp only [hr, hr0, hstk0, hfl, Nat.sub_self, List.drop_zero]
  cases m; simp [Mem.freeStack]

theorem exitBlock_table_24_3 {hereBid countBid offsBid : BlockId} {m : Mem} {os : OSState}
    (r : RegEnv) (hr : r.length = 24) :
    ({ regs := r, stack := mkTableStack hereBid countBid offsBid, mem := m, os := os } : SymState).exitBlock 24 3 =
    ⟨r, mkTableStack hereBid countBid offsBid, m, os⟩ := by
  unfold SymState.exitBlock
  have hfl : (mkTableStack hereBid countBid offsBid).length = 3 := rfl
  simp only [hr, hfl, Nat.sub_self, List.drop_zero]
  cases m; simp [Mem.freeStack]

theorem mkTableRegs_set_fill {tc lb loff cv tpb tpo bpb bpo wb woff rv v} :
    RegEnv.set (mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv) "fill" v (.int .u32) =
      mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff { rv with v_fill := v } := rfl

theorem mkTableRegs_set_incr {tc lb loff cv tpb tpo bpb bpo wb woff rv v} :
    RegEnv.set (mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv) "incr" v (.int .u32) =
      mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff { rv with v_incr := v } := rfl

theorem mkTableRegs_set_left {tc lb loff cv tpb tpo bpb bpo wb woff rv v} :
    RegEnv.set (mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv) "left" v (.int .i32) =
      mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff { rv with v_left := v } := rfl

theorem mkTableRegs_set_curr {tc lb loff cv tpb tpo bpb bpo wb woff rv v} :
    RegEnv.set (mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv) "curr" v (.int .u32) =
      mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff { rv with v_curr := v } := rfl

theorem mkTableRegs_set_next {tc lb loff cv tpb tpo bpb bpo wb woff rv v} :
    RegEnv.set (mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv) "next" v (.ptr codeCTy) =
      mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff { rv with v_next := v } := rfl

theorem mkTableRegs_set_low {tc lb loff cv tpb tpo bpb bpo wb woff rv v} :
    RegEnv.set (mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv) "low" v (.int .u32) =
      mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff { rv with v_low := v } := rfl

theorem mkTableRegs_set_used {tc lb loff cv tpb tpo bpb bpo wb woff rv v} :
    RegEnv.set (mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv) "used" v (.int .u32) =
      mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff { rv with v_used := v } := rfl

theorem mkTableRegs_set_drop {tc lb loff cv tpb tpo bpb bpo wb woff rv v} :
    RegEnv.set (mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv) "drop" v (.int .u32) =
      mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff { rv with v_drop := v } := rfl

theorem mkTableRegs_set_min {tc lb loff cv tpb tpo bpb bpo wb woff rv v} :
    RegEnv.set (mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv) "min" v (.int .u32) =
      mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff { rv with v_min := v } := rfl

theorem mkTableRegs_set_sym {tc lb loff cv tpb tpo bpb bpo wb woff rv v} :
    RegEnv.set (mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv) "sym" v (.int .u32) =
      mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff { rv with v_sym := v } := rfl

theorem mkTableRegs_set_len {tc lb loff cv tpb tpo bpb bpo wb woff rv v} :
    RegEnv.set (mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv) "len" v (.int .u32) =
      mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff { rv with v_len := v } := rfl

theorem mkTableRegs_set_huff {tc lb loff cv tpb tpo bpb bpo wb woff rv v} :
    RegEnv.set (mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff rv) "huff" v (.int .u32) =
      mkTableRegs tc lb loff cv tpb tpo bpb bpo wb woff { rv with v_huff := v } := rfl

noncomputable def loop7BodyList (prog : Prog) : List AnnStmt :=
  match (inflateTableBodyList prog).drop 49 with
  | (.forLoop _ _ _ (.block ss) _ _) :: _ => ss
  | _ => []

noncomputable def loop8Ann (prog : Prog) : AnnStmt :=
  ((loop7BodyList prog).drop 5).headD .nop

noncomputable def loop9Ann (prog : Prog) : AnnStmt :=
  ((loop7BodyList prog).drop 7).headD .nop

noncomputable def subtableBlockList (prog : Prog) : List AnnStmt :=
  match (loop7BodyList prog).drop 11 with
  | (.ifStmt _ (.block ss) none) :: _ => ss
  | _ => []

noncomputable def loop10Ann (prog : Prog) : AnnStmt :=
  ((subtableBlockList prog).drop 4).headD .nop

def rawInflateTableStmts : List CStmt :=
  match inftreesTU_fn_inflate_table.body with
  | .block ss => ss
  | _ => []

def rawLoop7Stmts : List CStmt :=
  match rawInflateTableStmts.drop 49 with
  | (.forStmt _ _ _ (.block ss)) :: _ => ss
  | _ => []

def rawSubtableStmts : List CStmt :=
  match rawLoop7Stmts.drop 11 with
  | (.ifStmt _ (.block ss) none) :: _ => ss
  | _ => []

def loop7Idx : Nat × Nat :=
  let (_, li, ji) := annotateCStmtListAux {} 0 0 (rawInflateTableStmts.take 49)
  (li + 1, ji)

def subtableIdx : Nat × Nat :=
  let (_, li, ji) := annotateCStmtListAux {} loop7Idx.1 loop7Idx.2 (rawLoop7Stmts.take 11)
  (li, ji + 1)

theorem loop7BodyList_eq (prog : Prog) :
    loop7BodyList prog =
      (annotateCStmtListAux (inflateTableAnnCfg prog) loop7Idx.1 loop7Idx.2 rawLoop7Stmts).1 := rfl

theorem subtableBlockList_eq (prog : Prog) :
    subtableBlockList prog =
      (annotateCStmtListAux (inflateTableAnnCfg prog) subtableIdx.1 subtableIdx.2 rawSubtableStmts).1 := rfl

theorem append_eq {α : Type _} (xs ys : List α) : xs ++ ys = List.append xs ys := rfl

theorem annotateCStmtListAux_length (cfg : AnnConfig) :
    ∀ ss li ji, (annotateCStmtListAux cfg li ji ss).1.length = ss.length
  | [], _, _ => rfl
  | _ :: ss, li, ji => by
    simp only [annotateCStmtListAux, List.length_cons]
    exact congrArg (· + 1) (annotateCStmtListAux_length cfg ss _ _)

theorem loop7BodyList_length (prog : Prog) : (loop7BodyList prog).length = 12 := by
  rw [loop7BodyList_eq, annotateCStmtListAux_length]; rfl

theorem subtableBlockList_length (prog : Prog) : (subtableBlockList prog).length = 11 := by
  rw [subtableBlockList_eq, annotateCStmtListAux_length]; rfl

theorem drop_loop7_ne_nil (prog : Prog) {k : Nat} (hk : k < 12) :
    (loop7BodyList prog).drop k ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [List.length_drop, loop7BodyList_length, List.length_nil] at this
  omega

theorem drop_subtable_ne_nil (prog : Prog) {k : Nat} (hk : k < 11) :
    (subtableBlockList prog).drop k ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [List.length_drop, subtableBlockList_length, List.length_nil] at this
  omega

theorem vcStmtListGen_cons_of_ne_nil {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {hd : AnnStmt} {tl : List AnnStmt}
    (hne : tl ≠ []) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k
        { regs := r, stack := stk, mem := m, os := os } (hd :: tl) =
      vcStmtGen strict prog cfg contracts baseEnv retTy
        { k with
          normal := fun s1 => vcStmtListGen strict prog cfg contracts baseEnv retTy k s1 tl
          onGoto := fun lbl s1 =>
            match hgt : AnnStmt.findGotoAnnList lbl tl with
            | some (tgt, fs) =>
              have _hlt : sizeOf tgt + AnnStmt.framesSize fs < sizeOf tl :=
                AnnStmt.findGotoAnnList_sizeOf_lt hgt
              vcStmtGen strict prog cfg contracts baseEnv retTy
                (vcFramesCont strict prog cfg contracts baseEnv retTy k s1 fs) s1 tgt
            | none =>
              AnnStmt.annHasLabelList lbl tl = false ∧ k.onGoto lbl s1 }
        { regs := r, stack := stk, mem := m, os := os } hd := by
  cases tl with
  | nil => contradiction
  | cons hd2 tl2 => exact vcStmtListGen_cons_mk

end Stage3Helpers

local macro "vc_tstep" : tactic => `(tactic| (
  try refine vcStmtGen_expr_mk.mpr ?_
  try dsimp only [mkTableRegs]
  try simp only [val_u32_ofNat_eq, val_i32_ofInt_eq, val_u32_ofInt_eq, val_u32_ne_undef]
  try simp only [
    vcExprR_paren_mk, vcExprR_lit_mk, vcExprR_var_mk, vcExprR_unary_mk, vcExprR_cast_mk,
    vcExprR_binary_mk, vcExprR_assign_var_mk, vcExprDiscard_assign_var_mk,
    vcExprDiscard_incDec_mk, vcExprR_incDec_var_mk,
    RegEnv.lookup_cons, RegEnv.lookup_nil, RegEnv.set_cons, regEnv_set_nil,
    string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    vcVarCont_some, vcVarCont_none, vcAssignVarCont_some, vcAssignStepCont_some,
    vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some, vcIncDecVarCont_some,
    isScalarPlaceTy_int, isScalarPlaceTy_typedef, isScalarPlaceTy_ptr,
    CTy.isConst, CTy.unqual, CTy.decay, Bool.not_false,
    symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk, contPost_normal_mk]
  try simp only [
    vcVarCont_some, vcAssignVarCont_some, vcAssignStepCont_some,
    vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some, vcIncDecVarCont_some,
    isScalarPlaceTy_int, isScalarPlaceTy_typedef, isScalarPlaceTy_ptr,
    CTy.isConst, CTy.unqual, CTy.decay, Bool.not_false,
    RegEnv.lookup_cons, RegEnv.lookup_nil, RegEnv.set_cons, regEnv_set_nil,
    string_beq_eq_decide, String.reduceEq,
    vcCast_int, vcPureCast?, vcBinary_int_mk, vcBinaryIntCont_some, intKind_beq_eq_decide,
    vcArithBody_i32, vcArithBody_u32, vcShiftBody_i32, vcShiftBody_u32,
    binOp_beq_shl, binOp_beq_shr, binOp_beq_eq, binOp_beq_ne,
    vcUnary_int_mk, vcUnBody_i32, vcUnBody_u32,
    promote_i32, promote_u32, usualArith_u32_u32, usualArith_u32_i32, usualArith_i32_i32,
    intKind?_int, intKind?_typedef, isVoid_int, isPtr_int, isFnCTy_int,
    Sem.valAsInt?, Sem.ofIntCast, Sem.assignOpToBin?, Sem.cmpOrd,
    IntKind.signed, IntKind.inRange,
    val_int_ne_undef, val_u32_ne_undef, val_ptr_ne_undef, val_null_ne_undef,
    bv_ofInt_valIntNum, ofIntCast_valIntNum, valIntNum, bv_ofInt_zero, bv_toNat_zero,
    bitVec_ofInt_toNat, bitVec_ofInt_toInt, bv_toInt_zero,
    valScalarTyped_int_eq, valScalarTyped_ptr_eq, valScalarTyped_null_eq,
    vcBindVal_int, vcBindVal_ptr, vcBranch_int,
    List.not_mem_nil, not_false_eq_true, true_and, and_true,
    decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false,
    Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
    Bool.or_false, Bool.false_or, ↓reduceIte, beq_self_eq_true,
    Nat.reduceAdd, Nat.reduceSub, Int.reduceAdd, Int.reduceSub, Int.reduceNeg]
  try simp only [
    vcAssignStepCont_some, vcDiscardAssignStepCont_some, vcBinary_int_mk, vcBinaryIntCont_some,
    intKind_beq_eq_decide, vcArithBody_i32, vcArithBody_u32, vcCast_int, vcPureCast?,
    promote_i32, promote_u32, usualArith_u32_u32, usualArith_u32_i32, usualArith_i32_i32,
    intKind?_int, intKind?_typedef, isVoid_int, isPtr_int, isFnCTy_int,
    Sem.valAsInt?, Sem.ofIntCast, Sem.assignOpToBin?, Sem.cmpOrd,
    IntKind.signed, IntKind.inRange,
    val_int_ne_undef, val_u32_ne_undef,
    bv_ofInt_valIntNum, ofIntCast_valIntNum, valIntNum, bv_ofInt_zero, bv_toNat_zero,
    bitVec_ofInt_toNat, bitVec_ofInt_toInt, bv_toInt_zero,
    valScalarTyped_int_eq, valScalarTyped_ptr_eq, valScalarTyped_null_eq,
    vcBindVal_int, vcBindVal_ptr, vcBranch_int,
    List.not_mem_nil, not_false_eq_true, true_and, and_true,
    decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false,
    Bool.and_true, Bool.true_and, Bool.or_false, Bool.false_or, ↓reduceIte, beq_self_eq_true]))

local macro "vc_split" : tactic => `(tactic| (
  try simp only [vcBranch_i32_one, vcBranch_i32_zero]
  try simp only [vcBranch_ite_decide, vcBranch_ite_bool, vcBranch_bool_not, vcBranch_ite_int,
    vcBranch_int, vcBranch_ptr, vcBranch_null, vcBranch_fnPtr,
    bv32_ite_decide_ne_zero, bv32_ite_decide_eq_zero,
    ite_one_zero_ne_zero, bv32_ne_zero_iff, beq_iff_eq, Int.ofNat_inj,
    decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  constructor))

local macro "by_contra " h:ident : tactic =>
  `(tactic| refine Classical.byContradiction fun $h => ?_)

/-! ## Section 3 — Stage 3: Loops 7–10 & Table Finalization (`[49..53]`) -/

section Stage3

/-- Post-Loop-7 exit (`[50..53]`): trailing incomplete-code entry, `*table += used`, `*bits = root`, `return 0`. -/
theorem stage3_post_loop7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (fr : TableFrame ctx) (k : ContPost)
    (hk_ret : ∀ rv m_ret os_ret,
      FrozenInflateTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    {m : Mem} {rv : TableRegVals} {len root drop used huff nextOff : Nat}
    (hv_len : rv.v_len = .int .u32 (BitVec.ofNat IntKind.u32.bits len))
    (hv_root : rv.v_root = .int .u32 (BitVec.ofNat IntKind.u32.bits root))
    (hv_drop : rv.v_drop = .int .u32 (BitVec.ofNat IntKind.u32.bits drop))
    (hv_used : rv.v_used = .int .u32 (BitVec.ofNat IntKind.u32.bits used))
    (hv_huff : rv.v_huff = .int .u32 (BitVec.ofNat IntKind.u32.bits huff))
    (hv_next : rv.v_next = .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * nextOff)))
    (heff : fr.eff m)
    (h1r : 1 ≤ root) (hr0 : root ≤ ctx.root0) (hr15 : root ≤ 15)
    (hpow : 2 ^ root ≤ used) (hcap : used ≤ ctx.cap)
    (hc0 : ctx.typeCode.toNat = 0 → used ≤ 128)
    (hc1 : ctx.typeCode.toNat = 1 → used ≤ 1332)
    (hc2 : ctx.typeCode.toNat = 2 → used ≤ 400)
    (hhuff_lt : huff < 2 ^ 32)
    (hhere : ∃ hereVals, StructAt prog.tags m fr.hereBid 0 codeCTySchema true hereVals)
    (htp : Sem.readVal prog.tags m ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (hhuff0 : huff = 0 → ∀ i < used, SlotValid prog.tags m ctx.tb ctx.toff root used (decide (ctx.typeCode.toNat = 2)) i)
    (hhuff_ne : huff ≠ 0 →
      huff = 1 ∧ nextOff = 0 ∧ used = 2 ∧ root = 1 ∧ len = 1 ∧ drop = 0 ∧
      SlotValid prog.tags m ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) 0) :
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv,
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
      ((inflateTableBodyList prog).drop 50) := by
  have hcap_ge := ctx.cap_ge_400
  have hused_lt : used < 2 ^ 32 := by
    have := ctx.htc_le
    rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with
      h0 | h1 | h2
    · have := hc0 h0; omega
    · have := hc1 h1; omega
    · have := hc2 h2; omega
  -- Shared continuation for `[51..53]`: `*table += used; *bits = root; return 0;`
  have finish : ∀ (m_fin : Mem), fr.eff m_fin →
      Sem.readVal prog.tags m_fin ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) →
      (∀ i < used, SlotValid prog.tags m_fin ctx.tb ctx.toff root used (decide (ctx.typeCode.toNat = 2)) i) →
      vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
        (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv,
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m_fin, os⟩
        ((inflateTableBodyList prog).drop 51) := by
    intro m_fin heff_f htp_f hslots_f
    have htbl_f := fr.arraySlice_tb heff_f
    have hadd_u := evalPtrAdd_codeCTy (cfg := zlibPointerConfig) htbl_f hcap
    obtain ⟨m1, hwr_tp, hmut_tp, hrd_tp⟩ :=
      typedCell_write_ptr (fr.typedCell_tpb heff_f) (pb := ctx.tb) (poff := Int64.ofInt (ctx.toff.toInt + 4 * used))
    have heff1 : fr.eff m1 :=
      heff_f.step_memMutRange_gen hmut_tp
        (by rcases (fr.typedCell_tpb heff_f) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; simp [hb])
        (Or.inr mem_mutRanges_tpb)
    obtain ⟨m2, hwr_bp, hmut_bp, hrd_bp⟩ :=
      typedCell_write_u32 (fr.typedCell_bpb heff1) (BitVec.ofNat 32 root)
    have heff2 : fr.eff m2 :=
      heff1.step_memMutRange_gen hmut_bp
        (by rcases (fr.typedCell_bpb heff1) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; simp [hb])
        (Or.inr mem_mutRanges_bpb)
    have htp_m2 : Sem.readVal prog.tags m2 ctx.tpb ctx.tpo huffCodeCTy.ptr =
        some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * used))) := by
      rcases (fr.typedCell_tpb heff1) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
      injection hpt with h1 h2; subst h1 h2
      have htpinB := inBounds_iff.mp htpin
      have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
      rw [hsz8] at htpinB
      have hbp0 : 0 ≤ ctx.bpo.toInt := (inBounds_iff.mp ctx.hbpb_inB).1
      rw [readVal_eq_of_memMutRange_disj_bytes hmut_bp htpbk ctx.hdisj_tp_bp htpinB.1 hbp0
        (Nat.le_refl _) (Nat.le_refl _) htpinB.1 (Nat.le_refl _) (by rw [hsz8]; exact Nat.le_refl _) htpinB.2]
      exact hrd_tp
    have hslots_m2 : ∀ i < used, SlotValid prog.tags m2 ctx.tb ctx.toff root used (decide (ctx.typeCode.toNat = 2)) i := by
      intro i hi
      have hs1 : SlotValid prog.tags m1 ctx.tb ctx.toff root used (decide (ctx.typeCode.toNat = 2)) i := by
        rcases htbl_f.blkProps with ⟨tbk, htbk, _, htin, _⟩
        rw [sizeofTy_codeCTy, Nat.mul_comm] at htin
        exact (hslots_f i hi).of_memMut_disj_bytes htbk htin hmut_tp ctx.hdisj_tp_tb
          (inBounds_iff.mp ctx.htpb_inB).1 (Nat.le_refl _) (Nat.le_refl _) (by omega)
      have htbl1 := fr.arraySlice_tb heff1
      rcases htbl1.blkProps with ⟨tbk, htbk, _, htin, _⟩
      rw [sizeofTy_codeCTy, Nat.mul_comm] at htin
      exact hs1.of_memMut_disj_bytes htbk htin hmut_bp ctx.hdisj_bp_tb
        (inBounds_iff.mp ctx.hbpb_inB).1 (Nat.le_refl _) (Nat.le_refl _) (by omega)
    have htp_blk_f : ∃ blk, m_fin.blocks ctx.tpb = some blk := by
      rcases (fr.typedCell_tpb heff_f) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; exact ⟨bk, hb⟩
    have hbp_blk1 : ∃ blk, m1.blocks ctx.bpb = some blk := by
      rcases (fr.typedCell_bpb heff1) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; exact ⟨bk, hb⟩
    have htp_f' : Sem.readVal prog.tags m_fin ctx.tpb ctx.tpo codeCTy.ptr = some (.ptr ctx.tb ctx.toff) := htp_f
    have hwr_tp' : Sem.writeVal m_fin ctx.tpb ctx.tpo codeCTy.ptr
        (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * used))) = some m1 := hwr_tp
    dsimp only [inflateTableBodyList, inftreesTU_fn_inflate_table, inflateTableAnnCfg,
      annotateCStmtAux, annotateCStmtListAux, List.append, List.contains, List.elem, List.any, List.drop]
    -- [51] `*table += used;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_deref_mk, vcExprL_deref_mk]
    simp only [vcExprR_var_mk, vcVarCont_some, hv_used,
      RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay, isAggTy,
      List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
      vcAssignPlaceFinish, Sem.assignOpToBin?, htp_blk_f, htp_f',
      vcBinary_ptr_add_u32 hused_lt hadd_u, vcCast_ptr, vcPureCast_ptr, valScalarTyped_ptr_eq, hwr_tp']
    -- [52] `*bits = root;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_deref_mk, vcExprL_deref_mk]
    simp only [vcExprR_var_mk, vcVarCont_some, hv_root,
      RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay, isAggTy,
      List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
      vcAssignPlaceFinish, Sem.assignOpToBin?, hbp_blk1, vcCast_int, vcPureCast_u32_of_u32,
      valScalarTyped_u32_eq]
    have hwr_bp' : Sem.writeVal m1 ctx.bpb ctx.bpo (.int .u32) (.int .u32 (BitVec.ofNat IntKind.u32.bits root)) = some m2 := hwr_bp
    rw [hwr_bp']; dsimp only
    -- [53] `return 0;`
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
    simp only [vcExprR_lit_mk, Sem.ofIntCast, vcCast_int, vcPureCast_i32_of_i32]
    apply hk_ret
    have hexit_eff := fr.to_exit_eff heff2
    have hfree_eq := freeStack_three_eq_dropBlks fr heff2
    have htp_ret : Sem.readVal prog.tags (m2.freeStack [fr.offsBid, fr.countBid, fr.hereBid])
        ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * used))) := by
      rw [hfree_eq, readVal_eq_of_blocks_eq prog.tags
        (dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.htpb_blk))]
      exact htp_m2
    have hbp_ret : Sem.readVal prog.tags (m2.freeStack [fr.offsBid, fr.countBid, fr.hereBid])
        ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 root)) := by
      rw [hfree_eq, readVal_eq_of_blocks_eq prog.tags
        (dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.hbpb_blk))]
      exact hrd_bp
    have hnewOff : (Int64.ofInt (ctx.toff.toInt + 4 * (used : Int))).toInt = ctx.toff.toInt + 4 * (used : Int) := by
      have hinB := inBounds_iff.mp ctx.htb_inB
      have hszlt := ctx.tblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
      exact int64_ofInt_toInt (by omega) (by omega)
    have hslots_ret : ∀ i < used, SlotValid prog.tags (m2.freeStack [fr.offsBid, fr.countBid, fr.hereBid])
        ctx.tb ctx.toff root used (decide (ctx.typeCode.toNat = 2)) i := fun i hi => by
      rw [hfree_eq]
      exact (hslots_m2 i hi).of_blocks_eq (dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.htb_blk))
    exact ctx.post_ok_of_exit (root' := root) (used := used) hexit_eff htp_ret hbp_ret hnewOff
      h1r hr0 hr15 hpow hcap hc0 hc1 hc2 hslots_ret
  -- [50] `if (huff != 0) { here.op = 64; here.bits = (unsigned char)(len - drop); here.val = 0; next[huff] = here; }`
  have hdrop50 : (inflateTableBodyList prog).drop 50 =
      ((inflateTableBodyList prog).drop 50).headD .nop :: (inflateTableBodyList prog).drop 51 := rfl
  rw [hdrop50]
  dsimp only [inflateTableBodyList, inftreesTU_fn_inflate_table, inflateTableAnnCfg,
    annotateCStmtAux, annotateCStmtListAux, List.append, List.contains, List.elem, List.any,
    List.drop, List.headD]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  simp only [vcExprR_binary_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some, hv_huff,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    Sem.ofIntCast, vcBinary_u32_ne_i32 hhuff_lt (b := 0) (by omega) (by omega)]
  vc_split
  · intro hhuff_nz
    have hh_ne : huff ≠ 0 := by omega
    obtain ⟨hh1, hno0, hu2, hr1, hlen1, hdr0, hslot0⟩ := hhuff_ne hh_ne
    subst hh1 hno0 hu2 hr1 hlen1 hdr0
    rcases hhere with ⟨hereVals, hhereS⟩
    have hhere_ne_tp : fr.hereBid ≠ ctx.tpb := fun h => fr.not_stk_of_init_some ctx.htpb_blk (h ▸ Or.inl rfl)
    have hhere_ne_tb : fr.hereBid ≠ ctx.tb := fun h => fr.not_stk_of_init_some ctx.htb_blk (h ▸ Or.inl rfl)
    have hhere_blk : ∃ blk, m.blocks fr.hereBid = some blk := by rcases hhereS.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    obtain ⟨m1, hwr1, hh1, hmut1⟩ := hhereS.writeField_some (fld := "op")
      (fd := ⟨"op", 0, .int .u8, 1, 1⟩) rfl rfl ⟨BitVec.ofNat 8 64, rfl⟩
    have heff1 : fr.eff m1 := heff.step_memMutRange_gen hmut1 (by rcases hhere_blk with ⟨bk, hb⟩; simp [hb])
      (Or.inl (Or.inl rfl))
    obtain ⟨m2, hwr2, hh2, hmut2⟩ := hh1.writeField_some (fld := "bits")
      (fd := ⟨"bits", 1, .int .u8, 1, 1⟩) rfl rfl ⟨BitVec.ofNat 8 1, rfl⟩
    have heff2 : fr.eff m2 := heff1.step_memMutRange_gen hmut2
      (by rcases hh1.cell with ⟨bk, hb, _⟩; simp [hb]) (Or.inl (Or.inl rfl))
    obtain ⟨m3, hwr3, hh3, hmut3⟩ := hh2.writeField_some (fld := "val")
      (fd := ⟨"val", 2, .int .u16, 2, 2⟩) rfl rfl ⟨BitVec.ofNat 16 0, rfl⟩
    have heff3 : fr.eff m3 := heff2.step_memMutRange_gen hmut3
      (by rcases hh2.cell with ⟨bk, hb, _⟩; simp [hb]) (Or.inl (Or.inl rfl))
    have hmut_h : MemMutRange m m3 fr.hereBid 0 4 := by
      dsimp only at hmut1 hmut2 hmut3
      have h0i : (0 : Int64).toInt = 0 := rfl
      rw [h0i] at hmut1 hmut2 hmut3
      exact ((hmut1.widen (by omega) (by omega)).trans (hmut2.widen (by omega) (by omega))).trans
        (hmut3.widen (by omega) (by omega))
    have htp3 : Sem.readVal prog.tags m3 ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) :=
      (readVal_tpb_of_memMut_ne hmut_h hhere_ne_tp.symm).trans htp
    have hslot0_m3 : SlotValid prog.tags m3 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) 0 :=
      hslot0.of_memMut_ne hmut_h hhere_ne_tb.symm
    have htbl3 : ArraySlice prog.tags m3 ctx.tb ctx.toff codeCTy ctx.cap true := fr.arraySlice_tb heff3
    have hadd1 := evalPtrAdd_codeCTy_from (cfg := zlibPointerConfig) htbl3 (start := 0) (idx := 1) (by omega)
    obtain ⟨bs, m4, hrb, hbs_len, hwb, hmut_c1, hc1_op, hc1_bi, hc1_va⟩ :=
      code_copy_agg hh3 (op := BitVec.ofNat 8 64) (bits := BitVec.ofNat 8 1) (val := BitVec.ofNat 16 0)
        (by simp [FieldVals.set]) (by simp [FieldVals.set]) (by simp [FieldVals.set])
        htbl3 (show 1 < ctx.cap by omega)
    have heff4 : fr.eff m4 :=
      heff3.step_memMutRange_gen hmut_c1 (by rcases htbl3.blkProps with ⟨bk, hb, _⟩; simp [hb])
        (Or.inr (mem_mutRanges_tb (by omega) (by omega)))
    have htp4 : Sem.readVal prog.tags m4 ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) := by
      rcases (fr.typedCell_tpb heff3) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
      injection hpt with h1 h2; subst h1 h2
      have htpinB := inBounds_iff.mp htpin
      have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
      rw [hsz8] at htpinB
      have htb0 : 0 ≤ ctx.toff.toInt := (inBounds_iff.mp ctx.htb_inB).1
      rw [readVal_eq_of_memMutRange_disj_bytes hmut_c1 htpbk ctx.hdisj_tp_tb htpinB.1 htb0
        (by omega) (by omega) htpinB.1 (Nat.le_refl _) (by rw [hsz8]; exact Nat.le_refl _) htpinB.2]
      exact htp3
    have hslots4 : ∀ i < 2, SlotValid prog.tags m4 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) i := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rcases htbl3.blkProps with ⟨tbk, htbk, _, htin, _⟩
        rw [sizeofTy_codeCTy, Nat.mul_comm] at htin
        exact hslot0_m3.of_memMut_slot_ne htbk htin hmut_c1 (by omega) (by omega)
      · exact ⟨64, 1, 0, hc1_op, hc1_bi, hc1_va, by omega, by omega, by omega,
          codeSlotEntryValid_invalid (by omega) (by omega) (by simp)⟩
    have hfl_op : fieldLayout? prog.tags codeCTy "op" = some (0, .int .u8) :=
      hhereS.layoutOK.fieldLayoutSome ⟨"op", 0, .int .u8, 1, 1⟩ (by simp [codeCTySchema, codeSchema])
    have hfl_bi : fieldLayout? prog.tags codeCTy "bits" = some (1, .int .u8) :=
      hhereS.layoutOK.fieldLayoutSome ⟨"bits", 1, .int .u8, 1, 1⟩ (by simp [codeCTySchema, codeSchema])
    have hfl_va : fieldLayout? prog.tags codeCTy "val" = some (2, .int .u16) :=
      hhereS.layoutOK.fieldLayoutSome ⟨"val", 2, .int .u16, 2, 2⟩ (by simp [codeCTySchema, codeSchema])
    have hhh_blk1 : ∃ blk, m1.blocks fr.hereBid = some blk := by rcases hh1.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    have hhh_blk2 : ∃ blk, m2.blocks fr.hereBid = some blk := by rcases hh2.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    have hhh_blk3 : ∃ blk, m3.blocks fr.hereBid = some blk := by rcases hh3.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    have htb_blk3 : ∃ blk, m3.blocks ctx.tb = some blk := by rcases htbl3.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    have hpc64 : vcPureCast? (.int .u8) (.int .i32 (BitVec.ofInt IntKind.i32.bits 64)) =
        some (.int .u8 (BitVec.ofNat IntKind.u8.bits 64)) := rfl
    have hpc0 : vcPureCast? (.int .u16) (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) =
        some (.int .u16 (BitVec.ofNat IntKind.u16.bits 0)) := rfl
    have hcode_agg : isAggTy codeCTy = true := rfl
    have h0_1 : ((0 : Nat) : Int) + ((1 : Nat) : Int) = ((1 : Nat) : Int) := by decide
    rw [h0_1] at hadd1
    simp only [val_u8_ofNat_eq] at hwr1 hwr2
    simp only [val_u16_ofNat_eq] at hwr3
    unfold vcStmtGen
    -- 1. `here.op = (unsigned char)64;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
    simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_lit_mk,
      RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_op, isAggTy, CTy.unqual,
      Sem.ofIntCast, vcCast_int, hpc64, vcPureCast_u8_of_u8,
      vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, hhere_blk,
      List.not_mem_nil, false_implies, forall_const, true_and]
    rw [hwr1]; dsimp only
    -- 2. `here.bits = (unsigned char)(len - drop);`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
    simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk,
      vcExprR_var_mk, vcVarCont_some, hv_len, hv_drop,
      RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_bi, isAggTy, isScalarPlaceTy,
      CTy.unqual, CTy.decay, ne_eq, reduceCtorEq, not_false_eq_true,
      vcBinary_u32_sub_u32 (a := 1) (b := 0) (by omega) (by omega),
      vcCast_int, vcPureCast_u8_of_u32 (n := 1) (by omega), vcPureCast_u8_of_u8,
      vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, hhh_blk1,
      List.not_mem_nil, false_implies, forall_const, true_and]
    rw [hwr2]; dsimp only
    -- 3. `here.val = (unsigned short)0;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
    simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_lit_mk,
      RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_va, isAggTy, CTy.unqual,
      Sem.ofIntCast, vcCast_int, hpc0, vcPureCast_u16_of_u16,
      vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u16_eq, hhh_blk2,
      List.not_mem_nil, false_implies, forall_const, true_and]
    rw [hwr3]; dsimp only
    -- 4. `next[huff] = here;`
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_index_mk]
    simp only [vcExprL_index_mk, vcExprR_var_mk, vcVarCont_some, hv_next, hv_huff,
      vcExprAgg_var_mk,
      RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay, ne_eq, reduceCtorEq, not_false_eq_true,
      valAsInt_u32_bits 1 (by omega), hadd1, hcode_agg,
      vcReadAggPlace, sizeofTy_codeCTy, hhh_blk3, hrb,
      vcWriteAggPlace, htb_blk3, hbs_len, hwb,
      List.not_mem_nil, false_implies, forall_const, true_and]
    refine (congrArg (vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k · _)
      (exitBlock_table_noop _ _ _ rfl rfl rfl)).mpr ?_
    exact finish m4 heff4 htp4 hslots4
  · intro hhuff_z
    exact finish m heff htp (hhuff0 (by omega))

/-- Loop 8: `do { fill -= incr; next[(huff >> drop) + fill] = here; } while (fill != 0);` -/
theorem stage3_loop8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (fr : TableFrame ctx) (k : ContPost)
    {m : Mem} {rv0 : TableRegVals} {hereVals : FieldVals}
    {nextOff huff drop len curr op bits val : Nat}
    (hv_next : rv0.v_next = .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * nextOff)))
    (hv_huff : rv0.v_huff = .int .u32 (BitVec.ofNat IntKind.u32.bits huff))
    (hv_drop : rv0.v_drop = .int .u32 (BitVec.ofNat IntKind.u32.bits drop))
    (hv_incr : rv0.v_incr = .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ (len - drop))))
    (hv_curr : rv0.v_curr = .int .u32 (BitVec.ofNat IntKind.u32.bits curr))
    (hv_fill : rv0.v_fill = .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ curr)))
    (heff : fr.eff m)
    (hhere : StructAt prog.tags m fr.hereBid 0 codeCTySchema true hereVals)
    (hop : hereVals "op" = some (.int .u8 (BitVec.ofNat 8 op)))
    (hbits : hereVals "bits" = some (.int .u8 (BitVec.ofNat 8 bits)))
    (hval : hereVals "val" = some (.int .u16 (BitVec.ofNat 16 val)))
    (hd_le : len - drop ≤ curr) (hcurr15 : curr ≤ 15) (hdrop15 : drop ≤ 15)
    (hhuff_lt : huff < 2 ^ len) (hlen15 : len ≤ 15)
    (hroom : nextOff + 2 ^ curr ≤ ctx.cap)
    (hnext_lt : nextOff < 2 ^ 16) (hop_lt : op < 256) (hbits_lt : bits < 256) (hval_lt : val < 65536)
    (htp : Sem.readVal prog.tags m ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (hk_norm : ∀ m' : Mem,
      MemMutRange m m' ctx.tb
        (ctx.toff.toInt.toNat + 4 * nextOff) (ctx.toff.toInt.toNat + 4 * (nextOff + 2 ^ curr)) →
      (∀ q < 2 ^ (curr - (len - drop)),
        let idx := nextOff + ((huff >>> drop) + q * 2 ^ (len - drop))
        Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx)) (.int .u8) =
          some (.int .u8 (BitVec.ofNat 8 op)) ∧
        Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx + 1)) (.int .u8) =
          some (.int .u8 (BitVec.ofNat 8 bits)) ∧
        Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 val))) →
      (∀ idx root' used' isDist, idx < nextOff + 2 ^ curr →
        (∀ q < 2 ^ (curr - (len - drop)), idx ≠ nextOff + ((huff >>> drop) + q * 2 ^ (len - drop))) →
        SlotValid prog.tags m ctx.tb ctx.toff root' used' isDist idx →
        SlotValid prog.tags m' ctx.tb ctx.toff root' used' isDist idx) →
      k.normal ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { rv0 with v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits 0) },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m', os⟩) :
    vcStmtGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv0,
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
      (loop8Ann prog) := by
  have hpow_c_pos : 0 < 2 ^ curr := Nat.two_pow_pos curr
  have hpow_c_le : 2 ^ curr ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) hcurr15
  have hpow_d_le : 2 ^ (len - drop) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
  have hincr_pos : 0 < 2 ^ (len - drop) := Nat.two_pow_pos (len - drop)
  have hincr_dvd : 2 ^ (len - drop) ∣ 2 ^ curr := Nat.pow_dvd_pow 2 hd_le
  have hhuff_16 : huff < 2 ^ 16 := Nat.lt_of_lt_of_le hhuff_lt (Nat.pow_le_pow_right (by omega) (by omega))
  have hhd_lt : huff >>> drop < 2 ^ (len - drop) := by
    rw [Nat.shiftRight_eq_div_pow]
    by_cases hdl : drop ≤ len
    · have hpow : 2 ^ len = 2 ^ (len - drop) * 2 ^ drop := by rw [← Nat.pow_add]; congr 1; omega
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos drop)).mpr (by rw [← hpow]; exact hhuff_lt)
    · have hlt_d : 2 ^ len ≤ 2 ^ drop := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.div_eq_of_lt (by omega)]; exact Nat.two_pow_pos _
  have hhere_ne_tb : fr.hereBid ≠ ctx.tb := fun h => fr.not_stk_of_init_some ctx.htb_blk (h ▸ Or.inl rfl)
  have htbl0 := fr.arraySlice_tb heff
  have hrd_op0 : Sem.readVal prog.tags m fr.hereBid 0 (.int .u8) = some (.int .u8 (BitVec.ofNat 8 op)) := by
    simpa using hhere.readField (fld := "op") (fd := ⟨"op", 0, .int .u8, 1, 1⟩) rfl hop
  have hrd_bi0 : Sem.readVal prog.tags m fr.hereBid 1 (.int .u8) = some (.int .u8 (BitVec.ofNat 8 bits)) := by
    simpa using hhere.readField (fld := "bits") (fd := ⟨"bits", 1, .int .u8, 1, 1⟩) rfl hbits
  have hrd_va0 : Sem.readVal prog.tags m fr.hereBid 2 (.int .u16) = some (.int .u16 (BitVec.ofNat 16 val)) := by
    simpa using hhere.readField (fld := "val") (fd := ⟨"val", 2, .int .u16, 2, 2⟩) rfl hval
  dsimp only [loop8Ann, loop7BodyList, inflateTableBodyList, inftreesTU_fn_inflate_table,
    inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux, List.append, List.contains,
    List.elem, List.any, List.drop, List.headD]
  apply vcStmtGen_doWhileLoop_intro
  · -- Init `loop8Inv`
    refine ⟨⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.tb, ctx.wb,
      ctx.loff, ctx.tpo, ctx.bpo, ctx.toff, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid,
      rv0, nextOff, huff, drop, 2 ^ (len - drop), curr, 2 ^ curr, op, bits, val⟩,
      rfl, rfl, hv_next, hv_huff, hv_drop, hv_incr, hv_curr, hv_fill,
      hnext_lt, hhuff_16, hdrop15, hpow_d_le, hcurr15, hop_lt, hbits_lt, hval_lt,
      htp, hrd_op0, hrd_bi0, hrd_va0, rfl, rfl, ?_,
      hincr_pos, hincr_dvd, hincr_dvd, hpow_c_pos, Nat.le_refl _, ?_,
      MemMutRange.refl m ctx.tb _ _,
      fun _ h1 h2 => by dsimp only at h1 h2; omega, fun _ _ _ _ _ _ hs => hs⟩
    · cases rv0; dsimp only at hv_fill; subst hv_fill; rfl
    · simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hv_fill,
        BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show 2 ^ curr < 2 ^ 32 by omega)]
  · -- Step `loop8Inv`
    intro n s1 ⟨w, hs0r, hs0s, hwn, hwh, hwd, hwi, hwc, hwf,
      hwno_lt, hwh_lt, hwd_le, hwi_le, hwc_le, hwop_lt, hwbi_lt, hwva_lt,
      hwtp, hwop, hwbi, hwva, hos1, hst1, hr1,
      hi_pos, hi_dvd_c, hi_dvd_f, hf_pos, hf_le, hn_eq, hmut1, hwr_prev, hpres_prev⟩
    rcases s1 with ⟨r1, stk1, m1, os1⟩
    dsimp only at hs0r hs0s hwtp hwop hwbi hwva hos1 hst1 hr1 hmut1 hwr_prev hpres_prev
    simp only [val_u32_ofNat_eq] at hwh hwd hwi hwc hwf hr1
    subst os1 stk1 r1
    obtain ⟨htc_w, hcv_w, hlb_w, hloff_w, htpb_w, htpo_w, hbpb_w, hbpo_w, hwb_w, hwoff_w, hrv0_w⟩ :=
      mkTableRegs_inj hs0r.symm
    obtain ⟨hhere_w, _, _⟩ := mkTableStack_inj hs0s.symm
    rw [hrv0_w] at hwn hwh hwd hwi hwc hwf
    rw [htpb_w, htpo_w] at hwtp
    rw [hhere_w] at hwop hwbi hwva
    rw [htc_w, hcv_w, hlb_w, hloff_w, htpb_w, htpo_w, hbpb_w, hbpo_w, hwb_w, hwoff_w, hrv0_w]
    clear htc_w hcv_w hlb_w hloff_w htpb_w htpo_w hbpb_w hbpo_w hwb_w hwoff_w hrv0_w hhere_w
    have htb_toff : w.tb = ctx.tb ∧ w.toff = ctx.toff := by
      rw [htp] at hwtp; injection hwtp with hp; injection hp with h1 h2; exact ⟨h1.symm, h2.symm⟩
    rcases htb_toff with ⟨hwtb, hwtoff⟩
    have hno_eq : w.nextOff = nextOff := by
      rw [hv_next, hwtb, hwtoff] at hwn; injection hwn with _ ho
      have hinB := inBounds_iff.mp ctx.htb_inB
      have hszlt := ctx.tblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
      have htn : (BitVec.ofInt 64 (ctx.toff.toInt + 4 * (nextOff : Int))).toNat =
          (BitVec.ofInt 64 (ctx.toff.toInt + 4 * (w.nextOff : Int))).toNat :=
        congrArg (fun x : Int64 => x.toBitVec.toNat) ho
      simp only [BitVec.toNat_ofInt] at htn
      omega
    have hh_eq : w.huff = huff := by
      rw [hv_huff] at hwh; injection hwh with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show huff < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show w.huff < 2 ^ 32 by omega)] at htn; exact htn.symm
    have hd_eq : w.drop = drop := by
      rw [hv_drop] at hwd; injection hwd with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show drop < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show w.drop < 2 ^ 32 by omega)] at htn; exact htn.symm
    have hi_eq : w.incr = 2 ^ (len - drop) := by
      rw [hv_incr] at hwi; injection hwi with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show 2 ^ (len - drop) < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show w.incr < 2 ^ 32 by omega)] at htn; exact htn.symm
    have hc_eq : w.curr = curr := by
      rw [hv_curr] at hwc; injection hwc with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show curr < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show w.curr < 2 ^ 32 by omega)] at htn; exact htn.symm
    have hop_eq : w.op = op := by
      rw [hrd_op0] at hwop; injection hwop with hv; injection hv with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hop_lt, Nat.mod_eq_of_lt hwop_lt] at htn
      exact htn.symm
    have hbi_eq : w.bits = bits := by
      rw [hrd_bi0] at hwbi; injection hwbi with hv; injection hv with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits_lt, Nat.mod_eq_of_lt hwbi_lt] at htn
      exact htn.symm
    have hva_eq : w.val = val := by
      rw [hrd_va0] at hwva; injection hwva with hv; injection hv with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt, Nat.mod_eq_of_lt hwva_lt] at htn
      exact htn.symm
    rw [hi_eq] at hi_pos hi_dvd_f
    rw [hi_eq, hc_eq] at hi_dvd_c
    rw [hc_eq] at hf_le
    rw [hwtb, hwtoff, hno_eq, hc_eq] at hmut1
    rw [hwtb, hwtoff, hno_eq, hh_eq, hd_eq, hi_eq, hc_eq, hop_eq, hbi_eq, hva_eq] at hwr_prev
    rw [hwtb, hwtoff, hno_eq, hh_eq, hd_eq, hi_eq, hc_eq] at hpres_prev
    clear hwtb hwtoff hno_eq hh_eq hd_eq hi_eq hc_eq hop_eq hbi_eq hva_eq
    have hi_le_f : 2 ^ (len - drop) ≤ w.fill := Nat.le_of_dvd hf_pos hi_dvd_f
    let fill' := w.fill - 2 ^ (len - drop)
    have hfill'_dvd : 2 ^ (len - drop) ∣ fill' := by
      rcases hi_dvd_f with ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      have hk1 : 1 ≤ k := by cases k with | zero => simp at hk; omega | succ _ => omega
      dsimp only [fill']; rw [hk, Nat.mul_sub_left_distrib, Nat.mul_one]
    obtain ⟨q_cur, hq_cur⟩ := hfill'_dvd
    have hq_mul : q_cur * 2 ^ (len - drop) = fill' := by rw [Nat.mul_comm]; exact hq_cur.symm
    have hpow_split : 2 ^ curr = 2 ^ (curr - (len - drop)) * 2 ^ (len - drop) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hq_lt : q_cur < 2 ^ (curr - (len - drop)) := by
      have : q_cur * 2 ^ (len - drop) < 2 ^ (curr - (len - drop)) * 2 ^ (len - drop) := by
        rw [hq_mul, ← hpow_split]; dsimp only [fill']; omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hwb_b := write_idx_bounds (nextOff := nextOff) (hd := huff >>> drop)
      (len := len) (drop := drop) (curr := curr) (m := q_cur) (cap := ctx.cap) hd_le hhd_lt hq_lt hroom
    rw [hq_mul] at hwb_b
    let locIdx := (huff >>> drop) + fill'
    let wIdx := nextOff + locIdx
    have htoff_nonneg : 0 ≤ ctx.toff.toInt := (inBounds_iff.mp ctx.htb_inB).1
    have heff1 : fr.eff m1 :=
      heff.step_memMutRange_gen hmut1
        (by rcases htbl0.blkProps with ⟨bk, hb, _⟩; simp [hb])
        (Or.inr (mem_mutRanges_tb (by omega) (by omega)))
    have htbl1 : ArraySlice prog.tags m1 ctx.tb ctx.toff codeCTy ctx.cap true := fr.arraySlice_tb heff1
    have hhere1 : StructAt prog.tags m1 fr.hereBid 0 codeCTySchema true hereVals :=
      hhere.of_blocks_eq (hmut1.2.1 fr.hereBid hhere_ne_tb)
    have hadd_w := evalPtrAdd_codeCTy_from (cfg := zlibPointerConfig) htbl1
      (start := nextOff) (idx := locIdx) (by omega)
    dsimp only [locIdx, fill'] at hadd_w
    obtain ⟨bs, m2, hrb, hbs_len, hwb, hmut_w, hw_op, hw_bi, hw_va⟩ :=
      code_copy_agg hhere1 hop hbits hval htbl1 (show wIdx < ctx.cap by omega)
    have hloc_lt : locIdx < 2 ^ curr := hwb_b.1
    have hw_lo : nextOff ≤ wIdx := Nat.le_add_right nextOff locIdx
    have hw_hi : wIdx + 1 ≤ nextOff + 2 ^ curr := Nat.succ_le_of_lt (Nat.add_lt_add_left hloc_lt nextOff)
    have hmut_12 : MemMutRange m m2 ctx.tb
        (ctx.toff.toInt.toNat + 4 * nextOff) (ctx.toff.toInt.toNat + 4 * (nextOff + 2 ^ curr)) :=
      hmut1.trans (hmut_w.widen (by omega) (by omega))
    have hwb' : m1.writeBytes ctx.tb
        (Int64.ofInt (ctx.toff.toInt + 4 * ((nextOff : Int) + (((huff >>> drop) + (w.fill - 2 ^ (len - drop)) : Nat) : Int))))
        bs = some m2 := by
      rw [← Int.natCast_add]; exact hwb
    have hhh_blk1 : ∃ blk, m1.blocks fr.hereBid = some blk := by rcases hhere1.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    have htb_blk1 : ∃ blk, m1.blocks ctx.tb = some blk := by rcases htbl1.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    have hcode_agg : isAggTy codeCTy = true := rfl
    unfold vcStmtGen
    -- 1. `fill -= incr;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    simp only [vcExprR_var_mk, vcVarCont_some, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
      hv_incr,
      RegEnv.lookup, RegEnv.set, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
      List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
      Sem.assignOpToBin?, vcBinary_u32_sub_u32 hi_le_f (by omega),
      vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
    vc_bind
    -- 2. `next[(huff >> drop) + fill] = here;`
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_index_mk]
    simp only [vcExprL_index_mk, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_var_mk, vcVarCont_some,
      hv_next, hv_huff, hv_drop, vcExprAgg_var_mk,
      RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay, ne_eq, reduceCtorEq, not_false_eq_true,
      vcBinary_u32_shr_u32 (show huff < 2 ^ 32 by omega) (show drop < 32 by omega),
      vcBinary_u32_add_u32 (show (huff >>> drop) + (w.fill - 2 ^ (len - drop)) < 2 ^ 32 by omega),
      valAsInt_u32_bits ((huff >>> drop) + (w.fill - 2 ^ (len - drop))) (by omega), hadd_w, hcode_agg,
      vcReadAggPlace, sizeofTy_codeCTy, hhh_blk1, hrb,
      vcWriteAggPlace, htb_blk1, hbs_len, hwb',
      List.not_mem_nil, false_implies, forall_const, true_and]
    -- Block exit is no-op, then fold `mkTableRegs` back before `while (fill != 0)`
    rw [exitBlock_table_noop _ _ _ rfl rfl rfl]
    change vcExprR prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv)
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { rv0 with
          v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * nextOff)),
          v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huff),
          v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits drop),
          v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ (len - drop))),
          v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits fill') },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m2, os⟩
      [] [] _ _
    have hrv0_fold :
        { rv0 with
          v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * nextOff)),
          v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huff),
          v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits drop),
          v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ (len - drop))),
          v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits fill') } =
        { rv0 with v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits fill') } := by
      cases rv0; dsimp only at hv_next hv_huff hv_drop hv_incr
      subst hv_next hv_huff hv_drop hv_incr; rfl
    rw [hrv0_fold]
    -- Establish updated write & preservation properties for `m2`
    have hwr_next : ∀ q, fill' ≤ q * 2 ^ (len - drop) → q * 2 ^ (len - drop) < 2 ^ curr →
        let idx := nextOff + ((huff >>> drop) + q * 2 ^ (len - drop))
        Sem.readVal prog.tags m2 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx)) (.int .u8) =
          some (.int .u8 (BitVec.ofNat 8 op)) ∧
        Sem.readVal prog.tags m2 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx + 1)) (.int .u8) =
          some (.int .u8 (BitVec.ofNat 8 bits)) ∧
        Sem.readVal prog.tags m2 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 val)) := by
      intro q hq1 hq2
      by_cases hq_eq : q * 2 ^ (len - drop) = fill'
      · simp only [hq_eq]; exact ⟨hw_op, hw_bi, hw_va⟩
      · have hq_gt : w.fill ≤ q * 2 ^ (len - drop) := by
          have : q_cur < q := by
            by_contra hle; have hle' : q ≤ q_cur := by omega
            have := Nat.mul_le_mul_right (2 ^ (len - drop)) hle'
            omega
          have h1 : (q_cur + 1) * 2 ^ (len - drop) ≤ q * 2 ^ (len - drop) :=
            Nat.mul_le_mul_right _ this
          rw [Nat.add_mul, Nat.one_mul, hq_mul] at h1
          dsimp only [fill'] at h1; omega
        have hprev := hwr_prev q hq_gt hq2
        have hne_idx : nextOff + ((huff >>> drop) + q * 2 ^ (len - drop)) ≠ wIdx := by
          dsimp only [wIdx, locIdx]; omega
        rcases htbl1.blkProps with ⟨tbk, htbk, _, htin, _⟩
        rw [sizeofTy_codeCTy, Nat.mul_comm] at htin
        have hbin := inBounds_iff.mp htin
        have hszlt := tbk.sizeLt; rw [ptrDiffLimit_val] at hszlt
        have hidx_lt : nextOff + ((huff >>> drop) + q * 2 ^ (len - drop)) < ctx.cap := by
          have hq_lt' : q < 2 ^ (curr - (len - drop)) :=
            Nat.lt_of_mul_lt_mul_right (by rwa [← hpow_split])
          exact (write_idx_bounds hd_le hhd_lt hq_lt' hroom).2
        let idx := nextOff + ((huff >>> drop) + q * 2 ^ (len - drop))
        have h0 : (Int64.ofInt (ctx.toff.toInt + 4 * idx)).toInt = ctx.toff.toInt + 4 * idx :=
          int64_ofInt_toInt (by omega) (by omega)
        have h1 : (Int64.ofInt (ctx.toff.toInt + 4 * idx + 1)).toInt = ctx.toff.toInt + 4 * idx + 1 :=
          int64_ofInt_toInt (by omega) (by omega)
        have h2 : (Int64.ofInt (ctx.toff.toInt + 4 * idx + 2)).toInt = ctx.toff.toInt + 4 * idx + 2 :=
          int64_ofInt_toInt (by omega) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [readVal_eq_of_memMutRange_disj_u hmut_w htbk (by rw [h0]; omega)
            (by rw [h0]; simp only [IntKind.bytes, IntKind.bits]; omega)
            (by rw [h0]; simp only [IntKind.bytes, IntKind.bits]; omega)]; exact hprev.1
        · rw [readVal_eq_of_memMutRange_disj_u hmut_w htbk (by rw [h1]; omega)
            (by rw [h1]; simp only [IntKind.bytes, IntKind.bits]; omega)
            (by rw [h1]; simp only [IntKind.bytes, IntKind.bits]; omega)]; exact hprev.2.1
        · rw [readVal_eq_of_memMutRange_disj_u hmut_w htbk (by rw [h2]; omega)
            (by rw [h2]; simp only [IntKind.bytes, IntKind.bits]; omega)
            (by rw [h2]; simp only [IntKind.bytes, IntKind.bits]; omega)]; exact hprev.2.2
    have hpres_next : ∀ idx root' used' isDist, idx < nextOff + 2 ^ curr →
        (∀ q, fill' ≤ q * 2 ^ (len - drop) → q * 2 ^ (len - drop) < 2 ^ curr →
          idx ≠ nextOff + ((huff >>> drop) + q * 2 ^ (len - drop))) →
        SlotValid prog.tags m ctx.tb ctx.toff root' used' isDist idx →
        SlotValid prog.tags m2 ctx.tb ctx.toff root' used' isDist idx := by
      intro idx root' used' isDist hidx_lt hne hs0
      have hs1 : SlotValid prog.tags m1 ctx.tb ctx.toff root' used' isDist idx :=
        hpres_prev idx root' used' isDist hidx_lt (fun q hq1 hq2 => hne q (by omega) hq2) hs0
      have hne_w : idx ≠ wIdx := by
        have := hne q_cur (by rw [hq_mul]; exact Nat.le_refl _) (by rw [hq_mul]; dsimp only [fill']; omega)
        rw [hq_mul] at this; exact this
      rcases htbl1.blkProps with ⟨tbk, htbk, _, htin, _⟩
      rw [sizeofTy_codeCTy, Nat.mul_comm] at htin
      exact hs1.of_memMut_slot_ne htbk htin hmut_w (by omega) hne_w
    -- Condition `fill != 0`
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    simp only [vcExprR_lit_mk, vcVarCont_some, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay,
      List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
      Sem.ofIntCast, vcBinary_u32_ne_i32 (a := fill') (by omega) (b := 0) (by omega) (by omega)]
    vc_split
    · intro hfill'_nz
      have hmeas : regNat ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
            ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
            { rv0 with v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits fill') },
          mkTableStack fr.hereBid fr.countBid fr.offsBid, m2, os⟩ "fill" = fill' := by
        simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
          BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show fill' < 2 ^ 32 by omega)]
      refine ⟨by rw [hmeas]; dsimp only [fill']; omega, ?_⟩
      exact ⟨⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.tb, ctx.wb,
        ctx.loff, ctx.tpo, ctx.bpo, ctx.toff, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid,
        rv0, nextOff, huff, drop, 2 ^ (len - drop), curr, fill', op, bits, val⟩,
        rfl, rfl, hv_next, hv_huff, hv_drop, hv_incr, hv_curr, hv_fill,
        hnext_lt, hhuff_16, hdrop15, hpow_d_le, hcurr15, hop_lt, hbits_lt, hval_lt,
        htp, hrd_op0, hrd_bi0, hrd_va0, rfl, rfl, rfl,
        hincr_pos, hincr_dvd, ⟨q_cur, hq_cur⟩,
        (show 0 < fill' from Nat.pos_of_ne_zero (fun h0 => hfill'_nz (by rw [h0]; rfl))),
        by dsimp only [fill']; omega, hmeas,
        hmut_12, hwr_next, hpres_next⟩
    · intro hfill'_z
      have hf0 : fill' = 0 := by omega
      rw [hf0] at hwr_next hpres_next ⊢
      apply hk_norm m2 hmut_12
      · intro q hq
        exact hwr_next q (Nat.zero_le _) (by rw [hpow_split]; exact Nat.mul_lt_mul_of_pos_right hq hincr_pos)
      · intro idx root' used' isDist hidx_lt hne hs0
        exact hpres_next idx root' used' isDist hidx_lt
          (fun q _ hq2 => hne q (Nat.lt_of_mul_lt_mul_right (by rwa [← hpow_split]))) hs0

/-- Loop 9: `while (huff & incr) incr >>= 1;` -/
theorem stage3_loop9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (fr : TableFrame ctx) (k : ContPost)
    {m : Mem} {rv0 : TableRegVals} {huff len : Nat}
    (hv_huff : rv0.v_huff = .int .u32 (BitVec.ofNat IntKind.u32.bits huff))
    (hv_len : rv0.v_len = .int .u32 (BitVec.ofNat IntKind.u32.bits len))
    (hv_incr : rv0.v_incr = .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ (len - 1))))
    (hhuff_lt : huff < 2 ^ 16) (hlen1 : 1 ≤ len) (hlen15 : len ≤ 15)
    (hk_norm : k.normal ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
      ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
      { rv0 with v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits (incrLoop huff (len - 1))) },
     mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩) :
    vcStmtGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv0,
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
      (loop9Ann prog) := by
  have hpow_le : 2 ^ (len - 1) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) (by omega)
  have hlen_reg : regNat ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv0,
      mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩ "len" = len := by
    simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hv_len,
      BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show len < 2 ^ 32 by omega)]
  dsimp only [loop9Ann, loop7BodyList, inflateTableBodyList, inftreesTU_fn_inflate_table,
    inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux, List.append, List.contains,
    List.elem, List.any, List.drop, List.headD]
  apply vcStmtGen_whileLoop_intro
  · -- Init `loop9Inv`
    refine ⟨⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
      ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, rv0, huff, len - 1, 2 ^ (len - 1)⟩,
      rfl, hv_huff, hhuff_lt, rfl, rfl, rfl, ?_, ?_, Or.inl ⟨by dsimp only; omega, rfl, by dsimp only; rw [hlen_reg]⟩⟩
    · cases rv0; dsimp only at hv_incr; subst hv_incr; rfl
    · simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hv_incr,
        BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show 2 ^ (len - 1) < 2 ^ 32 by omega)]
  · -- Step `loop9Inv`
    intro n s1 ⟨w, hs0r, hwh, hwh_lt, hos1, hst1, hm1, hr1, hn_eq, hcase⟩
    rcases s1 with ⟨r1, stk1, m1, os1⟩
    dsimp only at hs0r hos1 hst1 hm1 hr1 hcase
    simp only [val_u32_ofNat_eq] at hwh hr1
    subst os1 stk1 m1 r1
    obtain ⟨htc_w, hcv_w, hlb_w, hloff_w, htpb_w, htpo_w, hbpb_w, hbpo_w, hwb_w, hwoff_w, hrv0_w⟩ :=
      mkTableRegs_inj hs0r.symm
    rw [hrv0_w] at hwh
    rw [htc_w, hcv_w, hlb_w, hloff_w, htpb_w, htpo_w, hbpb_w, hbpo_w, hwb_w, hwoff_w, hrv0_w]
    clear htc_w hcv_w hlb_w hloff_w htpb_w htpo_w hbpb_w hbpo_w hwb_w hwoff_w hrv0_w
    have hh_eq : w.huff = huff := by
      rw [hv_huff] at hwh; injection hwh with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show huff < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show w.huff < 2 ^ 32 by omega)] at htn; exact htn.symm
    rw [hh_eq, hlen_reg] at hcase
    have hinc_lt : w.incrVal < 2 ^ 32 := by
      rcases hcase with ⟨he14, hinc_eq, _⟩ | ⟨hinc_eq, _⟩
      · have := Nat.pow_le_pow_right (n := 2) (by omega) he14; omega
      · omega
    -- Condition `huff & incr`
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    simp only [vcExprR_var_mk, vcVarCont_some, hv_huff,
      RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay,
      List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
      vcBinary_u32_bitAnd_u32 (show huff < 2 ^ 32 by omega) hinc_lt]
    vc_split
    · intro hand_nz
      have hand_ne : huff &&& w.incrVal ≠ 0 := fun h0 => hand_nz (by rw [h0]; rfl)
      -- Body `incr >>= 1;`
      rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
      simp only [vcExprR_lit_mk, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
        RegEnv.lookup, mkTableRegs_set_incr, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        CTy.isConst, List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
        Sem.ofIntCast, Sem.assignOpToBin?, vcBinary_u32_shr_i32_one hinc_lt,
        vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
      vc_bind
      rcases hcase with ⟨he14, hinc_eq, hloop_eq⟩ | ⟨hinc_eq, _⟩
      · rw [hinc_eq] at hand_ne hn_eq ⊢
        have htb : huff.testBit w.e = true := (testBit_iff_and_two_pow_ne_zero huff w.e).mpr hand_ne
        have hmeas : regNat ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
              ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
              { rv0 with
                v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huff),
                v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ w.e / 2)) },
            mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩ "incr" = 2 ^ w.e / 2 := by
          simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
            decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
            BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show 2 ^ w.e / 2 < 2 ^ 32 by omega)]
        have hpow_pos : 0 < 2 ^ w.e := Nat.two_pow_pos w.e
        refine ⟨by rw [hmeas]; omega, ?_⟩
        cases he : w.e with
        | zero =>
          rw [he] at hloop_eq htb hmeas
          have h0 : 2 ^ 0 / 2 = 0 := rfl
          have hinc0 : incrLoop huff (len - 1) = 0 := by rw [← hloop_eq]; simp [incrLoop, htb]
          exact ⟨⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
            ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, rv0, huff, 0, 0⟩,
            rfl, hv_huff, hhuff_lt, rfl, rfl, rfl,
            by cases rv0; dsimp only at hv_huff; subst hv_huff; rfl,
            by dsimp only; rw [hmeas, h0],
            Or.inr ⟨rfl, by dsimp only; rw [hlen_reg]; exact hinc0⟩⟩
        | succ e' =>
          rw [he] at hloop_eq htb hmeas
          have hdiv : 2 ^ (e' + 1) / 2 = 2 ^ e' := by rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
          have hinc' : incrLoop huff e' = incrLoop huff (len - 1) := by
            rw [← hloop_eq]; simp [incrLoop, htb]
          exact ⟨⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
            ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, rv0, huff, e', 2 ^ e'⟩,
            rfl, hv_huff, hhuff_lt, rfl, rfl, rfl,
            by cases rv0; dsimp only at hv_huff; subst hv_huff; rw [hdiv]; rfl,
            by dsimp only; rw [hmeas, hdiv],
            Or.inl ⟨by dsimp only; omega, rfl, by dsimp only; rw [hlen_reg]; exact hinc'⟩⟩
      · rw [hinc_eq] at hand_ne; simp at hand_ne
    · intro hand_z
      have hand_eq0 : huff &&& w.incrVal = 0 := by
        have hbv0 : BitVec.ofNat IntKind.u32.bits (huff &&& w.incrVal) = 0 := Classical.not_not.mp hand_z
        have htn := congrArg BitVec.toNat hbv0
        simp only [BitVec.toNat_ofNat, IntKind.bits,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left (show huff < 2 ^ 32 by omega))] at htn
        exact htn
      have hfinal : w.incrVal = incrLoop huff (len - 1) := by
        rcases hcase with ⟨_, hinc_eq, hloop_eq⟩ | ⟨hinc_eq, hloop_eq⟩
        · rw [hinc_eq] at hand_eq0 ⊢
          have htb : huff.testBit w.e = false := by
            cases h : huff.testBit w.e with
            | false => rfl
            | true => exact False.elim ((testBit_iff_and_two_pow_ne_zero huff w.e).mp h hand_eq0)
          rw [← hloop_eq]
          cases he : w.e with
          | zero => rw [he] at htb; simp [incrLoop, htb]
          | succ e' => rw [he] at htb; simp [incrLoop, htb]
        · exact hinc_eq.trans hloop_eq.symm
      rw [hfinal]
      cases rv0; dsimp only at hv_huff; subst hv_huff; exact hk_norm


end Stage3

end Zlib.Proof.InftreesStage3
