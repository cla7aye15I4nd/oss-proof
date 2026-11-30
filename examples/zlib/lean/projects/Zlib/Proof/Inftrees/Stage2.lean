import Zlib.Proof.Inftrees.Table

/-!
# `inflate_table` VCGen Stages 0–2 (`Zlib.Proof.InftreesStage2`)

Proves:
- Section 1 — Shared C99 `applyBinary` and `SlotValid` disjoint-write helpers (reused by Stage 3).
- Section 2 — Stage 0 (`stage0_vc`, statements `[0..27]`): declarations, stack allocations,
  Loop 0 (`count[0..15] = 0`), Loop 1 (`count[lens[sym]]++`), `root = *bits`, Loop 2 (`max`).
- Section 3 — Stage 1 (`stage1_vc`, statements `[28..34]`): `if (root > max)`, `if (max == 0)`
  empty-table return, Loop 3 (`min`), `if (root < min)`, `left = 1`, Loop 4 (Kraft validation),
  incomplete-code check.
- Section 4 — Stage 2 (`stage2_vc`, statements `[35..48]`): `offs[1] = 0`, Loop 5 (`offs`),
  Loop 6 (`work` counting sort), `switch (type)`, setup (`huff..mask`), initial `ENOUGH_*` guard.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inftrees Zlib.Proof.Math.Inftrees

section InftreesArithHelpers

theorem applyBinary_u16_ne_zero {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {v : Nat} (hv : v < 2 ^ 16) :
    Sem.applyBinary cfg tags m .ne
      (.int .u16 (BitVec.ofNat 16 v)) (.int .u16)
      (.int .i32 (BitVec.ofInt 32 0)) (.int .i32) =
    some (.int .i32 (if decide (v ≠ 0) then 1 else 0), .int .i32) := by
  unfold Sem.applyBinary Sem.evalIntBinary Sem.cmpOrd
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    valAsInt_u16 v hv, valAsInt_i32 0 (by omega) (by omega), bind, Option.bind, pure, Pure.pure]
  change some (Val.int .i32 (if decide (((BitVec.ofInt 32 (v : Int)).toInt != (BitVec.ofInt 32 0).toInt) = true) = true then 1 else 0), CTy.int .i32) = _
  have hbmod : (v : Int).bmod (2 ^ 32) = (v : Int) := int_bmod_pow32 (by omega) (by omega)
  simp only [BitVec.toInt_ofInt, hbmod]
  by_cases hz : v = 0 <;> simp [hz]

theorem applyBinary_u16_add_one {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {v : Nat} (hv : v < 2 ^ 16) :
    Sem.applyBinary cfg tags m .add
      (.int .u16 (BitVec.ofNat 16 v)) (.int .u16)
      (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
    some (.int .i32 (BitVec.ofInt 32 ((v : Int) + 1)), .int .i32) := by
  unfold Sem.applyBinary Sem.evalIntBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    valAsInt_u16 v hv, valAsInt_i32 1 (by omega) (by omega), bind, pure, Pure.pure]
  change Option.bind (Sem.ofIntExact .i32 ((BitVec.ofInt 32 (v : Int)).toInt + (BitVec.ofInt 32 1).toInt))
      (fun __do_lift => some (__do_lift, CTy.int .i32)) = _
  have h1 : (1 : Int).bmod (2 ^ 32) = 1 := by decide
  have hv_bmod : (v : Int).bmod (2 ^ 32) = (v : Int) := int_bmod_pow32 (by omega) (by omega)
  have hrg : IntKind.i32.inRange ((v : Int) + 1) = true := by
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal
    dsimp only [IntKind.signed, IntKind.bits]; simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [BitVec.toInt_ofInt, h1, hv_bmod, Sem.ofIntExact, IntKind.signed, IntKind.bits, hrg,
    Option.bind, ↓reduceIte]

theorem applyBinary_u16_sub_one {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {v : Nat} (h1 : 1 ≤ v) (hv : v < 2 ^ 16) :
    Sem.applyBinary cfg tags m .add
      (.int .u16 (BitVec.ofNat 16 v)) (.int .u16)
      (.int .i32 (BitVec.ofInt 32 (-1))) (.int .i32) =
    some (.int .i32 (BitVec.ofInt 32 ((v - 1 : Nat) : Int)), .int .i32) := by
  unfold Sem.applyBinary Sem.evalIntBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    valAsInt_u16 v hv, valAsInt_i32 (-1) (by omega) (by omega), bind, Option.bind, pure, Pure.pure]
  rw [show IntKind.u16.usualArith .i32 = .i32 from rfl]
  have hm1 : (-1 : Int).bmod (2 ^ 32) = -1 := by decide
  have hv_bmod : (v : Int).bmod (2 ^ 32) = (v : Int) := int_bmod_pow32 (by omega) (by omega)
  have hsub : (v : Int) + (-1 : Int) = ((v - 1 : Nat) : Int) := by omega
  have hrg : IntKind.i32.inRange ((v - 1 : Nat) : Int) = true := by
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal
    dsimp only [IntKind.signed, IntKind.bits]; simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [IntKind.signed, IntKind.bits, BitVec.toInt_ofInt,
    hm1, hv_bmod, hsub, Sem.ofIntExact, hrg, ↓reduceIte]

theorem applyBinary_u16_add_u16 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    Sem.applyBinary cfg tags m .add
      (.int .u16 (BitVec.ofNat 16 a)) (.int .u16)
      (.int .u16 (BitVec.ofNat 16 b)) (.int .u16) =
    some (.int .i32 (BitVec.ofInt 32 ((a + b : Nat) : Int)), .int .i32) := by
  unfold Sem.applyBinary Sem.evalIntBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    valAsInt_u16 a ha, valAsInt_u16 b hb, bind, pure, Pure.pure]
  change Option.bind (Sem.ofIntExact .i32 ((BitVec.ofInt 32 (a : Int)).toInt + (BitVec.ofInt 32 (b : Int)).toInt))
      (fun __do_lift => some (__do_lift, CTy.int .i32)) = _
  have ha_b : (a : Int).bmod (2 ^ 32) = (a : Int) := int_bmod_pow32 (by omega) (by omega)
  have hb_b : (b : Int).bmod (2 ^ 32) = (b : Int) := int_bmod_pow32 (by omega) (by omega)
  have hsum : (a : Int) + (b : Int) = ((a + b : Nat) : Int) := by omega
  have hrg : IntKind.i32.inRange ((a + b : Nat) : Int) = true := by
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal
    dsimp only [IntKind.signed, IntKind.bits]; simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [BitVec.toInt_ofInt, ha_b, hb_b, hsum, Sem.ofIntExact, IntKind.signed, IntKind.bits, hrg,
    Option.bind, ↓reduceIte]

theorem applyBinary_i32_shl1 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {z : Int} (h0 : 0 ≤ z) (hhi : 2 * z < 2 ^ 31) :
    Sem.applyBinary cfg tags m .shl
      (.int .i32 (BitVec.ofInt 32 z)) (.int .i32)
      (.int .i32 (BitVec.ofInt 32 1)) (.int .i32) =
    some (.int .i32 (BitVec.ofInt 32 (2 * z)), .int .i32) := by
  unfold Sem.applyBinary Sem.evalIntBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    valAsInt_i32 z (by omega) (by omega), valAsInt_i32 1 (by omega) (by omega),
    promote_i32, bind, Option.bind, pure, Pure.pure]
  dsimp only [IntKind.signed, IntKind.bits, Sem.ofIntExact]
  have h1lt : (1 : Int) < ((32 : Nat) : Int) := by omega
  have h1ge : (0 : Int) ≤ 1 := by omega
  have hmul : z * (2 ^ (1 : Int).toNat : Int) = 2 * z := by change z * 2 = 2 * z; omega
  have hrg : IntKind.i32.inRange (2 * z) = true := by
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal
    dsimp only [IntKind.signed, IntKind.bits]; simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hshl : (BinOp.shl == BinOp.shl) = true := rfl
  simp only [h0, h1ge, h1lt, hshl, decide_true, Bool.and_self, guard_true, hmul, hrg, ↓reduceIte]

theorem applyBinary_i32_sub_u16 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {z : Int} {c : Nat} (hlo : -(2 ^ 30 : Int) ≤ z) (hhi : z < 2 ^ 30) (hc : c < 2 ^ 16) :
    Sem.applyBinary cfg tags m .sub
      (.int .i32 (BitVec.ofInt 32 z)) (.int .i32)
      (.int .u16 (BitVec.ofNat 16 c)) (.int .u16) =
    some (.int .i32 (BitVec.ofInt 32 (z - (c : Int))), .int .i32) := by
  unfold Sem.applyBinary Sem.evalIntBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    valAsInt_i32 z (by omega) (by omega), valAsInt_u16 c hc, bind, pure, Pure.pure]
  change Option.bind (Sem.ofIntExact .i32 ((BitVec.ofInt 32 z).toInt - (BitVec.ofInt 32 (c : Int)).toInt))
      (fun __do_lift => some (__do_lift, CTy.int .i32)) = _
  have hz_b : z.bmod (2 ^ 32) = z := int_bmod_pow32 (by omega) (by omega)
  have hc_b : (c : Int).bmod (2 ^ 32) = (c : Int) := int_bmod_pow32 (by omega) (by omega)
  have hrg : IntKind.i32.inRange (z - (c : Int)) = true := by
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal
    dsimp only [IntKind.signed, IntKind.bits]; simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [BitVec.toInt_ofInt, hz_b, hc_b, Sem.ofIntExact, IntKind.signed, IntKind.bits, hrg,
    Option.bind, ↓reduceIte]

theorem applyBinary_u32_shl_one {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {k : Nat} (hk : k < 32) :
    Sem.applyBinary cfg tags m .shl
      (.int .u32 (BitVec.ofInt 32 1)) (.int .u32)
      (.int .u32 (BitVec.ofNat 32 k)) (.int .u32) =
    some (.int .u32 (BitVec.ofNat 32 (2 ^ k)), .int .u32) := by
  unfold Sem.applyBinary Sem.evalIntBinary
  have h1 : Sem.valAsInt? (.int .u32 (BitVec.ofInt 32 1)) = some (.u32, 1) := by
    unfold Sem.valAsInt?; decide
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    h1, valAsInt_u32 k (by omega), promote_u32, bind, Option.bind, pure, Pure.pure]
  dsimp only [IntKind.signed, IntKind.bits]
  have hk_lt : (k : Int) < ((32 : Nat) : Int) := by omega
  have hk_ge : (0 : Int) ≤ (k : Int) := by omega
  have hshl : (BinOp.shl == BinOp.shl) = true := rfl
  have hbv : (BitVec.ofInt 32 1) <<< k = BitVec.ofNat 32 (2 ^ k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have h1m : ((1 : Int) % ((2 ^ 32 : Nat) : Int)).toNat = 1 := by decide
    rw [h1m, Nat.shiftLeft_eq, Nat.one_mul]
  simp only [hk_ge, hk_lt, hshl, decide_true, Bool.and_self, guard_true, Int.toNat_natCast,
    Bool.false_eq_true, ↓reduceIte]
  exact congrArg (fun x : BitVec 32 => some (Val.int .u32 x, CTy.int .u32)) hbv

theorem applyBinary_i32_shl_one {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {k : Nat} (hk : k ≤ 30) :
    Sem.applyBinary cfg tags m .shl
      (.int .i32 (BitVec.ofInt 32 1)) (.int .i32)
      (.int .u32 (BitVec.ofNat 32 k)) (.int .u32) =
    some (.int .i32 (BitVec.ofInt 32 ((2 ^ k : Nat) : Int)), .int .i32) := by
  unfold Sem.applyBinary Sem.evalIntBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    valAsInt_i32 1 (by omega) (by omega), valAsInt_u32 k (by omega), promote_i32,
    bind, Option.bind, pure, Pure.pure]
  dsimp only [IntKind.signed, IntKind.bits, Sem.ofIntExact]
  have hk_lt : (k : Int) < ((32 : Nat) : Int) := by omega
  have hk_ge : (0 : Int) ≤ (k : Int) := by omega
  have h1ge : (0 : Int) ≤ 1 := by omega
  have hshl : (BinOp.shl == BinOp.shl) = true := rfl
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hrg : IntKind.i32.inRange ((2 ^ k : Nat) : Int) = true := by
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal
    dsimp only [IntKind.signed, IntKind.bits]
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    have hlo : (0 : Int) ≤ ((2 ^ k : Nat) : Int) := Int.natCast_nonneg _
    have hhi : ((2 ^ k : Nat) : Int) ≤ ((2 ^ 30 : Nat) : Int) := Int.ofNat_le.mpr hpow
    exact ⟨by omega, by omega⟩
  have hmul : (1 : Int) * (2 ^ k : Int) = ((2 ^ k : Nat) : Int) := by simp
  simp only [h1ge, hk_ge, hk_lt, hshl, decide_true, Bool.and_self, guard_true, Int.toNat_natCast,
    hmul, hrg, ↓reduceIte]

theorem applyBinary_u32_shr {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 32) :
    Sem.applyBinary cfg tags m .shr
      (.int .u32 (BitVec.ofNat 32 a)) (.int .u32)
      (.int .u32 (BitVec.ofNat 32 b)) (.int .u32) =
    some (.int .u32 (BitVec.ofNat 32 (a >>> b)), .int .u32) := by
  unfold Sem.applyBinary Sem.evalIntBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    valAsInt_u32 a ha, valAsInt_u32 b (by omega), promote_u32, bind, Option.bind, pure, Pure.pure]
  dsimp only [IntKind.signed, IntKind.bits]
  have hb_lt : (b : Int) < ((32 : Nat) : Int) := by omega
  have hb_ge : (0 : Int) ≤ (b : Int) := by omega
  have hshr : (BinOp.shr == BinOp.shl) = false := rfl
  have hbv : (BitVec.ofInt 32 (a : Int)) >>> b = BitVec.ofNat 32 (a >>> b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have ha_mod : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
    have hlt : a >>> b < 2 ^ 32 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self a _) ha
    rw [ha_mod, Nat.mod_eq_of_lt hlt]
  simp only [hb_ge, hb_lt, hshr, decide_true, Bool.and_self, guard_true, Int.toNat_natCast,
    Bool.false_eq_true, ↓reduceIte]
  exact congrArg (fun x : BitVec 32 => some (Val.int .u32 x, CTy.int .u32)) hbv

theorem applyBinary_u32_shr_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 32) :
    Sem.applyBinary cfg tags m .shr
      (.int .u32 (BitVec.ofNat 32 a)) (.int .u32)
      (.int .i32 (BitVec.ofInt 32 b)) (.int .i32) =
    some (.int .u32 (BitVec.ofNat 32 (a >>> b)), .int .u32) := by
  unfold Sem.applyBinary Sem.evalIntBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    valAsInt_u32 a ha, valAsInt_i32 b (by omega) (by omega), promote_u32,
    bind, Option.bind, pure, Pure.pure]
  dsimp only [IntKind.signed, IntKind.bits]
  have hb_lt : (b : Int) < ((32 : Nat) : Int) := by omega
  have hb_ge : (0 : Int) ≤ (b : Int) := by omega
  have hshr : (BinOp.shr == BinOp.shl) = false := rfl
  have hbv : (BitVec.ofInt 32 (a : Int)) >>> b = BitVec.ofNat 32 (a >>> b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have ha_mod : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
    have hlt : a >>> b < 2 ^ 32 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self a _) ha
    rw [ha_mod, Nat.mod_eq_of_lt hlt]
  simp only [hb_ge, hb_lt, hshr, decide_true, Bool.and_self, guard_true, Int.toNat_natCast,
    Bool.false_eq_true, ↓reduceIte]
  exact congrArg (fun x : BitVec 32 => some (Val.int .u32 x, CTy.int .u32)) hbv

theorem applyBinary_u32_and {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    Sem.applyBinary cfg tags m .bitAnd
      (.int .u32 (BitVec.ofNat 32 a)) (.int .u32)
      (.int .u32 (BitVec.ofNat 32 b)) (.int .u32) =
    some (.int .u32 (BitVec.ofNat 32 (a &&& b)), .int .u32) := by
  unfold Sem.applyBinary Sem.evalIntBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    valAsInt_u32 a ha, valAsInt_u32 b hb, bind, Option.bind, pure, Pure.pure]
  have hbv : BitVec.ofInt 32 (a : Int) &&& BitVec.ofInt 32 (b : Int) = BitVec.ofNat 32 (a &&& b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have ha_m : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
    have hb_m : ((b : Int) % ((2 ^ 32 : Nat) : Int)).toNat = b := by omega
    have hand_lt : a &&& b < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha
    rw [ha_m, hb_m, Nat.mod_eq_of_lt hand_lt]
  exact congrArg (fun x : BitVec 32 => some (Val.int .u32 x, CTy.int .u32)) hbv

theorem applyBinary_u32_sub {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 32) :
    Sem.applyBinary cfg tags m .sub
      (.int .u32 (BitVec.ofNat 32 a)) (.int .u32)
      (.int .u32 (BitVec.ofNat 32 b)) (.int .u32) =
    some (.int .u32 (BitVec.ofNat 32 (a - b)), .int .u32) := by
  unfold Sem.applyBinary Sem.evalIntBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    valAsInt_u32 a ha, valAsInt_u32 b (by omega), bind, Option.bind, pure, Pure.pure]
  change some (Val.int .u32 (BitVec.ofInt 32 (((BitVec.ofInt 32 (a : Int)).toNat : Int) - ((BitVec.ofInt 32 (b : Int)).toNat : Int))), CTy.int .u32) = _
  have hbv : BitVec.ofInt 32 ((a : Int) - (b : Int)) = BitVec.ofNat 32 (a - b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
  have ha_m : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
  have hb_m : ((b : Int) % ((2 ^ 32 : Nat) : Int)).toNat = b := by omega
  simp only [BitVec.toNat_ofInt, ha_m, hb_m]
  exact congrArg (fun x : BitVec 32 => some (Val.int .u32 x, CTy.int .u32)) hbv

theorem applyBinary_u32_sub_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 32) (hb : b < 2 ^ 31) :
    Sem.applyBinary cfg tags m .sub
      (.int .u32 (BitVec.ofNat 32 a)) (.int .u32)
      (.int .i32 (BitVec.ofInt 32 b)) (.int .i32) =
    some (.int .u32 (BitVec.ofNat 32 (a - b)), .int .u32) := by
  unfold Sem.applyBinary Sem.evalIntBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    valAsInt_u32 a ha, valAsInt_i32 b (by omega) (by omega), bind, Option.bind, pure, Pure.pure]
  change some (Val.int .u32 (BitVec.ofInt 32 (((BitVec.ofInt 32 (a : Int)).toNat : Int) - ((BitVec.ofInt 32 (b : Int)).toNat : Int))), CTy.int .u32) = _
  have hbv : BitVec.ofInt 32 ((a : Int) - (b : Int)) = BitVec.ofNat 32 (a - b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
  have ha_m : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
  have hb_m : ((b : Int) % ((2 ^ 32 : Nat) : Int)).toNat = b := by omega
  simp only [BitVec.toNat_ofInt, ha_m, hb_m]
  exact congrArg (fun x : BitVec 32 => some (Val.int .u32 x, CTy.int .u32)) hbv

theorem applyBinary_u32_add {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : Nat} (hab : a + b < 2 ^ 32) :
    Sem.applyBinary cfg tags m .add
      (.int .u32 (BitVec.ofNat 32 a)) (.int .u32)
      (.int .u32 (BitVec.ofNat 32 b)) (.int .u32) =
    some (.int .u32 (BitVec.ofNat 32 (a + b)), .int .u32) := by
  unfold Sem.applyBinary Sem.evalIntBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    valAsInt_u32 a (by omega), valAsInt_u32 b (by omega), bind, Option.bind, pure, Pure.pure]
  change some (Val.int .u32 (BitVec.ofInt 32 (((BitVec.ofInt 32 (a : Int)).toNat : Int) + ((BitVec.ofInt 32 (b : Int)).toNat : Int))), CTy.int .u32) = _
  have hbv : BitVec.ofInt 32 ((a : Int) + (b : Int)) = BitVec.ofNat 32 (a + b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
  have ha_m : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
  have hb_m : ((b : Int) % ((2 ^ 32 : Nat) : Int)).toNat = b := by omega
  simp only [BitVec.toNat_ofInt, ha_m, hb_m]
  exact congrArg (fun x : BitVec 32 => some (Val.int .u32 x, CTy.int .u32)) hbv

theorem applyBinary_u16_add_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    Sem.applyBinary cfg tags m .add
      (.int .u16 (BitVec.ofNat 16 a)) (.int .u16)
      (.int .u32 (BitVec.ofInt 32 b)) (.int .u32) =
    some (.int .u32 (BitVec.ofNat 32 (a + b)), .int .u32) := by
  have hb_eq : BitVec.ofInt 32 (b : Int) = BitVec.ofNat 32 b := rfl
  rw [hb_eq]
  unfold Sem.applyBinary Sem.evalIntBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    valAsInt_u16 a ha, valAsInt_u32 b (by omega), bind, Option.bind, pure, Pure.pure]
  change some (Val.int .u32 (BitVec.ofInt 32 (((BitVec.ofInt 32 (a : Int)).toNat : Int) + ((BitVec.ofInt 32 (b : Int)).toNat : Int))), CTy.int .u32) = _
  have hbv : BitVec.ofInt 32 ((a : Int) + (b : Int)) = BitVec.ofNat 32 (a + b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
  have ha_m : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
  have hb_m : ((b : Int) % ((2 ^ 32 : Nat) : Int)).toNat = b := by omega
  simp only [BitVec.toNat_ofInt, ha_m, hb_m]
  exact congrArg (fun x : BitVec 32 => some (Val.int .u32 x, CTy.int .u32)) hbv

theorem applyBinary_u16_sub_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 16) :
    Sem.applyBinary cfg tags m .sub
      (.int .u16 (BitVec.ofNat 16 a)) (.int .u16)
      (.int .u32 (BitVec.ofNat 32 b)) (.int .u32) =
    some (.int .u32 (BitVec.ofNat 32 (a - b)), .int .u32) := by
  unfold Sem.applyBinary Sem.evalIntBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    valAsInt_u16 a ha, valAsInt_u32 b (by omega), bind, Option.bind, pure, Pure.pure]
  change some (Val.int .u32 (BitVec.ofInt 32 (((BitVec.ofInt 32 (a : Int)).toNat : Int) - ((BitVec.ofInt 32 (b : Int)).toNat : Int))), CTy.int .u32) = _
  have hbv : BitVec.ofInt 32 ((a : Int) - (b : Int)) = BitVec.ofNat 32 (a - b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
  have ha_m : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
  have hb_m : ((b : Int) % ((2 ^ 32 : Nat) : Int)).toNat = b := by omega
  simp only [BitVec.toNat_ofInt, ha_m, hb_m]
  exact congrArg (fun x : BitVec 32 => some (Val.int .u32 x, CTy.int .u32)) hbv

theorem applyBinary_u16_ge_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 32) :
    Sem.applyBinary cfg tags m .ge
      (.int .u16 (BitVec.ofNat 16 a)) (.int .u16)
      (.int .u32 (BitVec.ofNat 32 b)) (.int .u32) =
    some (.int .i32 (if decide (a ≥ b) then 1 else 0), .int .i32) := by
  unfold Sem.applyBinary Sem.evalIntBinary Sem.cmpOrd
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    valAsInt_u16 a ha, valAsInt_u32 b hb, bind, Option.bind, pure, Pure.pure]
  change some (Val.int .i32 (if decide ((((BitVec.ofInt 32 (a : Int)).toNat : Int) ≥ ((BitVec.ofInt 32 (b : Int)).toNat : Int))) = true then 1 else 0), CTy.int .i32) = _
  have ha_m : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
  have hb_m : ((b : Int) % ((2 ^ 32 : Nat) : Int)).toNat = b := by omega
  simp only [BitVec.toNat_ofInt, ha_m, hb_m]
  by_cases h : a ≥ b <;> simp [h]

theorem applyBinary_u32_eq_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a : BitVec 32} {b : Nat} (hb : b < 2 ^ 31) :
    Sem.applyBinary cfg tags m .eq
      (.int .u32 a) codetypeTy
      (.int .i32 (BitVec.ofInt 32 b)) (.int .i32) =
    some (.int .i32 (if decide (a.toNat = b) then 1 else 0), .int .i32) := by
  have ha : Sem.valAsInt? (.int .u32 a) = some (.u32, (a.toNat : Int)) := by
    unfold Sem.valAsInt?; dsimp only [IntKind.signed]; rfl
  unfold Sem.applyBinary Sem.evalIntBinary Sem.cmpOrd
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    ha, valAsInt_i32 b (by omega) (by omega), bind, Option.bind, pure, Pure.pure]
  change some (Val.int .i32 (if decide ((((BitVec.ofInt 32 (a.toNat : Int)).toNat : Int) == ((BitVec.ofInt 32 (b : Int)).toNat : Int)) = true) = true then 1 else 0), CTy.int .i32) = _
  have ha_lt : a.toNat < 2 ^ 32 := BitVec.isLt a
  have ha_m : ((a.toNat : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a.toNat := by omega
  have hb_m : ((b : Int) % ((2 ^ 32 : Nat) : Int)).toNat = b := by omega
  simp only [BitVec.toNat_ofInt, ha_m, hb_m]
  by_cases h : a.toNat = b <;> simp [h, Int.ofNat_inj, IntKind.bits]

theorem applyBinary_u32_gt_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 31) :
    Sem.applyBinary cfg tags m .gt
      (.int .u32 (BitVec.ofNat 32 a)) (.int .u32)
      (.int .i32 (BitVec.ofInt 32 b)) (.int .i32) =
    some (.int .i32 (if decide (a > b) then 1 else 0), .int .i32) := by
  unfold Sem.applyBinary Sem.evalIntBinary Sem.cmpOrd
  simp only [CTy.isPtr, CTy.unqual, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    valAsInt_u32 a ha, valAsInt_i32 b (by omega) (by omega), bind, Option.bind, pure, Pure.pure]
  change some (Val.int .i32 (if decide ((((BitVec.ofInt 32 (a : Int)).toNat : Int) > ((BitVec.ofInt 32 (b : Int)).toNat : Int))) = true then 1 else 0), CTy.int .i32) = _
  have ha_m : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
  have hb_m : ((b : Int) % ((2 ^ 32 : Nat) : Int)).toNat = b := by omega
  simp only [BitVec.toNat_ofInt, ha_m, hb_m]
  by_cases h : a > b <;> simp [h]

theorem SlotValid.of_memMut_disj_bytes {tags : TypeEnv} {m1 m2 : Mem}
    {tb b2 : BlockId} {toff off2 : Int64} {tblk : Block} {cap len2 lo hi idx root used : Nat}
    {isDist : Bool}
    (htb : m1.blocks tb = some tblk) (hin : Mem.inBounds tblk toff (4 * cap) = true)
    (hmut : MemMutRange m1 m2 b2 lo hi)
    (hdisj : DisjointByteRanges b2 off2 len2 tb toff (4 * cap))
    (h0_2 : 0 ≤ off2.toInt) (hlo : off2.toInt.toNat ≤ lo) (hhi : hi ≤ off2.toInt.toNat + len2)
    (hidx : idx < cap) (h : SlotValid tags m1 tb toff root used isDist idx) :
    SlotValid tags m2 tb toff root used isDist idx := by
  have hdisj' : DisjointByteRanges tb toff (4 * cap) b2 off2 len2 := by
    rcases hdisj with hne | h1 | h2
    · exact Or.inl hne.symm
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)
  have hbin := inBounds_iff.mp hin
  have hszlt := tblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have h0 : (Int64.ofInt (toff.toInt + 4 * idx)).toInt = toff.toInt + 4 * idx :=
    int64_ofInt_toInt (by omega) (by omega)
  have h1 : (Int64.ofInt (toff.toInt + 4 * idx + 1)).toInt = toff.toInt + 4 * idx + 1 :=
    int64_ofInt_toInt (by omega) (by omega)
  have h2 : (Int64.ofInt (toff.toInt + 4 * idx + 2)).toInt = toff.toInt + 4 * idx + 2 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hsz1 : sizeofTy tags (.int .u8) = 1 := by rw [sizeofTy_int]; rfl
  have hsz2 : sizeofTy tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  rcases h with ⟨op, bits, val, r0, r1, r2, b0, b1, b2', hv⟩
  refine ⟨op, bits, val, ?_, ?_, ?_, b0, b1, b2', hv⟩
  · rw [readVal_eq_of_memMutRange_disj_bytes hmut htb hdisj' hbin.1 h0_2 hlo hhi
      (by rw [h0]; omega) (by rw [h0]; omega) (by rw [h0, hsz1]; omega) hbin.2]; exact r0
  · rw [readVal_eq_of_memMutRange_disj_bytes hmut htb hdisj' hbin.1 h0_2 hlo hhi
      (by rw [h1]; omega) (by rw [h1]; omega) (by rw [h1, hsz1]; omega) hbin.2]; exact r1
  · rw [readVal_eq_of_memMutRange_disj_bytes hmut htb hdisj' hbin.1 h0_2 hlo hhi
      (by rw [h2]; omega) (by rw [h2]; omega) (by rw [h2, hsz2]; omega) hbin.2]; exact r2

theorem fnStatics_lookup_enum_none {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (ctx : TableCtx prog gEnv m0 os0 m_init os)
    {name : String} (hne1 : name ≠ "dext") (hne2 : name ≠ "dbase")
    (hne3 : name ≠ "lext") (hne4 : name ≠ "lbase") (hng : name ∉ allGlobalVarNames) :
    (prog.fnStatics "inflate_table" ++ prog.globalEnv).lookup name = none := by
  rw [ctx.hfnst, ctx.h.globalEnv_eq]
  simp only [List.cons_append, List.nil_append, List.lookup, string_beq_eq_decide,
    hne1, hne2, hne3, hne4, decide_false]
  exact ctx.h.base.gEnv_lookup_none name hng

end InftreesArithHelpers

private theorem val_u32_ofNat_eq (n : Nat) :
    Val.int .u32 (BitVec.ofNat 32 n) = Val.int .u32 (BitVec.ofNat IntKind.u32.bits n) := rfl

private theorem val_i32_ofInt_eq (z : Int) :
    Val.int .i32 (BitVec.ofInt 32 z) = Val.int .i32 (BitVec.ofInt IntKind.i32.bits z) := rfl

private theorem val_u32_ofInt_eq (z : Int) :
    Val.int .u32 (BitVec.ofInt 32 z) = Val.int .u32 (BitVec.ofInt IntKind.u32.bits z) := rfl

private theorem val_u32_ne_undef (v : BitVec 32) : Val.int .u32 v ≠ Val.undef := fun h => by cases h

private theorem valScalarTyped_int_eq (k : IntKind) (bv : BitVec k.bits) :
    ValScalarTyped (.int k) (.int k bv) = True := by
  simp [ValScalarTyped, CTy.unqual]

private theorem valScalarTyped_ptr_eq (ty : CTy) (b : BlockId) (o : Int64) :
    ValScalarTyped (.ptr ty) (.ptr b o) = True := by
  simp [ValScalarTyped, CTy.unqual]

private theorem valScalarTyped_null_eq (ty : CTy) :
    ValScalarTyped (.ptr ty) .null = True := by
  simp [ValScalarTyped, CTy.unqual]

private theorem valScalarTyped_u8_eq (bv : BitVec 8) :
    ValScalarTyped (.int .u8) (.int .u8 bv) = True :=
  eq_true ⟨bv, rfl⟩

private theorem valScalarTyped_u16_eq (bv : BitVec 16) :
    ValScalarTyped (.int .u16) (.int .u16 bv) = True :=
  eq_true ⟨bv, rfl⟩

private theorem valScalarTyped_u32_eq (bv : BitVec 32) :
    ValScalarTyped (.int .u32) (.int .u32 bv) = True :=
  eq_true ⟨bv, rfl⟩

theorem valAsInt_u32_bits (n : Nat) (hn : n < 2 ^ 32) :
    Sem.valAsInt? (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) = some (.u32, (n : Int)) :=
  valAsInt_u32 n hn

theorem vcPureCast_u16_of_i32 {n : Nat} (hn : n < 2 ^ 16) :
    vcPureCast? (.int .u16) (.int .i32 (BitVec.ofInt IntKind.i32.bits (n : Int))) =
      some (.int .u16 (BitVec.ofNat 16 n)) := by
  unfold vcPureCast? valIntNum
  have hbmod : (n : Int).bmod (2 ^ 32) = (n : Int) := int_bmod_pow32 (by omega) (by omega)
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits, BitVec.toInt_ofInt, hbmod]
  rfl

theorem vcPureCast_u16_of_u32 {n : Nat} (hn : n < 2 ^ 16) :
    vcPureCast? (.int .u16) (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) =
      some (.int .u16 (BitVec.ofNat IntKind.u16.bits n)) := by
  unfold vcPureCast? valIntNum
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]
  rfl

theorem vcPureCast_u16_of_u16 (bv : BitVec IntKind.u16.bits) :
    vcPureCast? (.int .u16) (.int .u16 bv) = some (.int .u16 bv) := by
  unfold vcPureCast? valIntNum Sem.ofIntCast
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits]
  congr 2; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  exact Nat.mod_eq_of_lt (BitVec.isLt bv)

theorem vcPureCast_u32_of_u32 (bv : BitVec IntKind.u32.bits) :
    vcPureCast? (.int .u32) (.int .u32 bv) = some (.int .u32 bv) := by
  unfold vcPureCast? valIntNum Sem.ofIntCast
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.signed, IntKind.bits]
  congr 2; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  exact Nat.mod_eq_of_lt (BitVec.isLt bv)

theorem vcPureCast_ptr (to : CTy) (b : BlockId) (off : Int64) :
    vcPureCast? to.ptr (.ptr b off) = some (.ptr b off) := by
  unfold vcPureCast?; rfl

theorem bv16_ofInt_i32_bits_toInt {n : Nat} (hn : n < 2 ^ 16) :
    BitVec.ofInt IntKind.u16.bits (BitVec.ofInt IntKind.i32.bits (n : Int)).toInt = BitVec.ofNat 16 n :=
  bv16_ofInt_i32_toInt hn

theorem bv32_bits_add_one {n : Nat} (hn : n + 1 < 2 ^ 32) :
    BitVec.ofNat IntKind.u32.bits n + BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
      BitVec.ofNat IntKind.u32.bits (n + 1) := by
  have h1 : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := by decide
  rw [h1]; exact bv32_ofNat_add_one hn

theorem bv32_bits_add_neg_one {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 32) :
    BitVec.ofNat IntKind.u32.bits n + BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt =
      BitVec.ofNat IntKind.u32.bits (n - 1) := by
  have hm1 : (BitVec.ofInt IntKind.i32.bits (-1)).toInt = -1 := by decide
  rw [hm1]; exact bv32_ofNat_sub_one h1 hn

theorem vcBinary_u16_ne_zero {cfg tags m} {v : Nat} (hv : v < 2 ^ 16) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ne (.int .u16 (BitVec.ofNat 16 v)) (.int .u16)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) (.int .i32) K ↔
    K (.int .i32 (if decide (v ≠ 0) then 1 else 0)) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.cmpOrd]
  rw [show IntKind.u16.usualArith .i32 = .i32 from rfl]
  have h0 : (BitVec.ofInt 32 0).toInt = 0 := by decide
  have hbv : (BitVec.ofInt 32 (v : Int)).toInt = (v : Int) := by
    rw [BitVec.toInt_ofInt]; exact int_bmod_pow32 (by omega) (by omega)
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    true_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, h0]
  rw [hbv]
  by_cases h : v = 0 <;> simp [h]

theorem vcBinary_u32_add_i32_one {cfg tags m} {a : Nat} (ha : a + 1 < 2 ^ 32) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) (.int .u32)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) K ↔
    K (.int .u32 (BitVec.ofNat IntKind.u32.bits (a + 1))) (.int .u32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
  have hbv : BitVec.ofInt 32 (a : Int) + BitVec.ofInt 32 1 = BitVec.ofNat 32 (a + 1) := by
    apply BitVec.eq_of_toNat_eq; simp
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte,
    Bool.false_eq_true, false_implies, true_and,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega), h1]
  change K (.int .u32 (BitVec.ofInt 32 (a : Int) + BitVec.ofInt 32 1)) (.int .u32) ↔
    K (.int .u32 (BitVec.ofNat 32 (a + 1))) (.int .u32)
  rw [hbv]

theorem vcBinary_u16_add_u16 {cfg tags m} {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .u16 (BitVec.ofNat 16 a)) (.int .u16)
      (.int .u16 (BitVec.ofNat 16 b)) (.int .u16) K ↔
    K (.int .i32 (BitVec.ofInt IntKind.i32.bits ((a + b : Nat) : Int))) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
  rw [show IntKind.u16.usualArith .u16 = .i32 from rfl]
  have hba : (BitVec.ofInt 32 (a : Int)).toInt = (a : Int) := by
    rw [BitVec.toInt_ofInt]; exact int_bmod_pow32 (by omega) (by omega)
  have hbb : (BitVec.ofInt 32 (b : Int)).toInt = (b : Int) := by
    rw [BitVec.toInt_ofInt]; exact int_bmod_pow32 (by omega) (by omega)
  have hrg : IntKind.i32.inRange ((a : Int) + (b : Int)) = true := by
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal
    dsimp only [IntKind.signed, IntKind.bits]; simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hbv : BitVec.ofInt 32 (a : Int) + BitVec.ofInt 32 (b : Int) = BitVec.ofInt 32 ((a + b : Nat) : Int) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    hba, hbb, hrg, true_implies, true_and]
  change K (.int .i32 (BitVec.ofInt 32 (a : Int) + BitVec.ofInt 32 (b : Int))) (.int .i32) ↔
    K (.int .i32 (BitVec.ofInt 32 ((a + b : Nat) : Int))) (.int .i32)
  rw [hbv]

theorem vcBinary_u16_add_one {cfg tags m} {v : Nat} (hv : v < 2 ^ 16) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .u16 (BitVec.ofNat 16 v)) (.int .u16)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) K ↔
    K (.int .i32 (BitVec.ofInt IntKind.i32.bits ((v : Int) + 1))) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
  rw [show IntKind.u16.usualArith .i32 = .i32 from rfl]
  have hbv : (BitVec.ofInt 32 (v : Int)).toInt = (v : Int) := by
    rw [BitVec.toInt_ofInt]; exact int_bmod_pow32 (by omega) (by omega)
  have h1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
  have hrg : IntKind.i32.inRange ((v : Int) + 1) = true := by
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal
    dsimp only [IntKind.signed, IntKind.bits]; simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hadd : BitVec.ofInt 32 (v : Int) + BitVec.ofInt 32 1 = BitVec.ofInt 32 ((v : Int) + 1) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, hbv, h1, hrg, true_implies, true_and]
  change K (.int .i32 (BitVec.ofInt 32 (v : Int) + BitVec.ofInt 32 1)) (.int .i32) ↔
    K (.int .i32 (BitVec.ofInt 32 ((v : Int) + 1))) (.int .i32)
  rw [hadd]

theorem vcBinary_u32_shl_one {cfg tags m} {k : Nat} (hk : k < 32) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .shl (.int .u32 (BitVec.ofInt IntKind.u32.bits 1)) (.int .u32)
      (.int .u32 (BitVec.ofNat IntKind.u32.bits k)) (.int .u32) K ↔
    K (.int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ k))) (.int .u32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
  rw [show IntKind.u32.promote = .u32 from rfl]
  have h1 : (BitVec.ofInt 32 1).toNat = 1 := by decide
  have hk_lt : k < 2 ^ 32 := Nat.lt_trans hk (by decide)
  have hpow : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hk
  have hlt32 : (k : Int) < ((32 : Nat) : Int) := by omega
  have hge0 : (0 : Int) ≤ (k : Int) := by omega
  have hsh : BitVec.ofInt 32 1 <<< k = BitVec.ofNat 32 (2 ^ k) := by
    apply BitVec.eq_of_toNat_eq
    have h1m : ((1 : Int) % ((2 ^ 32 : Nat) : Int)).toNat = 1 := by decide
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
      Nat.shiftLeft_eq, h1m, Nat.one_mul, Nat.mod_eq_of_lt hpow]
  simp only [IntKind.signed, IntKind.bits,
    Bool.false_eq_true, ↓reduceIte,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt, h1, Int.toNat_natCast, hge0, hlt32, true_and]
  change K (.int .u32 (BitVec.ofInt 32 1 <<< k)) (.int .u32) ↔
    K (.int .u32 (BitVec.ofNat 32 (2 ^ k))) (.int .u32)
  rw [hsh]

theorem vcBinary_u32_sub_i32_one {cfg tags m} {a : Nat} (h1 : 1 ≤ a) (ha : a < 2 ^ 32)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) (.int .u32)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) K ↔
    K (.int .u32 (BitVec.ofNat IntKind.u32.bits (a - 1))) (.int .u32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  have h1i : (BitVec.ofInt 32 1).toInt = 1 := by decide
  have hsub : BitVec.ofInt 32 (a : Int) - BitVec.ofInt 32 1 = BitVec.ofNat 32 (a - 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have h1m : (1 : Int) % ((2 ^ 32 : Nat) : Int) = 1 := by decide
    have ham : ((a : Int) % ((2 ^ 32 : Nat) : Int)).toNat = a := by omega
    rw [h1m, ham]; omega
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte,
    Bool.false_eq_true, false_implies, true_and,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, h1i]
  change K (.int .u32 (BitVec.ofInt 32 (a : Int) - BitVec.ofInt 32 1)) (.int .u32) ↔
    K (.int .u32 (BitVec.ofNat 32 (a - 1))) (.int .u32)
  rw [hsub]

theorem vcBinary_u32_eq_i32 {cfg tags m} {a : BitVec 32} {b : Int}
    (hb0 : 0 ≤ b) (hb : b < 2 ^ 31) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .eq (.int .u32 a) (.int .u32)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits b)) (.int .i32) K ↔
    K (.int .i32 (if decide ((a.toNat : Int) = b) then 1 else 0)) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.cmpOrd]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  have hbi : (BitVec.ofInt 32 b).toInt = b := by
    rw [BitVec.toInt_ofInt]; exact int_bmod_pow32 (by omega) (by omega)
  have ha_lt : a.toNat < 2 ^ 32 := BitVec.isLt a
  have hmod_a : ((a.toNat : Int) % (4294967296 : Int)).toNat = a.toNat := by omega
  have hmod_b : (b % (4294967296 : Int)).toNat = b.toNat := by omega
  have hb_nat : (b.toNat : Int) = b := Int.toNat_of_nonneg hb0
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    true_and, hbi, BitVec.toNat_ofInt]
  change K (.int .i32 (if decide ((((a.toNat : Int) % (4294967296 : Int)).toNat : Int) =
        ((b % (4294967296 : Int)).toNat : Int)) then 1 else 0)) (.int .i32) ↔ _
  rw [hmod_a, hmod_b, hb_nat]
  exact Iff.rfl

theorem vcBinary_u32_gt_i32 {cfg tags m} {a : Nat} {b : Int}
    (ha : a < 2 ^ 32) (hb0 : 0 ≤ b) (hb : b < 2 ^ 31) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .gt (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) (.int .u32)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits b)) (.int .i32) K ↔
    K (.int .i32 (if decide ((a : Int) > b) then 1 else 0)) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.cmpOrd]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  have hbi : (BitVec.ofInt 32 b).toInt = b := by
    rw [BitVec.toInt_ofInt]; exact int_bmod_pow32 (by omega) (by omega)
  have hmod_a : ((a : Int) % (4294967296 : Int)).toNat = a := by omega
  have hmod_b : (b % (4294967296 : Int)).toNat = b.toNat := by omega
  have hb_nat : (b.toNat : Int) = b := Int.toNat_of_nonneg hb0
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    true_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, hbi, BitVec.toNat_ofInt]
  change K (.int .i32 (if decide ((((a : Int) % (4294967296 : Int)).toNat : Int) >
        ((b % (4294967296 : Int)).toNat : Int)) then 1 else 0)) (.int .i32) ↔ _
  rw [hmod_a, hmod_b, hb_nat]
  exact Iff.rfl

theorem vcBranch_i32_one {A B : Prop} : vcBranch (.int .i32 1) A B ↔ A := by
  rw [vcBranch_int]; simp [IntKind.bits]

theorem vcBranch_i32_zero {A B : Prop} : vcBranch (.int .i32 0) A B ↔ B := by
  rw [vcBranch_int]; simp [IntKind.bits]

theorem vcPureCast_i32_of_i32 (bv : BitVec IntKind.i32.bits) :
    vcPureCast? (.int .i32) (.int .i32 bv) = some (.int .i32 bv) := by
  unfold vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
    IntKind.bits, Sem.ofIntCast]
  congr 2; apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt]
  have hval : valIntNum .i32 bv = bv.toInt := rfl
  rw [hval]
  have h1 : -(2 ^ 31 : Int) ≤ bv.toInt := BitVec.le_toInt bv
  have h2 : bv.toInt < 2 ^ 31 := BitVec.toInt_lt
  exact int_bmod_pow32 h1 h2

theorem vcUnBody_neg_one :
    vcUnBody .neg .i32 (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 1))
      (BitVec.ofInt IntKind.i32.bits 1 == 0) =
    (True, .int .i32 (BitVec.ofInt IntKind.i32.bits (-1)), .int .i32) := by
  unfold vcUnBody valIntNum
  have hr : IntKind.i32.inRange (-1) = true := by decide
  have h1 : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := by decide
  simp only [IntKind.signed, ↓reduceIte, h1, hr, true_implies]

theorem vcBinary_i32_shl_one {cfg tags m} {z : Int} (h0 : 0 ≤ z) (hhi : 2 * z < 2 ^ 31)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .shl (.int .i32 (BitVec.ofInt IntKind.i32.bits z)) (.int .i32)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) K ↔
    K (.int .i32 (BitVec.ofInt IntKind.i32.bits (2 * z))) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
  rw [show IntKind.i32.promote = .i32 from rfl]
  have hzb : (BitVec.ofInt 32 z).toInt = z := by rw [BitVec.toInt_ofInt]; exact int_bmod_pow32 (by omega) (by omega)
  have h1b : (BitVec.ofInt 32 1).toInt = 1 := by decide
  have hrg : IntKind.i32.inRange (2 * z) = true := by
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal
    dsimp only [IntKind.signed, IntKind.bits]; simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hmul : z * (2 ^ (1 : Int).toNat : Int) = 2 * z := by change z * 2 = 2 * z; omega
  have h1ge : (0 : Int) ≤ 1 := by omega
  have h1lt : (1 : Int) < ((32 : Nat) : Int) := by omega
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte,
    hzb, h1b, h0, h1ge, h1lt, hmul, hrg, true_and]

theorem vcBinary_i32_sub_u16 {cfg tags m} {z : Int} {c : Nat}
    (hlo : -(2 ^ 30 : Int) ≤ z) (hhi : z < 2 ^ 30) (hc : c < 2 ^ 16)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub (.int .i32 (BitVec.ofInt IntKind.i32.bits z)) (.int .i32)
      (.int .u16 (BitVec.ofNat IntKind.u16.bits c)) (.int .u16) K ↔
    K (.int .i32 (BitVec.ofInt IntKind.i32.bits (z - (c : Int)))) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
  rw [show IntKind.i32.usualArith .u16 = .i32 from rfl]
  have hzb : (BitVec.ofInt 32 z).toInt = z := by rw [BitVec.toInt_ofInt]; exact int_bmod_pow32 (by omega) (by omega)
  have hcb : (BitVec.ofInt 32 (c : Int)).toInt = (c : Int) := by
    rw [BitVec.toInt_ofInt]; exact int_bmod_pow32 (by omega) (by omega)
  have hrg : IntKind.i32.inRange (z - (c : Int)) = true := by
    unfold IntKind.inRange IntKind.minVal IntKind.maxVal
    dsimp only [IntKind.signed, IntKind.bits]; simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hbv : BitVec.ofInt 32 z - BitVec.ofInt 32 (c : Int) = BitVec.ofInt 32 (z - (c : Int)) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt,
      int_bmod_pow32 (z := z) (by omega) (by omega),
      int_bmod_pow32 (z := (c : Int)) (by omega) (by omega)]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, hzb, hcb, hrg, true_and, true_implies]
  change K (.int .i32 (BitVec.ofInt 32 z - BitVec.ofInt 32 (c : Int))) (.int .i32) ↔
    K (.int .i32 (BitVec.ofInt 32 (z - (c : Int)))) (.int .i32)
  rw [hbv]

theorem vcBinary_i32_lt_zero {cfg tags m} {z : Int}
    (hlo : -(2 ^ 31 : Int) ≤ z) (hhi : z < 2 ^ 31) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .lt (.int .i32 (BitVec.ofInt IntKind.i32.bits z)) (.int .i32)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) (.int .i32) K ↔
    K (.int .i32 (if decide (z < 0) then 1 else 0)) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.cmpOrd]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  have hzb : (BitVec.ofInt 32 z).toInt = z := by rw [BitVec.toInt_ofInt]; exact int_bmod_pow32 hlo hhi
  have h0b : (BitVec.ofInt 32 0).toInt = 0 := by decide
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, hzb, h0b, true_and]

theorem vcBinary_i32_gt_zero {cfg tags m} {z : Int}
    (hlo : -(2 ^ 31 : Int) ≤ z) (hhi : z < 2 ^ 31) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .gt (.int .i32 (BitVec.ofInt IntKind.i32.bits z)) (.int .i32)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) (.int .i32) K ↔
    K (.int .i32 (if decide (z > 0) then 1 else 0)) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.cmpOrd]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  have hzb : (BitVec.ofInt 32 z).toInt = z := by rw [BitVec.toInt_ofInt]; exact int_bmod_pow32 hlo hhi
  have h0b : (BitVec.ofInt 32 0).toInt = 0 := by decide
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, hzb, h0b, true_and]

theorem vcBinary_u32_ne_i32 {cfg tags m} {a : Nat} {b : Int}
    (ha : a < 2 ^ 32) (hb0 : 0 ≤ b) (hb : b < 2 ^ 31) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ne (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) (.int .u32)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits b)) (.int .i32) K ↔
    K (.int .i32 (if decide ((a : Int) ≠ b) then 1 else 0)) (.int .i32) := by
  dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.cmpOrd]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  have hbi : (BitVec.ofInt 32 b).toInt = b := by
    rw [BitVec.toInt_ofInt]; exact int_bmod_pow32 (by omega) (by omega)
  have hmod_a : ((a : Int) % (4294967296 : Int)).toNat = a := by omega
  have hmod_b : (b % (4294967296 : Int)).toNat = b.toNat := by omega
  have hb_nat : (b.toNat : Int) = b := Int.toNat_of_nonneg hb0
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true,
    true_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, hbi, BitVec.toNat_ofInt]
  change K (.int .i32 (if decide ((((a : Int) % (4294967296 : Int)).toNat : Int) ≠
        ((b % (4294967296 : Int)).toNat : Int)) then 1 else 0)) (.int .i32) ↔ _
  rw [hmod_a, hmod_b, hb_nat]
  exact Iff.rfl

private theorem evalPtrAdd_u16_one {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {count : Nat} {reqRW : Bool}
    (ha : ArraySlice tags m b off (.int .u16) count reqRW) (hle : 1 ≤ count) :
    Sem.evalPtrAdd cfg tags m (.ptr b off) (.int .u16)
      (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt
       else ((BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) =
      some (.ptr b (Int64.ofInt (off.toInt + 2 * (1 : Nat)))) := by
  have h1 : (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt
      else ((BitVec.ofInt IntKind.i32.bits 1).toNat : Int)) = ((1 : Nat) : Int) := by decide
  rw [h1]; exact evalPtrAdd_u16 ha hle

private theorem bv32_ite_decide_ne_zero (P : Prop) [Decidable P] :
    ((if decide P = true then (1 : BitVec IntKind.i32.bits) else 0) ≠ 0) ↔ P := by
  by_cases h : P <;> simp [h, IntKind.bits]

private theorem bv32_ite_decide_eq_zero (P : Prop) [Decidable P] :
    ((if decide P = true then (1 : BitVec IntKind.i32.bits) else 0) = 0) ↔ ¬ P := by
  by_cases h : P <;> simp [h, IntKind.bits]

/-- Surgical single-expression step helper: peels ONLY a head `AnnStmt.expr` (never touching
subsequent statements or branches inside `vcBranch`), unfolds `mkTableRegs`, normalizes `BitVec 32`
to `BitVec IntKind.u32.bits` (WITHOUT unfolding `IntKind.bits`!), and evaluates pure register
expressions cleanly to `vcBranch` / `vcBindVal` in two fast passes. -/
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

/-! ## Section 2 — Stage 0: Declarations, `count[0..15]`, `root = *bits`, `max` (`[0..27]`) -/

section Stage0

private theorem stackSlotExt_refl (m : Mem) : StackSlotExt [] m m where
  next_le := Nat.le_refl _
  abs_clean := fun _ h => by cases h
  agree := fun _ _ => rfl
  lt_next := fun _ h => by cases h
  is_stack := fun _ h => by cases h

private theorem stackSlotExt_allocAt_cons {bs : List BlockId} {m_clean m : Mem}
    (hslot : StackSlotExt bs m_clean m)
    {bid : BlockId} (hle : m.nextBlock ≤ bid)
    (sz al : Nat) (perm : Perm) (base : UInt64) (init : Nat → MemByte)
    (hsz : sz < ptrDiffLimit) (hal : 0 < al) (hba : base.toNat % al = 0) :
    StackSlotExt (bid :: bs) m_clean (allocAt m bid hle sz al perm .stack base init hsz hal hba) where
  next_le := by
    have hnb : (allocAt m bid hle sz al perm .stack base init hsz hal hba).nextBlock = bid + 1 := allocAt_nextBlock ..
    rw [hnb]; exact Nat.le_trans hslot.next_le (Nat.le_trans hle (Nat.le_succ _))
  abs_clean := fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact m_clean.fresh b (Nat.le_trans hslot.next_le hle)
    · exact hslot.abs_clean b hb'
  agree := fun b hb => by
    have hne : b ≠ bid := fun heq => hb (heq ▸ List.mem_cons_self ..)
    have hnb : b ∉ bs := fun h => hb (List.mem_cons_of_mem _ h)
    exact (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hne).trans (hslot.agree b hnb)
  lt_next := fun b hb => by
    have hnb : (allocAt m bid hle sz al perm .stack base init hsz hal hba).nextBlock = bid + 1 := allocAt_nextBlock ..
    rw [hnb]
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact Nat.lt_succ_self _
    · exact Nat.lt_trans (hslot.lt_next b hb') (Nat.lt_succ_of_le hle)
  is_stack := fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨_, allocAt_blocks_eq .., rfl⟩
    · have hne : b ≠ bid := Nat.ne_of_lt (Nat.lt_of_lt_of_le (hslot.lt_next b hb') hle)
      obtain ⟨blk, hbk, hkd⟩ := hslot.is_stack b hb'
      exact ⟨blk, (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hne).trans hbk, hkd⟩

def Stage0Post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (s : SymState) : Prop :=
  ∃ (fr : TableFrame ctx) (mx : Nat),
    s.os = os ∧
    s.stack = mkTableStack fr.hereBid fr.countBid fr.offsBid ∧
    s.regs = mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
      ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
      { v_len := .int .u32 (BitVec.ofNat 32 16),
        v_sym := .int .u32 ctx.codesVal,
        v_max := .int .u32 (BitVec.ofNat 32 mx),
        v_root := .int .u32 (BitVec.ofNat 32 ctx.root0) } ∧
    fr.eff s.mem ∧
    mx ≤ 15 ∧
    (mx = 0 ∨ (1 ≤ mx ∧ 0 < cnt ctx.f ctx.codesVal.toNat mx)) ∧
    (∀ l, mx < l → l ≤ 15 → cnt ctx.f ctx.codesVal.toNat l = 0) ∧
    (∀ l ≤ 15, readU16At prog.tags s.mem fr.countBid 0 l (cnt ctx.f ctx.codesVal.toNat l)) ∧
    StructAt prog.tags s.mem fr.hereBid 0 codeCTySchema true FieldVals.empty ∧
    Sem.readVal prog.tags s.mem ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) ∧
    Sem.readVal prog.tags s.mem ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0))

theorem stage0_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (k : ContPost) (hk_norm : ∀ s', Stage0Post ctx s' → k.normal s') :
    let args := [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
      .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
      (fnEntryState inftreesTU_fn_inflate_table m_init os args)
      ((inflateTableBodyList prog).take 28) := by
  intro args
  have hcodesB := ctx.codes_bounds
  have hcv_lt : ctx.codesVal.toNat < 2 ^ 32 := BitVec.isLt _
  have hcv_ofNat : BitVec.ofNat 32 ctx.codesVal.toNat = ctx.codesVal := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  dsimp only [args, inflateTableBodyList, inftreesTU_fn_inflate_table, inflateTableAnnCfg,
    annotateCStmtAux, annotateCStmtListAux, List.append, List.contains, List.elem, List.any,
    fnEntryState, List.length, List.take, List.zip, List.zipWith, List.reverse, List.map, List.reverseAux]
  simp only [string_beq_eq_decide, String.reduceEq, decide_false, decide_true,
    Bool.false_eq_true, Bool.or_false, ↓reduceIte]
  -- [0..12] scalar register decls
  have hsz_u32 : max 1 (sizeofTy prog.tags (.int .u32)) < ptrDiffLimit := by
    rw [sizeofTy_int, ptrDiffLimit_val]; decide
  have hal_u32 : 0 < max 1 (alignofTy prog.tags (.int .u32)) := by
    rw [alignofTy_int]; decide
  have hsz_i32 : max 1 (sizeofTy prog.tags (.int .i32)) < ptrDiffLimit := by
    rw [sizeofTy_int, ptrDiffLimit_val]; decide
  have hal_i32 : 0 < max 1 (alignofTy prog.tags (.int .i32)) := by
    rw [alignofTy_int]; decide
  simp only [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcStmtGen_decls_mk,
    vcDeclList_reg_none_mk, vcDeclList_nil_mk,
    List.map_cons, List.map_nil, list_lookup_nil,
    hsz_u32, hal_u32, hsz_i32, hal_i32, true_and]
  -- [13] stackDecl `here : codeCTy`
  have hsz_code : sizeofTy prog.tags (CTy.typedef "code"
      (.anonStruct [("op", .int .u8), ("bits", .int .u8), ("val", .int .u16)])) = 4 :=
    sizeofTy_codeCTy prog.tags
  have hal_code : alignofTy prog.tags (CTy.typedef "code"
      (.anonStruct [("op", .int .u8), ("bits", .int .u8), ("val", .int .u16)])) = 2 :=
    alignofTy_codeCTy prog.tags
  rw [vcStmtGen_stackDecl_mk]; unfold vcDeclList
  simp only [Bool.false_eq_true, ↓reduceIte, hsz_code, hal_code,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq, decide_false]
  refine ⟨by rw [ptrDiffLimit_val]; decide, by decide, trivial, ?_⟩
  intro hereBid hhere_le baseH hbaH
  let m1 := allocAt m_init hereBid hhere_le (max 1 4) (max 1 2) .rw .stack baseH (fun _ => .undef)
    (by rw [ptrDiffLimit_val]; decide) (by decide) hbaH
  rw [vcDeclList_nil_mk]; dsimp only [contPost_normal_mk]
  -- [14..17] `next`, `base = NULL`, `extra = NULL`, `match = 0`
  have hsz_ptr : ∀ ty, max 1 (sizeofTy prog.tags (.ptr ty)) < ptrDiffLimit := fun ty => by
    rw [sizeofTy_ptr, ptrDiffLimit_val]; decide
  have hal_ptr : ∀ ty, 0 < max 1 (alignofTy prog.tags (.ptr ty)) := fun ty => by
    rw [alignofTy_ptr]; decide
  simp only [vcStmtListGen_cons_mk, vcStmtGen_decl_mk,
    vcDeclList_reg_none_mk, vcDeclList_reg_expr_mk, vcDeclList_nil_mk,
    hsz_ptr, hal_ptr, hsz_u32, hal_u32,
    list_lookup_cons, list_lookup_nil, string_beq_eq_decide, String.reduceEq,
    decide_false, Bool.false_eq_true, ↓reduceIte,
    CTy.stripConst, CTy.unqual, vcExprR_lit_mk, Sem.ofIntCast, vcCast_int, vcPureCast?,
    isVoid_ptr, isVoid_int, intKind?_ptr, intKind?_int,
    valIntNum, IntKind.signed, bv_ofInt_zero,
    bv_toNat_zero, bv_toInt_zero, beq_self_eq_true,
    valScalarTyped_null_eq, valScalarTyped_int_eq,
    vcBindVal_null, vcBindVal_int, forall_eq, true_and]
  -- [18] stackDecl `count : unsigned short[16]`
  have hsz_u16_16 : sizeofTy prog.tags (.array (.int .u16) (some 16)) = 32 := by
    unfold sizeofTy sizeofAux; rw [sizeofAux_int]; rfl
  have hal_u16_16 : alignofTy prog.tags (.array (.int .u16) (some 16)) = 2 := by
    unfold alignofTy alignofAux; rw [alignofAux_int]; rfl
  rw [vcStmtGen_stackDecl_mk]; unfold vcDeclList
  simp only [Bool.false_eq_true, ↓reduceIte, hsz_u16_16, hal_u16_16,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq, decide_false]
  refine ⟨by rw [ptrDiffLimit_val]; decide, by decide, trivial, ?_⟩
  intro countBid hcount_le baseC hbaC
  let m2 := allocAt m1 countBid hcount_le (max 1 32) (max 1 2) .rw .stack baseC (fun _ => .undef)
    (by rw [ptrDiffLimit_val]; decide) (by decide) hbaC
  rw [vcDeclList_nil_mk]; dsimp only [contPost_normal_mk]
  -- [19] stackDecl `offs : unsigned short[16]`
  rw [vcStmtListGen_cons_mk, vcStmtGen_stackDecl_mk]; unfold vcDeclList
  simp only [Bool.false_eq_true, ↓reduceIte, hsz_u16_16, hal_u16_16,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq, decide_false]
  refine ⟨by rw [ptrDiffLimit_val]; decide, by decide, trivial, ?_⟩
  intro offsBid hoffs_le baseO hbaO
  let m_base := allocAt m2 offsBid hoffs_le (max 1 32) (max 1 2) .rw .stack baseO (fun _ => .undef)
    (by rw [ptrDiffLimit_val]; decide) (by decide) hbaO
  rw [vcDeclList_nil_mk]; dsimp only [contPost_normal_mk]
  -- [20..23] static decls `lbase`, `lext`, `dbase`, `dext`
  iterate 4 (rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_static_mk,
    vcDeclList_nil_mk]; dsimp only [contPost_normal_mk])
  rw [vcStmtListGen_cons_mk]
  -- Build `fr : TableFrame ctx`
  have hnb1 : m1.nextBlock = hereBid + 1 := allocAt_nextBlock ..
  have hnb2 : m2.nextBlock = countBid + 1 := allocAt_nextBlock ..
  have hcount_le' : m1.nextBlock ≤ countBid := hcount_le
  have hoffs_le' : m2.nextBlock ≤ offsBid := hoffs_le
  have hhc_lt : hereBid < countBid := by rw [hnb1] at hcount_le'; exact Nat.lt_of_succ_le hcount_le'
  have hco_lt : countBid < offsBid := by rw [hnb2] at hoffs_le'; exact Nat.lt_of_succ_le hoffs_le'
  have hhere_ne_count : hereBid ≠ countBid := Nat.ne_of_lt hhc_lt
  have hhere_ne_offs : hereBid ≠ offsBid := Nat.ne_of_lt (Nat.lt_trans hhc_lt hco_lt)
  have hcount_ne_offs : countBid ≠ offsBid := Nat.ne_of_lt hco_lt
  have hslot1 : StackSlotExt [hereBid] m_init m1 :=
    stackSlotExt_allocAt_cons (stackSlotExt_refl m_init) hhere_le _ _ _ _ _ _ _ _
  have hslot2 : StackSlotExt [countBid, hereBid] m_init m2 :=
    stackSlotExt_allocAt_cons hslot1 hcount_le' _ _ _ _ _ _ _ _
  have hslot3 : StackSlotExt [offsBid, countBid, hereBid] m_init m_base :=
    stackSlotExt_allocAt_cons hslot2 hoffs_le' _ _ _ _ _ _ _ _
  have hcodeOK : StructLayoutOK prog.tags codeCTySchema := codeCTyLayoutOK_of_init ctx.h
  have hhere_m1 : StructAt prog.tags m1 hereBid 0 codeCTySchema true FieldVals.empty := by
    refine ⟨hcodeOK, ⟨_, allocAt_blocks_eq .., fun _ => rfl, ?_, ?_⟩, fun _ _ _ hv => by simp at hv⟩
    · rw [inBounds_iff]; exact ⟨by decide, by dsimp [codeCTySchema]; decide⟩
    · rw [isAligned_iff]; refine ⟨by decide, by decide, ?_⟩
      change (baseH.toNat + 0) % 2 = 0; simpa using hbaH
  have hhere_base : StructAt prog.tags m_base hereBid 0 codeCTySchema true FieldVals.empty :=
    hhere_m1.of_blocks_eq ((allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hhere_ne_offs).trans
      (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hhere_ne_count))
  have hcount_m2 : ArraySlice prog.tags m2 countBid 0 (.int .u16) 16 true := by
    simpa only [hsz_u16_16, hal_u16_16] using
      arraySlice_of_allocAt_u16 (tags := prog.tags) (m := m1) (bid := countBid) hcount_le'
        (n := 16) (base := baseC) (kind := .stack) (init := fun _ => .undef)
        (by rw [hsz_u16_16, ptrDiffLimit_val]; decide) (by rw [hal_u16_16]; decide)
        (by rw [hal_u16_16]; exact hbaC)
  have hcount_base : ArraySlice prog.tags m_base countBid 0 (.int .u16) 16 true :=
    hcount_m2.of_blocks_eq (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hcount_ne_offs)
  have hoffs_base : ArraySlice prog.tags m_base offsBid 0 (.int .u16) 16 true := by
    simpa only [hsz_u16_16, hal_u16_16] using
      arraySlice_of_allocAt_u16 (tags := prog.tags) (m := m2) (bid := offsBid) hoffs_le'
        (n := 16) (base := baseO) (kind := .stack) (init := fun _ => .undef)
        (by rw [hsz_u16_16, ptrDiffLimit_val]; decide) (by rw [hal_u16_16]; decide)
        (by rw [hal_u16_16]; exact hbaO)
  let fr : TableFrame ctx :=
    { hereBid := hereBid, countBid := countBid, offsBid := offsBid, m_base := m_base,
      hslot := hslot3, hhere_ne_count := hhere_ne_count, hhere_ne_offs := hhere_ne_offs,
      hcount_ne_offs := hcount_ne_offs, hhere_init := hhere_base,
      hcount_init := hcount_base, hoffs_init := hoffs_base }
  have hcnt_ne_tp : fr.countBid ≠ ctx.tpb := fun heq =>
    fr.not_stk_of_init_some ctx.htpb_blk (heq ▸ Or.inr (Or.inl rfl))
  have hcnt_ne_bp : fr.countBid ≠ ctx.bpb := fun heq =>
    fr.not_stk_of_init_some ctx.hbpb_blk (heq ▸ Or.inr (Or.inl rfl))
  have htp_base : Sem.readVal prog.tags m_base ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) :=
    hslot3.readVal_of_some (by simp [ctx.htpb_blk]) ctx.htpb_rd
  have hbp_base : Sem.readVal prog.tags m_base ctx.bpb ctx.bpo (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ctx.root0)) :=
    hslot3.readVal_of_some (by simp [ctx.hbpb_blk]) ctx.hbpb_rd
  let rv_base : TableRegVals := {}
  let s_base : SymState :=
    ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
      ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_base,
     mkTableStack fr.hereBid fr.countBid fr.offsBid, m_base, os⟩
  change vcStmtGen true prog zlibPointerConfig _ _ (.int .i32) _ s_base _
  -- [24] Loop 0: `for (len = 0; len <= 15; len++) count[len] = 0;`
  have h15_u32 : (BitVec.ofInt 32 (BitVec.ofInt 32 15).toInt).toNat = 15 := by decide
  have h1_u32 : (BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt).toNat = 1 := by decide
  apply vcStmtGen_forLoop_intro
  · dsimp only [s_base, rv_base]; vc_tstep; vc_bind
    refine ⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
      ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid, rv_base, 0,
      rfl, rfl, rfl, rfl, rfl, by omega, ?_, MemMutRange.refl _ _ _ _, fun j hj => by omega⟩
    simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]; rfl
  · rintro n s1 ⟨tc', cv', lb', tpb', bpb', wb', loff', tpo', bpo', woff',
      hb', cb', ob', rv', len, hs0r, hs0s, hos1, hst1, hr1, hlen16, hn, hmut0, hzeros⟩
    rcases mkTableStack_inj hs0s.symm with ⟨rfl, rfl, rfl⟩
    rcases mkTableRegs_inj hs0r.symm with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases s1 with | mk regs1 stk1 m1' os1' =>
    dsimp only at hos1 hst1 hr1 hmut0 hzeros; cases hos1; subst hst1 hr1
    have heff1 : fr.eff m1' :=
      fr.eff_refl.step_memMutRange_gen hmut0 (by rcases fr.hcount_init.blkProps with ⟨bk, hb, _⟩; rw [hb]; rfl)
        (Or.inl (Or.inr (Or.inl rfl)))
    have hcnt_sl : ArraySlice prog.tags m1' fr.countBid 0 (.int .u16) 16 true := fr.arraySlice_count heff1
    dsimp only [s_base, rv_base]; vc_tstep; vc_split
    · intro hle15
      have hlen_le : len ≤ 15 := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show len < 2 ^ 32 by omega), IntKind.bits] at hle15
        rw [h15_u32] at hle15; omega
      have hadd := evalPtrAdd_u16 (cfg := zlibPointerConfig) hcnt_sl (show len ≤ 16 by omega)
      obtain ⟨m2', hwr, _, hmut_w, hrd_w, hpres_w⟩ := arraySlice_write_u16 hcnt_sl (show len < 16 by omega) 0
      have hblk_cnt : ∃ blk, m1'.blocks fr.countBid = some blk := by
        rcases hcnt_sl.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
      have hpc0 : vcPureCast? (.int .u16) (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) = some (.int .u16 0) := rfl
      unfold vcStmtGen
      rw [vcExprDiscard_assign_index_mk]
      simp only [vcExprL_index_mk, vcExprR_var_mk, vcExprR_lit_mk,
        vcVarCont_some, vcVarCont_none,
        RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay,
        List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq,
        reduceCtorEq, true_and, vcReadHeapPlace, valAsInt_u32_bits len (by omega), hadd,
        isAggTy, Bool.false_eq_true, Sem.ofIntCast, vcAssignPlaceFinish, Sem.assignOpToBin?,
        vcCast_int, hpc0, hblk_cnt, hwr]
      vc_tstep; vc_bind
      have hmut0' : MemMutRange m_base m2' fr.countBid 0 32 :=
        hmut0.trans (hmut_w.widen (by omega) (by change 0 + _ ≤ 32; omega))
      have hlen1_mod := bv32_bits_add_one (show len + 1 < 2 ^ 32 by omega)
      refine ⟨?_, ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
        ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid, rv_base, len + 1,
        rfl, rfl, rfl, rfl, by rw [hlen1_mod]; rfl, by omega, ?_, hmut0', fun j hj => ?_⟩
      · rw [hlen1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
          Nat.mod_eq_of_lt (show len + 1 < 2 ^ 32 by omega)]; omega
      · rw [hlen1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
          Nat.mod_eq_of_lt (show len + 1 < 2 ^ 32 by omega)]
      · by_cases hjl : j = len
        · subst hjl; exact hrd_w
        · unfold readU16At; rw [hpres_w j (by omega) hjl]; exact hzeros j (by omega)
    · intro hgt15
      have hlen16_eq : len = 16 := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show len < 2 ^ 32 by omega), IntKind.bits] at hgt15
        rw [h15_u32] at hgt15; omega
      subst hlen16_eq
      let rv_l0 : TableRegVals := { rv_base with v_len := .int .u32 (BitVec.ofNat 32 16) }
      have hf_l0 : lenFn prog.tags m1' ctx.lb ctx.loff ctx.codesVal.toNat = ctx.f :=
        lenFn_eq_of_read_eq fun i hi => (fr.read_lens heff1 hi).trans (ctx.f_spec hi).1.symm
      -- [25] Loop 1: `for (sym = 0; sym < codes; sym++) count[lens[sym]]++;`
      change vcStmtListGen _ _ _ _ _ _ _
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_l0,
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m1', os⟩ _
      rw [vcStmtListGen_cons_mk]
      apply vcStmtGen_forLoop_intro
      · dsimp only [rv_l0, rv_base]; vc_tstep; vc_bind
        refine ⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
          ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid, rv_l0, 0,
          rfl, rfl, rfl, rfl, rfl, by omega, ?_, MemMutRange.refl _ _ _ _, fun l hl => ?_⟩
        · simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
            decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]; exact (Nat.sub_zero _).symm
        · rw [hf_l0]; exact hzeros l (by omega)
      · rintro n1 s2 ⟨tc', cv', lb', tpb', bpb', wb', loff', tpo', bpo', woff',
          hb', cb', ob', rv', sym, hs0r, hs0s, hos2, hst2, hr2, hsym_le, hn1, hmut1, hcnts⟩
        rcases mkTableStack_inj hs0s.symm with ⟨rfl, rfl, rfl⟩
        rcases mkTableRegs_inj hs0r.symm with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        cases s2 with | mk regs2 stk2 m2' os2' =>
        dsimp only at hos2 hst2 hr2 hmut1 hcnts; cases hos2; subst hst2 hr2
        rw [hf_l0] at hcnts
        have heff2 : fr.eff m2' :=
          heff1.step_memMutRange_gen hmut1 (by rcases hcnt_sl.blkProps with ⟨bk, hb, _⟩; rw [hb]; rfl)
            (Or.inl (Or.inr (Or.inl rfl)))
        have hcnt_sl2 : ArraySlice prog.tags m2' fr.countBid 0 (.int .u16) 16 true := fr.arraySlice_count heff2
        have hlb_sl2 : ArraySlice prog.tags m2' ctx.lb ctx.loff (.int .u16) ctx.codesVal.toNat false :=
          fr.arraySlice_lb heff2
        have hcv_bits : Val.int .u32 ctx.codesVal = Val.int .u32 (BitVec.ofNat IntKind.u32.bits ctx.codesVal.toNat) := by
          rw [← val_u32_ofNat_eq, hcv_ofNat]
        dsimp only [mkTableRegs, rv_l0, rv_base]; rw [hcv_bits]; vc_tstep; vc_split
        · intro hlt_c
          have hsym_lt : sym < ctx.codesVal.toNat := by
            simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show sym < 2 ^ 32 by omega),
              Nat.mod_eq_of_lt hcv_lt] at hlt_c
            omega
          let l0 := ctx.f sym
          have hl0_le : l0 ≤ 15 := by have := (ctx.f_spec hsym_lt).2; split at this <;> omega
          have hadd_l := evalPtrAdd_u16 (cfg := zlibPointerConfig) hlb_sl2 (show sym ≤ ctx.codesVal.toNat by omega)
          have hrd_l := fr.read_lens heff2 hsym_lt
          have hadd_c := evalPtrAdd_u16 (cfg := zlibPointerConfig) hcnt_sl2 (show ctx.f sym ≤ 16 by omega)
          have hrd_c : Sem.readVal prog.tags m2' fr.countBid (Int64.ofInt ((0 : Int64).toInt + 2 * (ctx.f sym : Int))) (.int .u16) =
              some (.int .u16 (BitVec.ofNat 16 (cnt ctx.f sym (ctx.f sym)))) := hcnts l0 hl0_le
          have hcnt_lt : cnt ctx.f sym (ctx.f sym) ≤ sym := cnt_le (f := ctx.f) (ctx.f sym) sym
          obtain ⟨m3', hwr3, _, hmut_w3, hrd_w3, hpres_w3⟩ :=
            arraySlice_write_u16 hcnt_sl2 (show l0 < 16 by omega) (BitVec.ofNat 16 (cnt ctx.f sym l0 + 1))
          have hlb_blk2 : ∃ blk, m2'.blocks ctx.lb = some blk := by
            rcases hlb_sl2.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
          have hcnt_blk2 : ∃ blk, m2'.blocks fr.countBid = some blk := by
            rcases hcnt_sl2.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
          have hwr3_i32 : Sem.writeVal m2' fr.countBid (Int64.ofInt ((0 : Int64).toInt + 2 * (ctx.f sym : Int))) (.int .u16)
              (.int .i32 (BitVec.ofInt IntKind.i32.bits ((cnt ctx.f sym (ctx.f sym) : Int) + 1))) = some m3' := by
            rw [writeVal_u16_of_i32]
            have hbv : BitVec.ofInt IntKind.u16.bits (BitVec.ofInt IntKind.i32.bits ((cnt ctx.f sym (ctx.f sym) : Int) + 1)).toInt =
                BitVec.ofNat 16 (cnt ctx.f sym (ctx.f sym) + 1) := by
              simpa [Int.natCast_add] using bv16_ofInt_i32_bits_toInt (n := cnt ctx.f sym (ctx.f sym) + 1) (by omega)
            rw [hbv]; exact hwr3
          unfold vcStmtGen
          rw [vcExprDiscard_incDec_mk]
          simp only [vcExprR_incDec_index_mk, vcExprL_index_mk, vcExprR_index_mk, vcExprR_var_mk,
            vcVarCont_some, vcVarCont_none,
            RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
            decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay,
            List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
            vcReadHeapPlace, isNonAggRvalTy, valAsInt_u32_bits sym (by omega), hadd_l, hlb_blk2,
            hrd_l, valAsInt_u16 (ctx.f sym) (by omega), hadd_c, vcIncDecPlaceFinish, hcnt_blk2, hrd_c,
            vcBinary_u16_add_one (v := cnt ctx.f sym (ctx.f sym)) (by omega), hwr3_i32]
          vc_tstep; vc_bind
          have hmut1' : MemMutRange m1' m3' fr.countBid 0 32 :=
            hmut1.trans (hmut_w3.widen (by omega) (by change 0 + _ ≤ 32; omega))
          have hsym1_mod := bv32_bits_add_one (show sym + 1 < 2 ^ 32 by omega)
          refine ⟨?_, ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
            ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid, rv_l0, sym + 1,
            by rw [← hcv_bits]; rfl, rfl, rfl, rfl, by rw [hsym1_mod, ← hcv_bits]; rfl, by omega, ?_, hmut1', fun l hl => ?_⟩
          · rw [hsym1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
              decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
              Nat.mod_eq_of_lt (show sym + 1 < 2 ^ 32 by omega), Nat.mod_eq_of_lt hcv_lt]; omega
          · rw [hsym1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
              decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
              Nat.mod_eq_of_lt (show sym + 1 < 2 ^ 32 by omega), Nat.mod_eq_of_lt hcv_lt]
          · rw [hf_l0, cnt_step]
            by_cases hll0 : l = l0
            · subst hll0; rw [ite_eq_left rfl]; exact hrd_w3
            · have hne : ctx.f sym ≠ l := fun h => hll0 h.symm
              rw [ite_eq_right hne, Nat.add_zero]
              unfold readU16At; rw [hpres_w3 l (by omega) hll0]; exact hcnts l hl
        · intro hge_c
          have hsym_eq : sym = ctx.codesVal.toNat := by
            simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show sym < 2 ^ 32 by omega),
              Nat.mod_eq_of_lt hcv_lt] at hge_c
            omega
          subst hsym_eq
          have hmut_all : MemMutRange m_base m2' fr.countBid 0 32 := hmut0.trans hmut1
          have hbp_m2 : Sem.readVal prog.tags m2' ctx.bpb ctx.bpo (.int .u32) =
              some (.int .u32 (BitVec.ofNat 32 ctx.root0)) :=
            (readVal_bpb_of_memMut_ne hmut_all hcnt_ne_bp.symm).trans hbp_base
          have htp_m2 : Sem.readVal prog.tags m2' ctx.tpb ctx.tpo huffCodeCTy.ptr =
              some (.ptr ctx.tb ctx.toff) :=
            (readVal_tpb_of_memMut_ne hmut_all hcnt_ne_tp.symm).trans htp_base
          have hhere_m2 : StructAt prog.tags m2' fr.hereBid 0 codeCTySchema true FieldVals.empty :=
            fr.hhere_init.of_blocks_eq (hmut_all.2.1 fr.hereBid fr.hhere_ne_count)
          have hbp_blk2 : ∃ blk, m2'.blocks ctx.bpb = some blk := by
            rcases (fr.typedCell_bpb heff2) with ⟨_, _, bk, hpt, hb, _⟩
            injection hpt with h1 _; subst h1; exact ⟨bk, hb⟩
          -- [26] `root = *bits;`
          have hbp_m2_bits : Sem.readVal prog.tags m2' ctx.bpb ctx.bpo (.int .u32) =
              some (.int .u32 (BitVec.ofNat IntKind.u32.bits ctx.root0)) := hbp_m2
          rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
          simp only [vcExprR_deref_mk, vcExprR_var_mk, vcVarCont_some,
            vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
            valScalarTyped_int_eq,
            RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
            decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
            List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
            vcReadDerefPlace, isNonAggRvalTy, hbp_blk2, hbp_m2_bits, Sem.assignOpToBin?,
            vcCast_int, vcPureCast_u32_of_u32]
          vc_bind
          rw [← hcv_bits]
          let rv_r0 : TableRegVals :=
            { rv_l0 with v_sym := .int .u32 ctx.codesVal, v_root := .int .u32 (BitVec.ofNat 32 ctx.root0) }
          have hf_m2 : lenFn prog.tags m2' ctx.lb ctx.loff ctx.codesVal.toNat = ctx.f :=
            lenFn_eq_of_read_eq fun i hi => (fr.read_lens heff2 hi).trans (ctx.f_spec hi).1.symm
          -- [27] Loop 2: `for (max = 15; max >= 1; max--) if (count[max] != 0) break;`
          change vcStmtListGen _ _ _ _ _ _ _
            ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_r0,
             mkTableStack fr.hereBid fr.countBid fr.offsBid, m2', os⟩ _
          rw [vcStmtListGen_singleton_mk]
          apply vcStmtGen_forLoop_intro
          · dsimp only [rv_r0, rv_l0, rv_base]; vc_tstep; vc_bind
            refine ⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
              ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, rv_r0, 15,
              rfl, rfl, rfl, rfl, rfl, by omega, ?_, fun l hl1 hl2 => by omega⟩
            simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
              decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, IntKind.bits]; rfl
          · rintro n2 s3 ⟨tc', cv', lb', tpb', bpb', wb', loff', tpo', bpo', woff',
              rv', mx, hs0r, hos3, hst3, hm3, hr3, hmx15, hn2, hmx_hi⟩
            rcases mkTableRegs_inj hs0r.symm with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            cases s3 with | mk regs3 stk3 m3' os3' =>
            dsimp only at hos3 hst3 hm3 hr3 hmx_hi; cases hos3; subst hst3; cases hm3; subst hr3
            rw [hf_m2] at hmx_hi
            dsimp only [rv_r0, rv_l0, rv_base]; vc_tstep; vc_split
            · intro hge1
              have hmx_ge1 : 1 ≤ mx := by
                simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega)] at hge1
                rw [h1_u32] at hge1; omega
              have hadd_c := evalPtrAdd_u16 (cfg := zlibPointerConfig) hcnt_sl2 (show mx ≤ 16 by omega)
              have hrd_c : Sem.readVal prog.tags m2' fr.countBid (Int64.ofInt ((0 : Int64).toInt + 2 * (mx : Int))) (.int .u16) =
                  some (.int .u16 (BitVec.ofNat 16 (cnt ctx.f ctx.codesVal.toNat mx))) := hcnts mx hmx15
              have hcnt_blk2 : ∃ blk, m2'.blocks fr.countBid = some blk := by
                rcases hcnt_sl2.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
              have hcnt_le2 : cnt ctx.f ctx.codesVal.toNat mx ≤ ctx.codesVal.toNat := cnt_le ..
              unfold vcStmtGen
              simp only [vcExprR_binary_mk, vcExprR_index_mk, vcExprR_var_mk, vcExprR_lit_mk,
                vcVarCont_some, vcVarCont_none,
                RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
                decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay,
                List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
                vcReadHeapPlace, isNonAggRvalTy, valAsInt_u32_bits mx (by omega), hadd_c, hcnt_blk2,
                hrd_c, Sem.ofIntCast, vcBinary_u16_ne_zero (v := cnt ctx.f ctx.codesVal.toNat mx) (by omega)]
              vc_split
              · intro hne0
                rw [vcStmtGen_breakStmt_mk]
                exact hk_norm _ ⟨fr, mx, rfl, rfl, rfl, heff2, hmx15, Or.inr ⟨hmx_ge1, by omega⟩,
                  hmx_hi, hcnts, hhere_m2, htp_m2, hbp_m2⟩
              · intro hz0
                have hcnt0 : cnt ctx.f ctx.codesVal.toNat mx = 0 := by omega
                vc_tstep; vc_bind
                have hmx_dec := bv32_bits_add_neg_one hmx_ge1 (show mx < 2 ^ 32 by omega)
                refine ⟨?_, ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
                  ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, rv_r0, mx - 1,
                  rfl, rfl, rfl, rfl, by rw [hmx_dec]; rfl, by omega, ?_, fun l hl1 hl2 => ?_⟩
                · rw [hmx_dec]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
                    Nat.mod_eq_of_lt (show mx - 1 < 2 ^ 32 by omega)]; omega
                · rw [hmx_dec]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
                    Nat.mod_eq_of_lt (show mx - 1 < 2 ^ 32 by omega)]
                · rw [hf_m2]
                  by_cases hlmx : l = mx
                  · subst hlmx; exact hcnt0
                  · exact hmx_hi l (by omega) hl2
            · intro hlt1
              have hmx0 : mx = 0 := by
                simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega)] at hlt1
                rw [h1_u32] at hlt1; omega
              subst hmx0
              exact hk_norm _ ⟨fr, 0, rfl, rfl, rfl, heff2, by omega, Or.inl rfl,
                hmx_hi, hcnts, hhere_m2, htp_m2, hbp_m2⟩

end Stage0

/-! ## Section 3 — Stage 1: `root` clamp, `max == 0`, `min`, Kraft `left` Validation (`[28..34]`) -/

section Stage1

def Stage1Post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (s : SymState) : Prop :=
  ∃ (fr : TableFrame ctx) (mn mx root : Nat) (leftVal : Int),
    s.os = os ∧
    s.stack = mkTableStack fr.hereBid fr.countBid fr.offsBid ∧
    s.regs = mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
      ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
      { v_len := .int .u32 (BitVec.ofNat 32 16),
        v_sym := .int .u32 ctx.codesVal,
        v_min := .int .u32 (BitVec.ofNat 32 mn),
        v_max := .int .u32 (BitVec.ofNat 32 mx),
        v_root := .int .u32 (BitVec.ofNat 32 root),
        v_left := .int .i32 (BitVec.ofInt 32 leftVal) } ∧
    fr.eff s.mem ∧
    1 ≤ mn ∧ mn ≤ root ∧ root ≤ mx ∧ mx ≤ 15 ∧ root ≤ ctx.root0 ∧
    root = clampRoot ctx.root0 mn mx ∧
    (ctx.typeCode.toNat = 0 → mx ≤ 7) ∧
    0 < Tc ctx.f ctx.codesVal.toNat 15 ∧
    mn = mnl ctx.f ctx.codesVal.toNat ∧
    mx = mxl ctx.f ctx.codesVal.toNat ∧
    Fits ctx.f ctx.codesVal.toNat ∧
    (Complete ctx.f ctx.codesVal.toNat ∨ (ctx.typeCode.toNat ≠ 0 ∧ mx = 1)) ∧
    (∀ l ≤ 15, readU16At prog.tags s.mem fr.countBid 0 l (cnt ctx.f ctx.codesVal.toNat l)) ∧
    StructAt prog.tags s.mem fr.hereBid 0 codeCTySchema true FieldVals.empty ∧
    Sem.readVal prog.tags s.mem ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) ∧
    Sem.readVal prog.tags s.mem ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0))

theorem stage1_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (k : ContPost)
    (hk_ret : ∀ rv m_ret os_ret,
      FrozenInflateTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    (hk_norm : ∀ s', Stage1Post ctx s' → k.normal s')
    {s : SymState} (hs0 : Stage0Post ctx s) :
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k s
      (((inflateTableBodyList prog).drop 28).take 7) := by
  rcases hs0 with ⟨fr, mx, hos, hstk, hregs, heff, hmx15, hmx_ok, hmx_hi, hcnts, hhere, htp, hbp⟩
  cases s with | mk regs stk m os' =>
  dsimp only at hos hstk hregs heff hcnts hhere htp hbp
  cases hos; subst hstk hregs
  have hcodesB := ctx.codes_bounds
  have hcap400 := ctx.cap_ge_400
  have hcnt_sl := fr.arraySlice_count heff
  have hcnt_blk : ∃ blk, m.blocks fr.countBid = some blk := by
    rcases hcnt_sl.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have hf_m : lenFn prog.tags m ctx.lb ctx.loff ctx.codesVal.toNat = ctx.f :=
    lenFn_eq_of_read_eq fun i hi => (fr.read_lens heff hi).trans (ctx.f_spec hi).1.symm
  -- Helper after `[28] if (root > max) root = max;`
  have after_root_gt_max : ∀ root1 : Nat,
      root1 = (if ctx.root0 > mx then mx else ctx.root0) →
      vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
        (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
          { v_len := .int .u32 (BitVec.ofNat 32 16),
            v_sym := .int .u32 ctx.codesVal,
            v_max := .int .u32 (BitVec.ofNat 32 mx),
            v_root := .int .u32 (BitVec.ofNat 32 root1) },
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
        (((inflateTableBodyList prog).drop 29).take 6) := by
    intro root1 hr1_eq
    have hr1_15 : root1 ≤ 15 := by have := ctx.hr0_15; split at hr1_eq <;> omega
    dsimp only [inflateTableBodyList, inftreesTU_fn_inflate_table, inflateTableAnnCfg,
      annotateCStmtAux, annotateCStmtListAux, List.append, List.contains, List.elem, List.any,
      List.drop, List.take]
    -- [29] `if (max == 0) { ... return 0; }`
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    vc_tstep; vc_split
    · -- `max == 0` empty-table branch
      intro hmx_eq0
      have hmx0 : mx = 0 := by
        simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega)] at hmx_eq0
        omega
      subst hmx0
      have hhere_ne_tp : fr.hereBid ≠ ctx.tpb := fun h => fr.not_stk_of_init_some ctx.htpb_blk (h ▸ Or.inl rfl)
      have hhere_ne_bp : fr.hereBid ≠ ctx.bpb := fun h => fr.not_stk_of_init_some ctx.hbpb_blk (h ▸ Or.inl rfl)
      have hhere_ne_tb : fr.hereBid ≠ ctx.tb := fun h => fr.not_stk_of_init_some ctx.htb_blk (h ▸ Or.inl rfl)
      have hhere_blk : ∃ blk, m.blocks fr.hereBid = some blk := by
        rcases hhere.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
      -- Write `here.op = 64`, `here.bits = 1`, `here.val = 0`
      obtain ⟨m1, hwr1, hh1, hmut1⟩ := hhere.writeField_some (fld := "op")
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
      have htbl3 : ArraySlice prog.tags m3 ctx.tb ctx.toff codeCTy ctx.cap true := fr.arraySlice_tb heff3
      -- First `*(*table)++ = here;`
      have hadd1 := evalPtrAdd_codeCTy (cfg := zlibPointerConfig) htbl3 (show 1 ≤ ctx.cap by omega)
      obtain ⟨m4, hwr_tp1, hmut_tp1, hrd_tp1⟩ :=
        typedCell_write_ptr (fr.typedCell_tpb heff3) (pb := ctx.tb) (poff := Int64.ofInt (ctx.toff.toInt + 4 * 1))
      have heff4 : fr.eff m4 :=
        heff3.step_memMutRange_gen hmut_tp1
          (by rcases (fr.typedCell_tpb heff3) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; simp [hb])
          (Or.inr mem_mutRanges_tpb)
      have hh4 : StructAt prog.tags m4 fr.hereBid 0 codeCTySchema true
          (((FieldVals.empty.set "op" (.int .u8 (BitVec.ofNat 8 64))).set "bits" (.int .u8 (BitVec.ofNat 8 1))).set
            "val" (.int .u16 (BitVec.ofNat 16 0))) :=
        hh3.of_blocks_eq (hmut_tp1.2.1 fr.hereBid hhere_ne_tp)
      have htbl4 : ArraySlice prog.tags m4 ctx.tb ctx.toff codeCTy ctx.cap true := fr.arraySlice_tb heff4
      obtain ⟨bs0, m5, hrb0, hbs0_len, hwb0, hmut_c0, hc0_op, hc0_bi, hc0_va⟩ :=
        code_copy_agg hh4 (op := BitVec.ofNat 8 64) (bits := BitVec.ofNat 8 1) (val := BitVec.ofNat 16 0)
          (by simp [FieldVals.set]) (by simp [FieldVals.set]) (by simp [FieldVals.set])
          htbl4 (show 0 < ctx.cap by omega)
      have htoff0 : Int64.ofInt (ctx.toff.toInt + 4 * (0 : Nat)) = ctx.toff := by
        simp [Int64.ofInt_toInt]
      rw [htoff0] at hwb0
      have heff5 : fr.eff m5 :=
        heff4.step_memMutRange_gen hmut_c0 (by rcases htbl4.blkProps with ⟨bk, hb, _⟩; simp [hb])
          (Or.inr (mem_mutRanges_tb (by omega) (by omega)))
      have htp5 : Sem.readVal prog.tags m5 ctx.tpb ctx.tpo huffCodeCTy.ptr =
          some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 1))) := by
        rcases (fr.typedCell_tpb heff4) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
        injection hpt with h1 h2; subst h1 h2
        have htpinB := inBounds_iff.mp htpin
        have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
        rw [hsz8] at htpinB
        have htbl4B := htbl4.blkProps
        have htb0 : 0 ≤ ctx.toff.toInt := by
          rcases htbl4B with ⟨_, _, _, hin, _⟩; exact (inBounds_iff.mp hin).1
        rw [readVal_eq_of_memMutRange_disj_bytes hmut_c0 htpbk ctx.hdisj_tp_tb htpinB.1 htb0
          (by omega) (by omega) htpinB.1 (Nat.le_refl _) (by rw [hsz8]; exact Nat.le_refl _) htpinB.2]
        exact hrd_tp1
      have hslot0_m5 : SlotValid prog.tags m5 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) 0 :=
        ⟨64, 1, 0, hc0_op, hc0_bi, hc0_va, by omega, by omega, by omega,
          codeSlotEntryValid_invalid (by omega) (by omega) (by simp)⟩
      -- Second `*(*table)++ = here;`
      have htbl5 : ArraySlice prog.tags m5 ctx.tb ctx.toff codeCTy ctx.cap true := fr.arraySlice_tb heff5
      have hadd2 := evalPtrAdd_codeCTy_from (cfg := zlibPointerConfig) htbl5 (show 1 + 1 ≤ ctx.cap by omega)
      obtain ⟨m6, hwr_tp2, hmut_tp2, hrd_tp2⟩ :=
        typedCell_write_ptr (fr.typedCell_tpb heff5) (pb := ctx.tb) (poff := Int64.ofInt (ctx.toff.toInt + 4 * 2))
      have heff6 : fr.eff m6 :=
        heff5.step_memMutRange_gen hmut_tp2
          (by rcases (fr.typedCell_tpb heff5) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; simp [hb])
          (Or.inr mem_mutRanges_tpb)
      have hh5 : StructAt prog.tags m5 fr.hereBid 0 codeCTySchema true _ :=
        hh4.of_blocks_eq (hmut_c0.2.1 fr.hereBid hhere_ne_tb)
      have hh6 : StructAt prog.tags m6 fr.hereBid 0 codeCTySchema true _ :=
        hh5.of_blocks_eq (hmut_tp2.2.1 fr.hereBid hhere_ne_tp)
      have htbl6 : ArraySlice prog.tags m6 ctx.tb ctx.toff codeCTy ctx.cap true := fr.arraySlice_tb heff6
      obtain ⟨bs1, m7, hrb1, hbs1_len, hwb1, hmut_c1, hc1_op, hc1_bi, hc1_va⟩ :=
        code_copy_agg hh6 (op := BitVec.ofNat 8 64) (bits := BitVec.ofNat 8 1) (val := BitVec.ofNat 16 0)
          (by simp [FieldVals.set]) (by simp [FieldVals.set]) (by simp [FieldVals.set])
          htbl6 (show 1 < ctx.cap by omega)
      have heff7 : fr.eff m7 :=
        heff6.step_memMutRange_gen hmut_c1 (by rcases htbl6.blkProps with ⟨bk, hb, _⟩; simp [hb])
          (Or.inr (mem_mutRanges_tb (by omega) (by omega)))
      have hslot0_m6 : SlotValid prog.tags m6 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) 0 := by
        rcases htbl5.blkProps with ⟨tbk, htbk, _, htin, _⟩
        rw [sizeofTy_codeCTy, Nat.mul_comm] at htin
        exact hslot0_m5.of_memMut_disj_bytes htbk htin hmut_tp2 ctx.hdisj_tp_tb
          (inBounds_iff.mp ctx.htpb_inB).1 (Nat.le_refl _) (Nat.le_refl _) (by omega)
      have hslot0_m7 : SlotValid prog.tags m7 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) 0 := by
        rcases htbl6.blkProps with ⟨tbk, htbk, _, htin, _⟩
        rw [sizeofTy_codeCTy, Nat.mul_comm] at htin
        exact hslot0_m6.of_memMut_slot_ne htbk htin hmut_c1 (by omega) (by omega)
      have hslot1_m7 : SlotValid prog.tags m7 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) 1 :=
        ⟨64, 1, 0, hc1_op, hc1_bi, hc1_va, by omega, by omega, by omega,
          codeSlotEntryValid_invalid (by omega) (by omega) (by simp)⟩
      have htp7 : Sem.readVal prog.tags m7 ctx.tpb ctx.tpo huffCodeCTy.ptr =
          some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 2))) := by
        rcases (fr.typedCell_tpb heff6) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
        injection hpt with h1 h2; subst h1 h2
        have htpinB := inBounds_iff.mp htpin
        have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
        rw [hsz8] at htpinB
        have htb0 : 0 ≤ ctx.toff.toInt := (inBounds_iff.mp ctx.htb_inB).1
        rw [readVal_eq_of_memMutRange_disj_bytes hmut_c1 htpbk ctx.hdisj_tp_tb htpinB.1 htb0
          (by omega) (by omega) htpinB.1 (Nat.le_refl _) (by rw [hsz8]; exact Nat.le_refl _) htpinB.2]
        exact hrd_tp2
      -- `*bits = 1;`
      obtain ⟨m8, hwr_bp, hmut_bp, hrd_bp⟩ := typedCell_write_u32 (fr.typedCell_bpb heff7) (BitVec.ofNat 32 1)
      have heff8 : fr.eff m8 :=
        heff7.step_memMutRange_gen hmut_bp
          (by rcases (fr.typedCell_bpb heff7) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; simp [hb])
          (Or.inr mem_mutRanges_bpb)
      have htp8 : Sem.readVal prog.tags m8 ctx.tpb ctx.tpo huffCodeCTy.ptr =
          some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 2))) := by
        rcases (fr.typedCell_tpb heff7) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
        injection hpt with h1 h2; subst h1 h2
        have htpinB := inBounds_iff.mp htpin
        have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
        rw [hsz8] at htpinB
        have hbp0 : 0 ≤ ctx.bpo.toInt := (inBounds_iff.mp ctx.hbpb_inB).1
        rw [readVal_eq_of_memMutRange_disj_bytes hmut_bp htpbk ctx.hdisj_tp_bp htpinB.1 hbp0
          (Nat.le_refl _) (Nat.le_refl _) htpinB.1 (Nat.le_refl _) (by rw [hsz8]; exact Nat.le_refl _) htpinB.2]
        exact htp7
      have htbl7 := fr.arraySlice_tb heff7
      have hslots_m8 : ∀ i < 2, SlotValid prog.tags m8 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) i := by
        intro i hi
        rcases htbl7.blkProps with ⟨tbk, htbk, _, htin, _⟩
        rw [sizeofTy_codeCTy, Nat.mul_comm] at htin
        have hsi : SlotValid prog.tags m7 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) i := by
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · exact hslot0_m7
          · exact hslot1_m7
        exact hsi.of_memMut_disj_bytes htbk htin hmut_bp ctx.hdisj_bp_tb
          (inBounds_iff.mp ctx.hbpb_inB).1 (Nat.le_refl _) (Nat.le_refl _) (by omega)
      -- Step through block `{ here.op = 64; here.bits = 1; here.val = 0; *(*table)++ = here; *(*table)++ = here; *bits = 1; return 0; }`
      have hfl_op : fieldLayout? prog.tags codeCTy "op" = some (0, .int .u8) :=
        hhere.layoutOK.fieldLayoutSome ⟨"op", 0, .int .u8, 1, 1⟩ (by simp [codeCTySchema, codeSchema])
      have hfl_bi : fieldLayout? prog.tags codeCTy "bits" = some (1, .int .u8) :=
        hhere.layoutOK.fieldLayoutSome ⟨"bits", 1, .int .u8, 1, 1⟩ (by simp [codeCTySchema, codeSchema])
      have hfl_va : fieldLayout? prog.tags codeCTy "val" = some (2, .int .u16) :=
        hhere.layoutOK.fieldLayoutSome ⟨"val", 2, .int .u16, 2, 2⟩ (by simp [codeCTySchema, codeSchema])
      have htp_blk3 : ∃ blk, m3.blocks ctx.tpb = some blk := by
        rcases (fr.typedCell_tpb heff3) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; exact ⟨bk, hb⟩
      have htp_blk5 : ∃ blk, m5.blocks ctx.tpb = some blk := by
        rcases (fr.typedCell_tpb heff5) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; exact ⟨bk, hb⟩
      have hbp_blk7 : ∃ blk, m7.blocks ctx.bpb = some blk := by
        rcases (fr.typedCell_bpb heff7) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; exact ⟨bk, hb⟩
      have hhh_blk1 : ∃ blk, m1.blocks fr.hereBid = some blk := by rcases hh1.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
      have hhh_blk2 : ∃ blk, m2.blocks fr.hereBid = some blk := by rcases hh2.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
      have hhh_blk4 : ∃ blk, m4.blocks fr.hereBid = some blk := by rcases hh4.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
      have hhh_blk6 : ∃ blk, m6.blocks fr.hereBid = some blk := by rcases hh6.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
      have htb_blk4 : ∃ blk, m4.blocks ctx.tb = some blk := by rcases htbl4.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
      have htb_blk6 : ∃ blk, m6.blocks ctx.tb = some blk := by rcases htbl6.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
      have hdisj_tp_tb0 : ctx.tpb ≠ ctx.tb ∨ ctx.tpo.toInt + (8 : Nat) ≤ ctx.toff.toInt ∨
          ctx.toff.toInt + (4 : Nat) ≤ ctx.tpo.toInt := by
        rcases ctx.hdisj_tp_tb with hne | h1 | h2
        · exact Or.inl hne
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
      have hdisj_tp_tb1 : ctx.tpb ≠ ctx.tb ∨
          ctx.tpo.toInt + (8 : Nat) ≤ (Int64.ofInt (ctx.toff.toInt + 4 * 1)).toInt ∨
          (Int64.ofInt (ctx.toff.toInt + 4 * 1)).toInt + (4 : Nat) ≤ ctx.tpo.toInt := by
        have hbin := inBounds_iff.mp ctx.htb_inB
        have hszlt := ctx.tblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
        have ho1 : (Int64.ofInt (ctx.toff.toInt + 4 * 1)).toInt = ctx.toff.toInt + 4 :=
          int64_ofInt_toInt (by omega) (by omega)
        rw [ho1]
        rcases ctx.hdisj_tp_tb with hne | h1 | h2
        · exact Or.inl hne
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
      have h1_vai : Sem.valAsInt? (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) = some (.i32, 1) :=
        valAsInt_i32 1 (by omega) (by omega)
      have hbin_ptr1 : Sem.applyBinary zlibPointerConfig prog.tags m3 .add
          (.ptr ctx.tb ctx.toff) codeCTy.ptr (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) =
          some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 1)), codeCTy.ptr) := by
        unfold Sem.applyBinary
        simp only [CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, h1_vai]
        simpa using congrArg (Option.map fun x => (x, codeCTy.ptr)) hadd1
      have hbin_ptr2 : Sem.applyBinary zlibPointerConfig prog.tags m5 .add
          (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 1))) codeCTy.ptr (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) =
          some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 2)), codeCTy.ptr) := by
        unfold Sem.applyBinary
        simp only [CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, h1_vai]
        simpa using congrArg (Option.map fun x => (x, codeCTy.ptr)) hadd2
      unfold vcStmtGen
      -- 1. `here.op = (unsigned char)64;`
      have hpc64 : vcPureCast? (.int .u8) (.int .i32 (BitVec.ofInt IntKind.i32.bits 64)) = some (.int .u8 (BitVec.ofNat IntKind.u8.bits 64)) := rfl
      have hpc64_2 : vcPureCast? (.int .u8) (.int .u8 (BitVec.ofNat IntKind.u8.bits 64)) = some (.int .u8 (BitVec.ofNat 8 64)) := rfl
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
      simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_lit_mk,
        RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, ↓reduceIte, hfl_op, isAggTy, CTy.unqual, Bool.false_eq_true,
        Sem.ofIntCast, vcCast_int, hpc64, hpc64_2,
        vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, hhere_blk,
        List.not_mem_nil, false_implies, forall_const, true_and]
      rw [hwr1]; dsimp only
      -- 2. `here.bits = (unsigned char)1;`
      have hpc1 : vcPureCast? (.int .u8) (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) = some (.int .u8 (BitVec.ofNat IntKind.u8.bits 1)) := rfl
      have hpc1_2 : vcPureCast? (.int .u8) (.int .u8 (BitVec.ofNat IntKind.u8.bits 1)) = some (.int .u8 (BitVec.ofNat 8 1)) := rfl
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
      simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_lit_mk,
        RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, ↓reduceIte, hfl_bi, isAggTy, CTy.unqual, Bool.false_eq_true,
        Sem.ofIntCast, vcCast_int, hpc1, hpc1_2,
        vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, hhh_blk1,
        List.not_mem_nil, false_implies, forall_const, true_and]
      rw [hwr2]; dsimp only
      -- 3. `here.val = (unsigned short)0;`
      have hpc0 : vcPureCast? (.int .u16) (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) = some (.int .u16 (BitVec.ofNat IntKind.u16.bits 0)) := rfl
      have hpc0_2 : vcPureCast? (.int .u16) (.int .u16 (BitVec.ofNat IntKind.u16.bits 0)) = some (.int .u16 (BitVec.ofNat 16 0)) := rfl
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
      simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_lit_mk,
        RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, ↓reduceIte, hfl_va, isAggTy, CTy.unqual, Bool.false_eq_true,
        Sem.ofIntCast, vcCast_int, hpc0, hpc0_2,
        vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u16_eq, hhh_blk2,
        List.not_mem_nil, false_implies, forall_const, true_and]
      rw [hwr3]; dsimp only
      -- 4. `*(*table)++ = here;`
      have htp3' : Sem.readVal prog.tags m3 ctx.tpb ctx.tpo codeCTy.ptr = some (.ptr ctx.tb ctx.toff) := htp3
      have htp5' : Sem.readVal prog.tags m5 ctx.tpb ctx.tpo codeCTy.ptr =
          some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 1))) := htp5
      have hadd_ne_eq : (BinOp.add == BinOp.eq || BinOp.add == BinOp.ne) = false := rfl
      have hwr_tp1' : Sem.writeVal m3 ctx.tpb ctx.tpo codeCTy.ptr (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 1))) = some m4 := hwr_tp1
      have hwr_tp2' : Sem.writeVal m5 ctx.tpb ctx.tpo codeCTy.ptr (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 2))) = some m6 := hwr_tp2
      have hcode_agg : isAggTy codeCTy = true := rfl
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_deref_mk, vcExprL_deref_mk]
      unfold vcExprR
      simp only [vcExprL_paren_mk, vcExprL_deref_mk, vcExprR_var_mk, vcExprAgg_var_mk,
        vcVarCont_some,
        RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.intKind?,
        List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
        hadd_ne_eq, Bool.and_false, Bool.false_eq_true,
        vcIncDecPlaceFinish, htp_blk3, htp3', vcBinary, hbin_ptr1, hwr_tp1',
        hcode_agg, vcReadAggPlace, sizeofTy_codeCTy, hhh_blk4, hrb0,
        vcWriteAggPlace, htb_blk4, hbs0_len, hwb0]
      refine ⟨
        (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact Or.inl hhere_ne_tp.symm),
        (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; rw [sizeofTy_ptr]; exact hdisj_tp_tb0), ?_⟩
      -- 5. `*(*table)++ = here;`
      have hwb1' : m6.writeBytes ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 1)) bs1 = some m7 := hwb1
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_deref_mk, vcExprL_deref_mk]
      unfold vcExprR
      simp only [vcExprL_paren_mk, vcExprL_deref_mk, vcExprR_var_mk, vcExprAgg_var_mk,
        vcVarCont_some,
        RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.intKind?,
        List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
        hadd_ne_eq, Bool.and_false, Bool.false_eq_true,
        vcIncDecPlaceFinish, htp_blk5, htp5', vcBinary, hbin_ptr2, hwr_tp2',
        hcode_agg, vcReadAggPlace, sizeofTy_codeCTy, hhh_blk6, hrb1,
        vcWriteAggPlace, htb_blk6, hbs1_len, hwb1']
      refine ⟨
        (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact Or.inl hhere_ne_tp.symm),
        (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; rw [sizeofTy_ptr]; exact hdisj_tp_tb1), ?_⟩
      -- 6. `*bits = 1;`
      have hpc1u : vcPureCast? (.int .u32) (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) = some (.int .u32 (BitVec.ofNat 32 1)) := rfl
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_deref_mk, vcExprL_deref_mk]
      simp only [vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some,
        RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay,
        List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
        isAggTy, Bool.false_eq_true, Sem.ofIntCast, vcAssignPlaceFinish, Sem.assignOpToBin?,
        vcCast_int, hpc1u, valScalarTyped_u32_eq, hbp_blk7]
      rw [hwr_bp]; dsimp only
      -- 7. `return 0;`
      rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
      unfold vcExprR vcCast
      simp only [Sem.ofIntCast, CTy.isVoid, Bool.false_eq_true, ↓reduceIte, Sem.castVal,
        CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed, IntKind.bits,
        BitVec.toInt_ofInt]
      apply hk_ret
      have hexit_eff := fr.to_exit_eff heff8
      have hfree_eq : m8.freeStack [fr.offsBid, fr.countBid, fr.hereBid] =
          dropBlks m8 [fr.offsBid, fr.countBid, fr.hereBid] := by
        have hstk_cur : ∀ b ∈ ([fr.offsBid, fr.countBid, fr.hereBid] : List BlockId),
            ∃ blk, m8.blocks b = some blk ∧ blk.kind = .stack := by
          intro b hb
          obtain ⟨blk0, hb0, hk0⟩ := fr.hslot.is_stack b hb
          have hmb : fr.stkSet b := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl <;> simp [TableFrame.stkSet]
          obtain ⟨blk', hb', hmeta, _⟩ := heff8.2.2.2.1 b blk0 hb0 (Or.inr hmb) id
          exact ⟨blk', hb', hmeta.2.2.2.1.trans hk0⟩
        cases m8 with
        | mk blks nb frs =>
          simp only [Mem.freeStack, dropBlks]; congr 1; funext b
          by_cases hm : b ∈ ([fr.offsBid, fr.countBid, fr.hereBid] : List BlockId)
          · obtain ⟨blk, hb, hk⟩ := hstk_cur b hm; dsimp only at hb; simp [hm, hb, hk]
          · simp [hm]
      have htp_ret : Sem.readVal prog.tags (m8.freeStack [fr.offsBid, fr.countBid, fr.hereBid])
          ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 2))) := by
        rw [hfree_eq, readVal_eq_of_blocks_eq prog.tags
          (dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.htpb_blk))]
        exact htp8
      have hbp_ret : Sem.readVal prog.tags (m8.freeStack [fr.offsBid, fr.countBid, fr.hereBid])
          ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 1)) := by
        rw [hfree_eq, readVal_eq_of_blocks_eq prog.tags
          (dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.hbpb_blk))]
        exact hrd_bp
      have hbin := inBounds_iff.mp ctx.htb_inB
      have hszlt := ctx.tblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
      have ho2 : (Int64.ofInt (ctx.toff.toInt + 4 * 2)).toInt = ctx.toff.toInt + 4 * ((2 : Nat) : Int) :=
        int64_ofInt_toInt (by omega) (by omega)
      change FrozenInflateTablePost prog gEnv m0 os0 m_init os _ (.int .i32 0)
        (m8.freeStack [fr.offsBid, fr.countBid, fr.hereBid]) os
      exact ctx.post_ok_of_exit (root' := 1) (used := 2) hexit_eff htp_ret hbp_ret ho2
        (by omega) ctx.h1_r0 (by omega) (by omega) (by omega)
        (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
        (fun i hi => (hslots_m8 i hi).of_blocks_eq (by
          rw [hfree_eq]; exact dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.htb_blk)))
    · -- `max != 0` branch
      intro hmx_ne0
      have hmx_pos : 1 ≤ mx ∧ 0 < cnt ctx.f ctx.codesVal.toNat mx := by
        rcases hmx_ok with rfl | h
        · exfalso; exact hmx_ne0 (by decide)
        · exact h
      obtain ⟨hT_pos, _, hmxl_eq⟩ := mxl_eq_of_count hmx_pos.1 hmx15 hmx_pos.2 hmx_hi
      have hmx_codes7 : ctx.typeCode.toNat = 0 → mx ≤ 7 := by
        intro htc0
        by_cases hle : mx ≤ 7
        · exact hle
        · have hcz := cnt_zero_of_all_le (f := ctx.f) (n := ctx.codesVal.toNat) (B := 7) (l := mx)
            (fun i hi => by have := (ctx.f_spec hi).2; simp [htc0] at this; exact this) (by omega)
          omega
      let rv_s1 : TableRegVals :=
        { v_len := .int .u32 (BitVec.ofNat 32 16),
          v_sym := .int .u32 ctx.codesVal,
          v_max := .int .u32 (BitVec.ofNat 32 mx),
          v_root := .int .u32 (BitVec.ofNat 32 root1) }
      -- Helper for post-Loop-3 (`[31..34]`): `if (root < min) root = min; left = 1; Loop 4; if (left > 0 && ...) return -1;`
      have after_loop3 : ∀ mn : Nat, 1 ≤ mn → mn ≤ mx →
          0 < cnt ctx.f ctx.codesVal.toNat mn →
          (∀ l, 1 ≤ l → l < mn → cnt ctx.f ctx.codesVal.toNat l = 0) →
          vcStmtListGen true prog zlibPointerConfig
            (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
            (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
            ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
              ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
              { rv_s1 with v_min := .int .u32 (BitVec.ofNat 32 mn) },
             mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
            (((inflateTableBodyList prog).drop 31).take 4) := by
        intro mn hmn1 hmn_mx hmn_pos hmn_lo
        obtain ⟨_, _, hmnl_eq⟩ := mnl_eq_of_count hmn1 (show mn ≤ MAXBITS by unfold MAXBITS; omega) hmn_pos hmn_lo
        -- Helper after `[31] if (root < min) root = min;`
        have after_clamp : ∀ root : Nat,
            root = clampRoot ctx.root0 mn mx →
            vcStmtListGen true prog zlibPointerConfig
              (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
              (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
              ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
                ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
                { rv_s1 with
                  v_min := .int .u32 (BitVec.ofNat 32 mn),
                  v_root := .int .u32 (BitVec.ofNat 32 root) },
               mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
              (((inflateTableBodyList prog).drop 32).take 3) := by
          intro root hroot_eq
          have hcb := clampRoot_bounds (bits := ctx.root0) hmn1 hmn_mx hmx15
          rw [← hroot_eq] at hcb
          have hmaxbits : MAXBITS = 15 := rfl
          dsimp only [inflateTableBodyList, inftreesTU_fn_inflate_table, inflateTableAnnCfg,
            annotateCStmtAux, annotateCStmtListAux, List.append, List.contains, List.elem, List.any,
            List.drop, List.take]
          -- Helper for returning `-1` from unmodified table/bits state `m`
          have ret_neg1 : k.onReturn (.int .i32 (BitVec.ofInt 32 (-1)))
              (m.freeStack [fr.offsBid, fr.countBid, fr.hereBid]) os := by
            apply hk_ret
            have hexit_eff := fr.to_exit_eff heff
            have hfree_eq : m.freeStack [fr.offsBid, fr.countBid, fr.hereBid] =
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
            have htp_ret : Sem.readVal prog.tags (m.freeStack [fr.offsBid, fr.countBid, fr.hereBid])
                ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) := by
              rw [hfree_eq, readVal_eq_of_blocks_eq prog.tags
                (dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.htpb_blk))]
              exact htp
            have hbp_ret : Sem.readVal prog.tags (m.freeStack [fr.offsBid, fr.countBid, fr.hereBid])
                ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0)) := by
              rw [hfree_eq, readVal_eq_of_blocks_eq prog.tags
                (dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.hbpb_blk))]
              exact hbp
            exact ctx.post_err_of_exit (r := BitVec.ofInt 32 (-1)) (Or.inl (by decide)) hexit_eff htp_ret hbp_ret
          -- [32] `left = 1;`
          rw [vcStmtListGen_cons_mk]
          vc_tstep; vc_bind
          let rv_l4 : TableRegVals :=
            { rv_s1 with
              v_min := .int .u32 (BitVec.ofNat 32 mn),
              v_root := .int .u32 (BitVec.ofNat 32 root),
              v_left := .int .i32 (BitVec.ofInt 32 1) }
          -- [33] Loop 4: `for (len = 1; len <= 15; len++) { left <<= 1; left -= count[len]; if (left < 0) return -1; }`
          rw [vcStmtListGen_cons_mk]
          apply vcStmtGen_forLoop_intro
          · vc_tstep; vc_bind
            refine ⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
              ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, rv_l4, 1, 1,
              rfl, rfl, rfl, rfl, rfl, by omega, by omega, ?_, by omega,
              by simp [Kc], fun l h1 h2 => by omega⟩
            simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
              decide_false, decide_true, ↓reduceIte, IntKind.bits]; rfl
          · rintro n4 s4 ⟨tc', cv', lb', tpb', bpb', wb', loff', tpo', bpo', woff',
              rv', len, leftVal, hs0r, hos4, hst4, hm4, hr4, hlen1, hlen16, hn4, hleft0, hleft_eq, hfits_lt⟩
            have hs0r' : mkTableRegs tc' lb' loff' cv' tpb' tpo' bpb' bpo' wb' woff' rv' =
                mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_l4 :=
              hs0r.symm
            rcases mkTableRegs_inj hs0r' with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            cases s4 with | mk regs4 stk4 m4' os4' =>
            dsimp only at hos4 hst4 hm4 hr4 hleft_eq hfits_lt
            cases hos4; subst hst4; cases hm4; subst hr4
            rw [hf_m] at hleft_eq hfits_lt
            have h15_u32 : (BitVec.ofInt 32 (BitVec.ofInt 32 15).toInt).toNat = 15 := by decide
            vc_tstep; vc_split
            · intro hle15
              have hlen_le15 : len ≤ 15 := by
                simp only [BitVec.toNat_ofNat, IntKind.bits,
                  Nat.mod_eq_of_lt (show len < 2 ^ 32 by omega), h15_u32] at hle15
                omega
              have hpow_le : 2 ^ (len - 1) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) (by omega)
              have hleft_hi : leftVal ≤ 2 ^ 14 := by
                have hpi : (2 : Int) ^ (len - 1) ≤ 2 ^ 14 := by exact_mod_cast hpow_le
                omega
              have hadd_c := evalPtrAdd_u16 (cfg := zlibPointerConfig) hcnt_sl (show len ≤ 16 by omega)
              have hrd_c : Sem.readVal prog.tags m fr.countBid
                  (Int64.ofInt ((0 : Int64).toInt + 2 * (len : Int))) (.int .u16) =
                  some (.int .u16 (BitVec.ofNat IntKind.u16.bits (cnt ctx.f ctx.codesVal.toNat len))) :=
                hcnts len hlen_le15
              have hcnt_le2 : cnt ctx.f ctx.codesVal.toNat len ≤ ctx.codesVal.toNat := cnt_le ..
              have hleft_next := kraft_left_step (f := ctx.f) (n := ctx.codesVal.toNat) (len - 1) leftVal hleft_eq
              rw [show len - 1 + 1 = len by omega] at hleft_next
              let leftVal' : Int := 2 * leftVal - (cnt ctx.f ctx.codesVal.toNat len : Int)
              have hlv'_range : -(2 ^ 31 : Int) ≤ leftVal' ∧ leftVal' < 2 ^ 31 := by omega
              rw [vcStmtGen_block_cons_mk]
              -- `left <<= 1;`
              rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
              simp only [vcExprR_lit_mk, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
                RegEnv.lookup, RegEnv.set, string_beq_eq_decide, String.reduceEq,
                decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
                CTy.isConst, List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
                Sem.ofIntCast, Sem.assignOpToBin?, vcBinary_i32_shl_one hleft0 (by omega),
                vcCast_int, vcPureCast_i32_of_i32, valScalarTyped_int_eq]
              vc_bind
              -- `left -= count[len];`
              rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
              simp only [vcExprR_index_mk, vcExprR_var_mk, vcVarCont_some, vcVarCont_none,
                vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
                RegEnv.lookup, RegEnv.set, List.lookup, string_beq_eq_decide, String.reduceEq,
                decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
                isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
                List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
                vcReadHeapPlace, isNonAggRvalTy, valAsInt_u32_bits len (by omega), hadd_c, hcnt_blk, hrd_c,
                Sem.assignOpToBin?,
                vcBinary_i32_sub_u16 (z := 2 * leftVal) (c := cnt ctx.f ctx.codesVal.toNat len)
                  (by omega) (by omega) (by omega),
                vcCast_int, vcPureCast_i32_of_i32, valScalarTyped_int_eq]
              vc_bind
              -- `if (left < 0) return -1;`
              rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
              simp only [vcExprR_binary_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some,
                isScalarPlaceTy, CTy.unqual, CTy.decay,
                RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
                List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
                Sem.ofIntCast,
                vcBinary_i32_lt_zero (z := 2 * leftVal - (cnt ctx.f ctx.codesVal.toNat len : Int))
                  hlv'_range.1 hlv'_range.2]
              vc_split
              · intro hneg
                rw [vcStmtGen_returnStmt_some_mk]
                simp only [vcExprR_unary_mk, vcExprR_lit_mk, Sem.ofIntCast,
                  vcUnary_int_mk, promote_i32, vcUnBody_neg_one, true_and,
                  vcCast_int, vcPureCast_i32_of_i32]
                exact ret_neg1
              · intro hnonneg
                have hlv'_ge0 : 0 ≤ leftVal' := by omega
                have hKc_le : Kc ctx.f ctx.codesVal.toNat len ≤ 2 ^ len := by omega
                have hexit4 : ∀ (r r0 : RegEnv) (stk0 : Env), r.length = 24 → r0.length = 24 → stk0.length = 3 →
                    ({ regs := r, stack := mkTableStack fr.hereBid fr.countBid fr.offsBid, mem := m, os := os } : SymState).exitBlock
                      r0.length stk0.length =
                    ⟨r, mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩ := fun r r0 stk0 hr hr0 hstk0 => by
                  unfold SymState.exitBlock
                  have hfl : (mkTableStack fr.hereBid fr.countBid fr.offsBid).length = 3 := rfl
                  simp only [hr, hr0, hstk0, hfl, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, freeStack_nil]
                refine (congrArg (fun s' => vcExprDiscard _ _ _ _ s' _ _ _ _) (hexit4 _ _ _ rfl rfl rfl)).mpr ?_
                vc_tstep; vc_bind
                have hlen1_mod := bv32_bits_add_one (show len + 1 < 2 ^ 32 by omega)
                refine ⟨?_, ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
                  ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, rv_l4, len + 1, leftVal',
                  rfl, rfl, rfl, rfl, by rw [hlen1_mod]; rfl, by omega, by omega, ?_, hlv'_ge0,
                  by rw [hf_m]; simpa [Nat.add_sub_cancel] using hleft_next, fun l hl1 hl2 => ?_⟩
                · rw [hlen1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
                    Nat.mod_eq_of_lt (show len + 1 < 2 ^ 32 by omega)]; omega
                · rw [hlen1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
                    Nat.mod_eq_of_lt (show len + 1 < 2 ^ 32 by omega)]
                · rw [hf_m]
                  by_cases hll : l = len
                  · subst hll; exact hKc_le
                  · exact hfits_lt l hl1 (by omega)
            · -- Loop 4 exit (`len = 16`): proceed to `[34] if (left > 0 && (type == CODES || max != 1)) return -1;`
              intro hgt15
              have hlen16_eq : len = 16 := by
                simp only [BitVec.toNat_ofNat, IntKind.bits,
                  Nat.mod_eq_of_lt (show len < 2 ^ 32 by omega), h15_u32] at hgt15
                omega
              subst hlen16_eq
              have hfits : Fits ctx.f ctx.codesVal.toNat := fun l h1 h2 => hfits_lt l h1 (by omega)
              have hlv_hi : leftVal ≤ 2 ^ 15 := by omega
              have hlv_range : -(2 ^ 31 : Int) ≤ leftVal ∧ leftVal < 2 ^ 31 := by omega
              -- [34] `if (left > 0 && (type == CODES || max != 1)) return -1;`
              rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
              have hcodes_lu := fnStatics_lookup_enum_none ctx (name := "CODES")
                (by decide) (by decide) (by decide) (by decide) (by decide)
              have hcodes_en : Sem.enumConst? prog.tags "CODES" = some 0 :=
                ctx.h.prog_tags_eq ▸ enumConst_CODES
              have hsc_ct : isScalarPlaceTy codetypeTy = true := by decide
              have hdec_ct : codetypeTy.decay = .int .u32 := rfl
              have hroot_le_r0 : ∀ hcase : Complete ctx.f ctx.codesVal.toNat ∨ (ctx.typeCode.toNat ≠ 0 ∧ mx = 1),
                  root ≤ ctx.root0 := fun hcase => by
                rw [hroot_eq, ← hmnl_eq, ← hmxl_eq]
                exact clampRoot_le_root0_of_type ctx.htc_le (fun h => (ctx.hcodes0 h).2)
                  (fun h => (ctx.hcodes1 h).2) (fun h => (ctx.hcodes2 h).2)
                  ctx.hr0_0 ctx.hr0_1 ctx.hr0_2 ctx.h1_r0 hT_pos
                  (hcase.imp id fun ⟨hne, h1⟩ => ⟨hne, hmxl_eq.trans h1⟩)
              rw [vcExprR_logAnd_mk]
              simp only [vcExprR_binary_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some,
                isScalarPlaceTy, CTy.unqual, CTy.decay,
                RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
                List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
                Sem.ofIntCast, vcBinary_i32_gt_zero (z := leftVal) hlv_range.1 hlv_range.2]
              vc_split
              · -- `left > 0`: evaluate `(type == CODES || max != 1)`
                intro hgt0
                rw [vcExprR_paren_mk, vcExprR_logOr_mk, vcExprR_binary_mk, vcExprR_var_mk]
                simp only [RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                  decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
                rw [vcVarCont_some]
                simp only [hsc_ct, hdec_ct, List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and]
                rw [vcExprR_var_mk]
                simp only [RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                  decide_false, Bool.false_eq_true, ↓reduceIte]
                rw [vcVarCont_none]
                simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_false,
                  hcodes_lu, hcodes_en, Sem.ofIntCast]
                apply (vcBinary_u32_eq_i32 (b := 0) (by omega) (by omega)).mpr
                vc_split
                · -- `type == CODES` -> `return -1;`
                  intro _
                  rw [vcStmtGen_returnStmt_some_mk]
                  simp only [vcExprR_unary_mk, vcExprR_lit_mk, Sem.ofIntCast,
                    vcUnary_int_mk, promote_i32, vcUnBody_neg_one, true_and,
                    vcCast_int, vcPureCast_i32_of_i32]
                  exact ret_neg1
                · -- `type != CODES`: evaluate `max != 1`
                  intro htc_ne0
                  simp only [vcExprR_binary_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some,
                    isScalarPlaceTy, CTy.unqual, CTy.decay,
                    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
                    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
                    Sem.ofIntCast]
                  apply (vcBinary_u32_ne_i32 (a := mx) (b := 1) (by omega) (by omega) (by omega)).mpr
                  vc_split
                  · intro _
                    rw [vcStmtGen_returnStmt_some_mk]
                    simp only [vcExprR_unary_mk, vcExprR_lit_mk, Sem.ofIntCast,
                      vcUnary_int_mk, promote_i32, vcUnBody_neg_one, true_and,
                      vcCast_int, vcPureCast_i32_of_i32]
                    exact ret_neg1
                  · intro hmx_eq1
                    have hcase : Complete ctx.f ctx.codesVal.toNat ∨ (ctx.typeCode.toNat ≠ 0 ∧ mx = 1) :=
                      Or.inr ⟨by omega, by omega⟩
                    exact hk_norm _ ⟨fr, mn, mx, root, leftVal, rfl, rfl, rfl, heff,
                      hmn1, hcb.2.1, hcb.2.2.1, hmx15, hroot_le_r0 hcase, hroot_eq, hmx_codes7,
                      hT_pos, hmnl_eq.symm, hmxl_eq.symm, hfits, hcase, hcnts, hhere, htp, hbp⟩
              · -- `left == 0`: `Complete ctx.f ctx.codesVal.toNat`!
                intro hle0
                change leftVal = (2 ^ 15 : Int) - (Kc ctx.f ctx.codesVal.toNat 15 : Int) at hleft_eq
                have hcomp : Complete ctx.f ctx.codesVal.toNat := by
                  unfold Complete MAXBITS; omega
                have hcase : Complete ctx.f ctx.codesVal.toNat ∨ (ctx.typeCode.toNat ≠ 0 ∧ mx = 1) :=
                  Or.inl hcomp
                exact hk_norm _ ⟨fr, mn, mx, root, leftVal, rfl, rfl, rfl, heff,
                  hmn1, hcb.2.1, hcb.2.2.1, hmx15, hroot_le_r0 hcase, hroot_eq, hmx_codes7,
                  hT_pos, hmnl_eq.symm, hmxl_eq.symm, hfits, hcase, hcnts, hhere, htp, hbp⟩
        -- [31] `if (root < min) root = min;`
        dsimp only [inflateTableBodyList, inftreesTU_fn_inflate_table, inflateTableAnnCfg,
          annotateCStmtAux, annotateCStmtListAux, List.append, List.contains, List.elem, List.any,
          List.drop, List.take, rv_s1]
        rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
        vc_tstep; vc_split
        · intro hlt
          have hrm : root1 < mn := by
            simp only [BitVec.toNat_ofNat, IntKind.bits,
              Nat.mod_eq_of_lt (show root1 < 2 ^ 32 by omega),
              Nat.mod_eq_of_lt (show mn < 2 ^ 32 by omega)] at hlt; omega
          vc_tstep; vc_bind
          have hcl : mn = clampRoot ctx.root0 mn mx := by
            unfold clampRoot; dsimp only; rw [← hr1_eq]; simp [hrm]
          exact after_clamp mn hcl
        · intro hge
          have hrm : ¬ (root1 < mn) := by
            simp only [BitVec.toNat_ofNat, IntKind.bits,
              Nat.mod_eq_of_lt (show root1 < 2 ^ 32 by omega),
              Nat.mod_eq_of_lt (show mn < 2 ^ 32 by omega)] at hge; omega
          have hcl : root1 = clampRoot ctx.root0 mn mx := by
            unfold clampRoot; dsimp only; rw [← hr1_eq]; simp [hrm]
          exact after_clamp root1 hcl
      -- [30] Loop 3: `for (min = 1; min < max; min++) if (count[min] != 0) break;`
      change vcStmtListGen _ _ _ _ _ _ _
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_s1,
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩ _
      try rw [vcStmtListGen_cons_mk]
      apply vcStmtGen_forLoop_intro
      · dsimp only [rv_s1]; vc_tstep; vc_bind
        refine ⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
          ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, rv_s1, 1, mx,
          rfl, rfl, rfl, rfl, rfl, rfl, by omega, hmx_pos.1, hmx15, ?_, fun l h1 h2 => by omega⟩
        simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
          Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega)]; rfl
      · rintro n3 s3 ⟨tc', cv', lb', tpb', bpb', wb', loff', tpo', bpo', woff',
          rv', mn, mx', hs0r, hmx'v, hos3, hst3, hm3, hr3, hmn1, hmn_mx, hmx'15, hn3, hmn_lo⟩
        rcases mkTableRegs_inj hs0r.symm with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hmx_eq : mx' = mx := by
          dsimp only [rv_s1] at hmx'v
          injection hmx'v with _ hbv
          have h1 := congrArg BitVec.toNat hbv
          simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show mx' < 2 ^ 32 by omega)] at h1
          exact h1.symm
        subst mx'
        cases s3 with | mk regs3 stk3 m3' os3' =>
        dsimp only at hos3 hst3 hm3 hr3 hmn_lo; cases hos3; subst hst3; cases hm3; subst hr3
        rw [hf_m] at hmn_lo
        dsimp only [rv_s1]; vc_tstep; vc_split
        · intro hlt_mx
          have hmn_lt : mn < mx := by
            simp only [BitVec.toNat_ofNat, IntKind.bits,
              Nat.mod_eq_of_lt (show mn < 2 ^ 32 by omega),
              Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega)] at hlt_mx; omega
          have hadd_c := evalPtrAdd_u16 (cfg := zlibPointerConfig) hcnt_sl (show mn ≤ 16 by omega)
          have hrd_c : Sem.readVal prog.tags m fr.countBid (Int64.ofInt ((0 : Int64).toInt + 2 * (mn : Int))) (.int .u16) =
              some (.int .u16 (BitVec.ofNat 16 (cnt ctx.f ctx.codesVal.toNat mn))) := hcnts mn (by omega)
          have hcnt_le2 : cnt ctx.f ctx.codesVal.toNat mn ≤ ctx.codesVal.toNat := cnt_le ..
          unfold vcStmtGen
          simp only [vcExprR_binary_mk, vcExprR_index_mk, vcExprR_var_mk, vcExprR_lit_mk,
            vcVarCont_some, vcVarCont_none,
            RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
            decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay,
            List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
            vcReadHeapPlace, isNonAggRvalTy, valAsInt_u32_bits mn (by omega), hadd_c, hcnt_blk,
            hrd_c, Sem.ofIntCast, vcBinary_u16_ne_zero (v := cnt ctx.f ctx.codesVal.toNat mn) (by omega)]
          vc_split
          · intro hne0
            rw [vcStmtGen_breakStmt_mk]
            exact after_loop3 mn hmn1 hmn_mx (by omega) hmn_lo
          · intro hz0
            have hcnt0 : cnt ctx.f ctx.codesVal.toNat mn = 0 := by omega
            vc_tstep; vc_bind
            have hmn1_mod := bv32_bits_add_one (show mn + 1 < 2 ^ 32 by omega)
            refine ⟨?_, ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
              ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, rv_s1, mn + 1, mx,
              rfl, rfl, rfl, rfl, rfl, by rw [hmn1_mod]; rfl, by omega, by omega, hmx15, ?_, fun l hl1 hl2 => ?_⟩
            · rw [hmn1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
                Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega),
                Nat.mod_eq_of_lt (show mn + 1 < 2 ^ 32 by omega)]; omega
            · rw [hmn1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
                Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega),
                Nat.mod_eq_of_lt (show mn + 1 < 2 ^ 32 by omega)]
            · rw [hf_m]
              by_cases hlmn : l = mn
              · subst hlmn; exact hcnt0
              · exact hmn_lo l hl1 (by omega)
        · intro hge_mx
          have hmn_eq : mn = mx := by
            simp only [BitVec.toNat_ofNat, IntKind.bits,
              Nat.mod_eq_of_lt (show mn < 2 ^ 32 by omega),
              Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega)] at hge_mx; omega
          subst mn
          exact after_loop3 mx hmn1 (Nat.le_refl _) hmx_pos.2 hmn_lo
  -- [28] `if (root > max) root = max;`
  have hr0_15 := ctx.hr0_15
  dsimp only [inflateTableBodyList, inftreesTU_fn_inflate_table, inflateTableAnnCfg,
    annotateCStmtAux, annotateCStmtListAux, List.append, List.contains, List.elem, List.any,
    List.drop, List.take]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  vc_tstep; vc_split
  · intro hgt
    have hrmx : ctx.root0 > mx := by
      simp only [BitVec.toNat_ofNat, IntKind.bits,
        Nat.mod_eq_of_lt (show ctx.root0 < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega)] at hgt; omega
    vc_tstep; vc_bind
    exact after_root_gt_max mx (by simp [hrmx])
  · intro hle
    have hrmx : ¬ (ctx.root0 > mx) := by
      simp only [BitVec.toNat_ofNat, IntKind.bits,
        Nat.mod_eq_of_lt (show ctx.root0 < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega)] at hle; omega
    exact after_root_gt_max ctx.root0 (by simp [hrmx])

end Stage1

/-! ## Section 4 — Stage 2: `offs`, `work` Counting Sort, `switch (type)`, Setup (`[35..48]`) -/

section Stage2

def Stage2Post {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (s : SymState) : Prop :=
  ∃ (fr : TableFrame ctx) (mn mx root matchV : Nat) (leftVal : Int) (baseV extraV : Val),
    s.os = os ∧
    s.stack = mkTableStack fr.hereBid fr.countBid fr.offsBid ∧
    s.regs = mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
      ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
      { v_len := .int .u32 (BitVec.ofNat 32 mn),
        v_sym := .int .u32 (BitVec.ofNat 32 0),
        v_min := .int .u32 (BitVec.ofNat 32 mn),
        v_max := .int .u32 (BitVec.ofNat 32 mx),
        v_root := .int .u32 (BitVec.ofNat 32 root),
        v_curr := .int .u32 (BitVec.ofNat 32 root),
        v_drop := .int .u32 (BitVec.ofNat 32 0),
        v_left := .int .i32 (BitVec.ofInt 32 leftVal),
        v_used := .int .u32 (BitVec.ofNat 32 (2 ^ root)),
        v_huff := .int .u32 (BitVec.ofNat 32 0),
        v_low := .int .u32 (BitVec.ofNat 32 (2 ^ 32 - 1)),
        v_mask := .int .u32 (BitVec.ofNat 32 (2 ^ root - 1)),
        v_next := .ptr ctx.tb ctx.toff,
        v_base := baseV,
        v_extra := extraV,
        v_match := .int .u32 (BitVec.ofNat 32 matchV) } ∧
    fr.eff s.mem ∧
    1 ≤ mn ∧ mn ≤ root ∧ root ≤ mx ∧ mx ≤ 15 ∧ root ≤ ctx.root0 ∧
    root = clampRoot ctx.root0 mn mx ∧
    (ctx.typeCode.toNat = 0 → mx ≤ 7 ∧ 2 ^ root ≤ 128 ∧ matchV = 20) ∧
    (ctx.typeCode.toNat = 1 → 2 ^ root ≤ 1332 ∧ matchV = 257 ∧
      baseV = .ptr ctx.b_lb 0 ∧ extraV = .ptr ctx.b_le 0) ∧
    (ctx.typeCode.toNat = 2 → 2 ^ root ≤ 400 ∧ matchV = 0 ∧
      baseV = .ptr ctx.b_db 0 ∧ extraV = .ptr ctx.b_de 0) ∧
    0 < Tc ctx.f ctx.codesVal.toNat 15 ∧
    mn = mnl ctx.f ctx.codesVal.toNat ∧
    mx = mxl ctx.f ctx.codesVal.toNat ∧
    Fits ctx.f ctx.codesVal.toNat ∧
    (Complete ctx.f ctx.codesVal.toNat ∨ (ctx.typeCode.toNat ≠ 0 ∧ mx = 1)) ∧
    (∀ l, 1 ≤ l → l ≤ 15 → readU16At prog.tags s.mem fr.countBid 0 l (cnt ctx.f ctx.codesVal.toNat l)) ∧
    (∀ i < Tc ctx.f ctx.codesVal.toNat 15,
      let w := (wsAux ctx.f ctx.codesVal.toNat 15).getD i 0
      readU16At prog.tags s.mem ctx.wb ctx.woff i w ∧ w < ctx.codesVal.toNat ∧
      ctx.f w = lenAt ctx.f ctx.codesVal.toNat i) ∧
    StructAt prog.tags s.mem fr.hereBid 0 codeCTySchema true FieldVals.empty ∧
    Sem.readVal prog.tags s.mem ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) ∧
    Sem.readVal prog.tags s.mem ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0))

theorem stage2_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (k : ContPost)
    (hk_ret : ∀ rv m_ret os_ret,
      FrozenInflateTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    (hk_norm : ∀ s', Stage2Post ctx s' → k.normal s')
    {s : SymState} (hs1 : Stage1Post ctx s) :
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k s
      (((inflateTableBodyList prog).drop 35).take 14) := by
  rcases hs1 with ⟨fr, mn, mx, root, leftVal, hos, hstk, hregs, heff,
    hmn1, hmn_r, hr_mx, hmx15, hr_r0, hr_clamp, hmx_c7, hT_pos, hmn_eq, hmx_eq, hfits, hcase,
    hcnts, hhere, htp, hbp⟩
  cases s with | mk regs stk m os' =>
  dsimp only at hos hstk hregs heff hcnts hhere htp hbp
  cases hos; subst hstk hregs
  have hcodesB := ctx.codes_bounds
  have hoffs_sl := fr.arraySlice_offs heff
  have hoffs_blk : ∃ blk, m.blocks fr.offsBid = some blk := by
    rcases hoffs_sl.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have hcnt_sl := fr.arraySlice_count heff
  have hcnt_blk : ∃ blk, m.blocks fr.countBid = some blk := by
    rcases hcnt_sl.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have hoffs_ne_cnt : fr.offsBid ≠ fr.countBid := fr.hcount_ne_offs.symm
  have hoffs_ne_here : fr.offsBid ≠ fr.hereBid := fr.hhere_ne_offs.symm
  have hoffs_ne_tp : fr.offsBid ≠ ctx.tpb := fun h =>
    fr.not_stk_of_init_some ctx.htpb_blk (h ▸ Or.inr (Or.inr rfl))
  have hoffs_ne_bp : fr.offsBid ≠ ctx.bpb := fun h =>
    fr.not_stk_of_init_some ctx.hbpb_blk (h ▸ Or.inr (Or.inr rfl))
  have hoffs_ne_wb : fr.offsBid ≠ ctx.wb := fun h =>
    fr.not_stk_of_init_some ctx.hwb_blk (h ▸ Or.inr (Or.inr rfl))
  have hoffs_ne_lb : fr.offsBid ≠ ctx.lb := fun h =>
    fr.not_stk_of_init_some ctx.hlb_blk (h ▸ Or.inr (Or.inr rfl))
  have hwb_ne_cnt : ctx.wb ≠ fr.countBid := fun h =>
    fr.not_stk_of_init_some ctx.hwb_blk (h ▸ Or.inr (Or.inl rfl))
  have hwb_ne_here : ctx.wb ≠ fr.hereBid := fun h =>
    fr.not_stk_of_init_some ctx.hwb_blk (h ▸ Or.inl rfl)
  dsimp only [inflateTableBodyList, inftreesTU_fn_inflate_table, inflateTableAnnCfg,
    annotateCStmtAux, annotateCStmtListAux, List.append, List.contains, List.elem, List.any,
    List.drop, List.take]
  -- [35] `offs[1] = 0;`
  have hadd_o1 := evalPtrAdd_u16_one (cfg := zlibPointerConfig) hoffs_sl (show 1 ≤ 16 by omega)
  obtain ⟨m1, hwr_o1, hoffs_sl1, hmut_o1, hrd_o1, _⟩ := arraySlice_write_u16 hoffs_sl (show 1 < 16 by omega) 0
  have heff1 : fr.eff m1 :=
    heff.step_memMutRange_gen hmut_o1 (by rcases hoffs_blk with ⟨bk, hb⟩; simp [hb])
      (Or.inl (Or.inr (Or.inr rfl)))
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL
  simp only [vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_none,
    RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, ↓reduceIte, CTy.unqual, CTy.decay,
    List.not_mem_nil, ne_eq, true_and,
    vcReadHeapPlace, Sem.ofIntCast, Sem.valAsInt?, hadd_o1,
    isAggTy, Bool.false_eq_true, vcAssignPlaceFinish, Sem.assignOpToBin?,
    vcCast, Sem.castVal, CTy.isVoid, CTy.intKind?, hoffs_blk]
  refine ⟨(fun _ hp => by cases hp), ?_⟩
  have hpc0 : vcPureCast? (.int .u16) (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) =
      some (.int .u16 0) := rfl
  rw [hpc0]
  refine ⟨⟨0, rfl⟩, ?_⟩
  rw [hwr_o1]; dsimp only
  have hf_m1 : lenFn prog.tags m1 ctx.lb ctx.loff ctx.codesVal.toNat = ctx.f :=
    lenFn_eq_of_read_eq fun i hi => (fr.read_lens heff1 hi).trans (ctx.f_spec hi).1.symm
  have hcnts1 : ∀ l ≤ 15, readU16At prog.tags m1 fr.countBid 0 l (cnt ctx.f ctx.codesVal.toNat l) := fun l hl => by
    unfold readU16At
    rw [readVal_eq_of_blocks_eq prog.tags (hmut_o1.2.1 fr.countBid fr.hcount_ne_offs)]
    exact hcnts l hl
  let rv_s2 : TableRegVals :=
    { v_len := .int .u32 (BitVec.ofNat 32 16),
      v_sym := .int .u32 ctx.codesVal,
      v_min := .int .u32 (BitVec.ofNat 32 mn),
      v_max := .int .u32 (BitVec.ofNat 32 mx),
      v_root := .int .u32 (BitVec.ofNat 32 root),
      v_left := .int .i32 (BitVec.ofInt 32 leftVal) }
  -- [36] Loop 5: `for (len = 1; len < 15; len++) offs[len + 1] = offs[len] + count[len];`
  rw [vcStmtListGen_cons_mk]
  apply vcStmtGen_forLoop_intro
  · dsimp only [rv_s2]; vc_tstep; vc_bind
    refine ⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
      ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid, rv_s2, 1,
      rfl, rfl, rfl, rfl, rfl, by omega, by omega, ?_, MemMutRange.refl _ _ _ _, fun l h1 h2 => ?_⟩
    · simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, ↓reduceIte, IntKind.bits]; rfl
    · have hl1 : l = 1 := by omega
      subst hl1; rw [hf_m1]; exact hrd_o1
  · rintro n5 s5 ⟨tc', cv', lb', tpb', bpb', wb', loff', tpo', bpo', woff',
      hb', cb', ob', rv', len, hs0r, hs0s, hos5, hst5, hr5, hlen1, hlen15, hn5, hmut5, hoffs_inv⟩
    rcases mkTableStack_inj hs0s.symm with ⟨rfl, rfl, rfl⟩
    rcases mkTableRegs_inj hs0r.symm with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases s5 with | mk regs5 stk5 m5' os5' =>
    dsimp only at hos5 hst5 hr5 hmut5 hoffs_inv; cases hos5; subst hst5 hr5
    rw [hf_m1] at hoffs_inv
    have heff5 : fr.eff m5' :=
      heff1.step_memMutRange_gen hmut5 (by rcases hoffs_sl1.blkProps with ⟨bk, hb, _⟩; simp [hb])
        (Or.inl (Or.inr (Or.inr rfl)))
    have hoffs_sl5 := fr.arraySlice_offs heff5
    have hcnt_sl5 := fr.arraySlice_count heff5
    have hoffs_blk5 : ∃ blk, m5'.blocks fr.offsBid = some blk := by
      rcases hoffs_sl5.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    have hcnt_blk5 : ∃ blk, m5'.blocks fr.countBid = some blk := by
      rcases hcnt_sl5.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    have hcnts5 : ∀ l ≤ 15, readU16At prog.tags m5' fr.countBid 0 l (cnt ctx.f ctx.codesVal.toNat l) := fun l hl => by
      unfold readU16At
      rw [readVal_eq_of_blocks_eq prog.tags (hmut5.2.1 fr.countBid fr.hcount_ne_offs)]
      exact hcnts1 l hl
    have h15_u32 : (BitVec.ofInt 32 (BitVec.ofInt 32 15).toInt).toNat = 15 := by decide
    vc_tstep; vc_split
    · intro hlt15
      have hlen_lt15 : len < 15 := by
        simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show len < 2 ^ 32 by omega)] at hlt15
        rw [h15_u32] at hlt15; omega
      have hTc_prev_le : Tc ctx.f ctx.codesVal.toNat (len - 1) ≤ ctx.codesVal.toNat := Tc_le ..
      have hcnt_le2 : cnt ctx.f ctx.codesVal.toNat len ≤ ctx.codesVal.toNat := cnt_le ..
      have hTc_len : Tc ctx.f ctx.codesVal.toNat (len - 1) + cnt ctx.f ctx.codesVal.toNat len =
          Tc ctx.f ctx.codesVal.toNat len := (Tc_succ' hlen1).symm
      have hTc_len_le : Tc ctx.f ctx.codesVal.toNat len ≤ ctx.codesVal.toNat := Tc_le ..
      have hadd_o_next := evalPtrAdd_u16 (cfg := zlibPointerConfig) hoffs_sl5 (show len + 1 ≤ 16 by omega)
      have hadd_o_cur := evalPtrAdd_u16 (cfg := zlibPointerConfig) hoffs_sl5 (show len ≤ 16 by omega)
      have hadd_c_cur := evalPtrAdd_u16 (cfg := zlibPointerConfig) hcnt_sl5 (show len ≤ 16 by omega)
      have hrd_o : Sem.readVal prog.tags m5' fr.offsBid (Int64.ofInt ((0 : Int64).toInt + 2 * (len : Int))) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (Tc ctx.f ctx.codesVal.toNat (len - 1)))) := hoffs_inv len hlen1 (Nat.le_refl _)
      have hrd_c : Sem.readVal prog.tags m5' fr.countBid (Int64.ofInt ((0 : Int64).toInt + 2 * (len : Int))) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 (cnt ctx.f ctx.codesVal.toNat len))) := hcnts5 len (by omega)
      obtain ⟨m6', hwr6, _, hmut_w6, hrd_w6, hpres_w6⟩ :=
        arraySlice_write_u16 hoffs_sl5 (show len + 1 < 16 by omega)
          (BitVec.ofNat 16 (Tc ctx.f ctx.codesVal.toNat len))
      unfold vcStmtGen
      rw [vcExprDiscard_assign_index_mk]
      simp only [vcExprL_index_mk, vcExprR_binary_mk, vcExprR_index_mk, vcExprR_var_mk, vcExprR_lit_mk,
        vcVarCont_some, vcVarCont_none,
        RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay,
        List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
        vcReadHeapPlace, isNonAggRvalTy, Sem.ofIntCast,
        vcBinary_u32_add_i32_one (a := len) (show len + 1 < 2 ^ 32 by omega),
        valAsInt_u32_bits (len + 1) (by omega), hadd_o_next, isAggTy, Bool.false_eq_true,
        valAsInt_u32_bits len (by omega), hadd_o_cur, hoffs_blk5, hrd_o, hadd_c_cur, hcnt_blk5, hrd_c,
        vcBinary_u16_add_u16 (a := Tc ctx.f ctx.codesVal.toNat (len - 1)) (b := cnt ctx.f ctx.codesVal.toNat len) (by omega) (by omega),
        vcAssignPlaceFinish, Sem.assignOpToBin?, vcCast_int, hTc_len,
        vcPureCast_u16_of_i32 (n := Tc ctx.f ctx.codesVal.toNat len) (by omega),
        valScalarTyped_u16_eq, hwr6]
      vc_tstep; vc_bind
      have hmut5' : MemMutRange m1 m6' fr.offsBid 0 32 :=
        hmut5.trans (hmut_w6.widen (by omega) (by change 0 + _ ≤ 32; omega))
      have hlen1_mod := bv32_bits_add_one (show len + 1 < 2 ^ 32 by omega)
      refine ⟨?_, ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
        ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid, rv_s2, len + 1,
        rfl, rfl, rfl, rfl, by rw [hlen1_mod]; rfl, by omega, by omega, ?_, hmut5', fun l hl1 hl2 => ?_⟩
      · rw [hlen1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
          Nat.mod_eq_of_lt (show len + 1 < 2 ^ 32 by omega)]; omega
      · rw [hlen1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
          Nat.mod_eq_of_lt (show len + 1 < 2 ^ 32 by omega)]
      · rw [hf_m1]
        by_cases hll : l = len + 1
        · subst hll; rw [Nat.add_sub_cancel]; exact hrd_w6
        · unfold readU16At; rw [hpres_w6 l (by omega) hll]; exact hoffs_inv l hl1 (by omega)
    · -- Loop 5 exit (`len = 15`): proceed to `[37]` Loop 6
      intro hge15
      have hlen15_eq : len = 15 := by
        simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show len < 2 ^ 32 by omega)] at hge15
        rw [h15_u32] at hge15; omega
      subst hlen15_eq
      have hmut_o_all : MemMutRange m m5' fr.offsBid 0 32 :=
        (hmut_o1.widen (by omega) (by change 0 + _ ≤ 32; omega)).trans hmut5
      have hf_m5 : lenFn prog.tags m5' ctx.lb ctx.loff ctx.codesVal.toNat = ctx.f :=
        lenFn_eq_of_read_eq fun i hi => (fr.read_lens heff5 hi).trans (ctx.f_spec hi).1.symm
      let rv_l5 : TableRegVals := { rv_s2 with v_len := .int .u32 (BitVec.ofNat 32 15) }
      -- [37] Loop 6: `for (sym = 0; sym < codes; sym++) if (lens[sym] != 0) work[offs[lens[sym]]++] = (unsigned short)sym;`
      change vcStmtListGen _ _ _ _ _ _ _
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_l5,
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m5', os⟩ _
      rw [vcStmtListGen_cons_mk]
      apply vcStmtGen_forLoop_intro
      · dsimp only [rv_l5, rv_s2]; vc_tstep; vc_bind
        refine ⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
          ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid, rv_l5, 0,
          rfl, rfl, rfl, rfl, rfl, by omega, ?_,
          (LocalEffect.refl m5' os).mono (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
            (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => False.elim h) (fun _ h => False.elim h),
          ?_, ?_⟩
        · simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
            decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]; exact (Nat.sub_zero _).symm
        · intro l hl1 hl15; rw [hf_m5]; simpa [cnt, fl] using hoffs_inv l hl1 hl15
        · intro l _ _ j hj; rw [hf_m5] at hj; simp [cnt, fl] at hj
      · rintro n6 s6 ⟨tc', cv', lb', tpb', bpb', wb', loff', tpo', bpo', woff',
          hb', cb', ob', rv', sym, hs0r, hs0s, hos6, hst6, hr6, hsym_le, hn6, heff_l6, hoffs6, hwork6⟩
        rcases mkTableStack_inj hs0s.symm with ⟨rfl, rfl, rfl⟩
        rcases mkTableRegs_inj hs0r.symm with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        cases s6 with | mk regs6 stk6 m6' os6' =>
        dsimp only at hos6 hst6 hr6 heff_l6 hoffs6 hwork6; cases hos6; subst hst6 hr6
        rw [hf_m5] at hoffs6 hwork6
        have heff6 : fr.eff m6' := by
          have ht := (heff5.trans heff_l6).mono
            (mr2 := ctx.mutRanges) (mb2 := fr.stkSet) (a2 := fun _ => False)
            (fun b i hi => by
              rcases inMutRanges_append.mp hi with h | ⟨r, hr, rfl, h1, h2⟩
              · exact h
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
                dsimp only at h1 h2 ⊢
                exact (mem_mutRanges_wb (tpb := ctx.tpb) (bpb := ctx.bpb) (tb := ctx.tb) (wb := ctx.wb)
                  (tpo := ctx.tpo) (bpo := ctx.bpo) (toff := ctx.toff) (woff := ctx.woff) (cap := ctx.cap)
                  (Nat.le_refl _) (Nat.le_refl _)).2 i h1 h2)
            (fun b hb => by
              rcases touchesBlock_append.mp hb with h | ⟨r, hr, hrb⟩
              · exact h
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
                dsimp only at hrb; rw [← hrb]
                exact (mem_mutRanges_wb (tpb := ctx.tpb) (bpb := ctx.bpb) (tb := ctx.tb) (wb := ctx.wb)
                  (tpo := ctx.tpo) (bpo := ctx.bpo) (toff := ctx.toff) (woff := ctx.woff) (cap := ctx.cap)
                  (Nat.le_refl _) (Nat.le_refl _)).1)
            (fun b hb => by
              rcases hb with h | h | ⟨_, hf⟩
              · exact h
              · rw [h]; exact Or.inr (Or.inr rfl)
              · exact False.elim hf)
            (fun _ h => by rcases h with ⟨hf, _⟩ | hf <;> exact False.elim hf)
          simpa only [false_and, false_or] using ht
        have hlb_sl6 := fr.arraySlice_lb heff6
        have hoffs_sl6 := fr.arraySlice_offs heff6
        have hwb_sl6 := fr.arraySlice_wb heff6
        have hlb_blk6 : ∃ blk, m6'.blocks ctx.lb = some blk := by rcases hlb_sl6.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
        have hoffs_blk6 : ∃ blk, m6'.blocks fr.offsBid = some blk := by rcases hoffs_sl6.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
        have hwb_blk6 : ∃ blk, m6'.blocks ctx.wb = some blk := by rcases hwb_sl6.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
        have hcv_lt6 : ctx.codesVal.toNat < 2 ^ 32 := BitVec.isLt _
        have hcv_ofNat6 : BitVec.ofNat 32 ctx.codesVal.toNat = ctx.codesVal := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        have hcv_bits6 : Val.int .u32 ctx.codesVal = Val.int .u32 (BitVec.ofNat IntKind.u32.bits ctx.codesVal.toNat) := by
          rw [← val_u32_ofNat_eq, hcv_ofNat6]
        dsimp only [mkTableRegs, rv_l5, rv_s2]; rw [hcv_bits6]; vc_tstep; vc_split
        · intro hlt_c
          have hsym_lt : sym < ctx.codesVal.toNat := by
            simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show sym < 2 ^ 32 by omega),
              Nat.mod_eq_of_lt hcv_lt6] at hlt_c
            omega
          let l0 := ctx.f sym
          have hl0_15 : l0 ≤ 15 := by have := (ctx.f_spec hsym_lt).2; split at this <;> omega
          have hadd_l := evalPtrAdd_u16 (cfg := zlibPointerConfig) hlb_sl6 (show sym ≤ ctx.codesVal.toNat by omega)
          have hrd_l := fr.read_lens heff6 hsym_lt
          unfold vcStmtGen
          simp only [vcExprR_binary_mk, vcExprR_index_mk, vcExprR_var_mk, vcExprR_lit_mk,
            vcVarCont_some,
            RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
            decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay,
            List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
            vcReadHeapPlace, isNonAggRvalTy, valAsInt_u32_bits sym (by omega), hadd_l, hlb_blk6,
            hrd_l, Sem.ofIntCast, vcBinary_u16_ne_zero (v := ctx.f sym) (by omega)]
          vc_split
          · -- `lens[sym] != 0`: `work[offs[lens[sym]]++] = (unsigned short)sym;`
            intro hl0_ne0
            have hl0_1 : 1 ≤ l0 := by omega
            let pos := Tc ctx.f ctx.codesVal.toNat (l0 - 1) + cnt ctx.f sym l0
            have hcnt_lt : cnt ctx.f sym l0 < cnt ctx.f ctx.codesVal.toNat l0 := by
              have hstep := cnt_step (f := ctx.f) l0 sym
              have hmono := cnt_mono (f := ctx.f) (l := l0) (show sym + 1 ≤ ctx.codesVal.toNat by omega)
              simp only [show ctx.f sym = l0 from rfl, ↓reduceIte] at hstep; omega
            have hpos_lt : pos < 288 := by
              have hts := Tc_succ' (f := ctx.f) (n := ctx.codesVal.toNat) hl0_1
              have htle := Tc_le (f := ctx.f) l0 ctx.codesVal.toNat
              dsimp only [pos]; omega
            have hadd_o := evalPtrAdd_u16 (cfg := zlibPointerConfig) hoffs_sl6 (show ctx.f sym ≤ 16 by omega)
            have hrd_o : Sem.readVal prog.tags m6' fr.offsBid (Int64.ofInt ((0 : Int64).toInt + 2 * (ctx.f sym : Int))) (.int .u16) =
                some (.int .u16 (BitVec.ofNat 16 pos)) := hoffs6 l0 hl0_1 hl0_15
            obtain ⟨m7', hwr_o, _, hmut_o, hrd_o', hpres_o⟩ :=
              arraySlice_write_u16 hoffs_sl6 (show l0 < 16 by omega) (BitVec.ofNat 16 (pos + 1))
            have hwr_o_i32 : Sem.writeVal m6' fr.offsBid (Int64.ofInt ((0 : Int64).toInt + 2 * (ctx.f sym : Int)))
                (.int .u16) (.int .i32 (BitVec.ofInt IntKind.i32.bits ((pos : Int) + 1))) = some m7' := by
              rw [writeVal_u16_of_i32]
              have hbv : BitVec.ofInt IntKind.u16.bits (BitVec.ofInt IntKind.i32.bits ((pos : Int) + 1)).toInt =
                  BitVec.ofNat 16 (pos + 1) := by
                simpa [Int.natCast_add] using bv16_ofInt_i32_bits_toInt (n := pos + 1) (by omega)
              rw [hbv]; exact hwr_o
            have hwb_sl7 : ArraySlice prog.tags m7' ctx.wb ctx.woff (.int .u16) 288 true :=
              hwb_sl6.of_blocks_eq (hmut_o.2.1 ctx.wb hoffs_ne_wb.symm)
            have hwb_blk7 : ∃ blk, m7'.blocks ctx.wb = some blk := by
              rcases hwb_sl7.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
            have hadd_w := evalPtrAdd_u16 (cfg := zlibPointerConfig) hwb_sl7 (show pos ≤ 288 by omega)
            obtain ⟨m8', hwr_w, _, hmut_w, hrd_w, hpres_w⟩ :=
              arraySlice_write_u16 hwb_sl7 (show pos < 288 by omega) (BitVec.ofNat 16 sym)
            have hwr_w' : Sem.writeVal m7' ctx.wb (Int64.ofInt (ctx.woff.toInt + 2 * (pos : Int))) (.int .u16)
                (.int .u16 (BitVec.ofNat IntKind.u16.bits sym)) = some m8' := hwr_w
            unfold vcStmtGen
            rw [vcExprDiscard_assign_index_mk]
            simp only [vcExprL_index_mk, vcExprR_incDec_index_mk, vcExprR_index_mk, vcExprR_var_mk, vcExprR_cast_mk,
              vcVarCont_some, vcVarCont_none, valScalarTyped_int_eq,
              RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
              decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay,
              List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
              vcReadHeapPlace, isNonAggRvalTy, valAsInt_u32_bits sym (by omega), hadd_l, hlb_blk6,
              hrd_l, valAsInt_u16 (ctx.f sym) (by omega), hadd_o, vcIncDecPlaceFinish, hoffs_blk6, hrd_o,
              vcBinary_u16_add_one (v := pos) (by omega), hwr_o_i32, valAsInt_u16 pos (by omega), hadd_w,
              isAggTy, Bool.false_eq_true, vcCast_int, vcPureCast_u16_of_u32 (n := sym) (by omega), vcPureCast_u16_of_u16,
              vcAssignPlaceFinish, Sem.assignOpToBin?, hwb_blk7, hwr_w']
            refine ⟨(fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact Or.inl hoffs_ne_wb), ?_⟩
            vc_tstep; vc_bind
            have heff_l6' : LocalEffect m5' m8' os os
                [(ctx.wb, ctx.woff.toInt.toNat, ctx.woff.toInt.toNat + 2 * 288)]
                (fun b => b = fr.offsBid) (fun _ => False) (fun _ => False) :=
              (heff_l6.step_memMutRange_gen hmut_o (by rcases hoffs_blk6 with ⟨bk, hb⟩; rw [hb]; rfl) (Or.inl rfl)).step_memMutRange_gen
                hmut_w (by rcases hwb_blk7 with ⟨bk, hb⟩; rw [hb]; rfl)
                (Or.inr ⟨⟨_, List.mem_cons_self .., rfl⟩,
                  fun i h1 h2 => ⟨_, List.mem_cons_self .., rfl, by dsimp only; omega, by dsimp only; omega⟩⟩)
            have hsym1_mod := bv32_bits_add_one (show sym + 1 < 2 ^ 32 by omega)
            refine ⟨?_, ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
              ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid, rv_l5, sym + 1,
              by rw [← hcv_bits6]; rfl, rfl, rfl, rfl, by rw [hsym1_mod, ← hcv_bits6]; rfl, by omega, ?_, heff_l6', fun l hl1 hl15 => ?_, fun l hl1 hl15 j hj => ?_⟩
            · rw [hsym1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
                Nat.mod_eq_of_lt (show sym + 1 < 2 ^ 32 by omega), Nat.mod_eq_of_lt hcv_lt6]; omega
            · rw [hsym1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
                Nat.mod_eq_of_lt (show sym + 1 < 2 ^ 32 by omega), Nat.mod_eq_of_lt hcv_lt6]
            · rw [hf_m5, cnt_step]
              unfold readU16At
              rw [readVal_eq_of_blocks_eq prog.tags (hmut_w.2.1 fr.offsBid hoffs_ne_wb)]
              by_cases hll0 : l = l0
              · subst hll0; rw [ite_eq_left rfl]; exact hrd_o'
              · have hne : ctx.f sym ≠ l := fun h => hll0 h.symm
                rw [ite_eq_right hne, Nat.add_zero]
                rw [hpres_o l (by omega) hll0]; exact hoffs6 l hl1 hl15
            · revert hj; dsimp only; rw [hf_m5]; intro hj
              by_cases hll0 : l = l0
              · subst hll0
                have hfl_s := fl_succ (f := ctx.f) l0 sym
                simp only [show ctx.f sym = l0 from rfl, ↓reduceIte] at hfl_s
                have hcnt_s : cnt ctx.f (sym + 1) l0 = cnt ctx.f sym l0 + 1 := by
                  rw [cnt_step]; simp [l0]
                by_cases hj_last : j = cnt ctx.f sym l0
                · subst hj_last
                  have hge : (fl ctx.f l0 sym).length ≤ cnt ctx.f sym l0 := Nat.le_refl _
                  have hget : (fl ctx.f l0 (sym + 1))[cnt ctx.f sym l0]'hj = sym := by
                    simp [hfl_s, cnt]
                  rw [hget]; exact hrd_w
                · have hj_old : j < cnt ctx.f sym l0 := by omega
                  have hne_pos : Tc ctx.f ctx.codesVal.toNat (l0 - 1) + j ≠ pos := by dsimp only [pos]; omega
                  have hget : (fl ctx.f l0 (sym + 1))[j]'hj = (fl ctx.f l0 sym)[j]'hj_old := by
                    simp [hfl_s, List.getElem_append_left hj_old]
                  rw [hget]; unfold readU16At
                  have hidx_lt : Tc ctx.f ctx.codesVal.toNat (l0 - 1) + j < 288 := by omega
                  rw [hpres_w _ hidx_lt hne_pos, readVal_eq_of_blocks_eq prog.tags (hmut_o.2.1 ctx.wb hoffs_ne_wb.symm)]
                  exact hwork6 l0 hl1 hl15 j hj_old
              · have hne : ctx.f sym ≠ l := fun h => hll0 h.symm
                have hfl_s : fl ctx.f l (sym + 1) = fl ctx.f l sym := by
                  rw [fl_succ]; simp [hne]
                have hj_old : j < cnt ctx.f sym l := by unfold cnt at hj ⊢; rw [hfl_s] at hj; exact hj
                have hget : (fl ctx.f l (sym + 1))[j]'hj = (fl ctx.f l sym)[j]'hj_old := by
                  simp [hfl_s]; rfl
                have hne_pos : Tc ctx.f ctx.codesVal.toNat (l - 1) + j ≠ pos := by
                  dsimp only [pos]
                  have h1 := Tc_succ' (f := ctx.f) (n := ctx.codesVal.toNat) hl1
                  have h2 := Tc_succ' (f := ctx.f) (n := ctx.codesVal.toNat) hl0_1
                  by_cases hlt : l < l0
                  · have hm := Tc_mono (f := ctx.f) (n := ctx.codesVal.toNat) (show l ≤ l0 - 1 by omega)
                    have hcm := cnt_mono (f := ctx.f) (l := l) (show sym ≤ ctx.codesVal.toNat by omega)
                    omega
                  · have hm := Tc_mono (f := ctx.f) (n := ctx.codesVal.toNat) (show l0 ≤ l - 1 by omega)
                    omega
                have hidx_lt : Tc ctx.f ctx.codesVal.toNat (l - 1) + j < 288 := by
                  have h1 := Tc_succ' (f := ctx.f) (n := ctx.codesVal.toNat) hl1
                  have h2 := Tc_le (f := ctx.f) l ctx.codesVal.toNat
                  have hcm := cnt_mono (f := ctx.f) (l := l) (show sym ≤ ctx.codesVal.toNat by omega)
                  omega
                rw [hget]; unfold readU16At
                rw [hpres_w _ hidx_lt hne_pos, readVal_eq_of_blocks_eq prog.tags (hmut_o.2.1 ctx.wb hoffs_ne_wb.symm)]
                exact hwork6 l hl1 hl15 j hj_old
          · -- `lens[sym] == 0`: skip and `sym++`
            intro hl0_z
            have hl0_eq0 : ctx.f sym = 0 := by omega
            vc_tstep; vc_bind
            have hsym1_mod := bv32_bits_add_one (show sym + 1 < 2 ^ 32 by omega)
            refine ⟨?_, ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
              ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid, rv_l5, sym + 1,
              by rw [← hcv_bits6]; rfl, rfl, rfl, rfl, by rw [hsym1_mod, ← hcv_bits6]; rfl, by omega, ?_, heff_l6, fun l hl1 hl15 => ?_, fun l hl1 hl15 j hj => ?_⟩
            · rw [hsym1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
                Nat.mod_eq_of_lt (show sym + 1 < 2 ^ 32 by omega), Nat.mod_eq_of_lt hcv_lt6]; omega
            · rw [hsym1_mod]; simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, IntKind.bits,
                Nat.mod_eq_of_lt (show sym + 1 < 2 ^ 32 by omega), Nat.mod_eq_of_lt hcv_lt6]
            · rw [hf_m5, cnt_step]; rw [hl0_eq0, ite_eq_right (show (0 : Nat) ≠ l by omega), Nat.add_zero]
              exact hoffs6 l hl1 hl15
            · revert hj; dsimp only; rw [hf_m5]; intro hj
              have hfl_s : fl ctx.f l (sym + 1) = fl ctx.f l sym := by
                rw [fl_succ]; simp [hl0_eq0, show (0 : Nat) ≠ l by omega]
              have hj_old : j < cnt ctx.f sym l := by unfold cnt at hj ⊢; rw [hfl_s] at hj; exact hj
              have hget : (fl ctx.f l (sym + 1))[j]'hj = (fl ctx.f l sym)[j]'hj_old := by simp [hfl_s]; rfl
              rw [hget]; exact hwork6 l hl1 hl15 j hj_old
        · -- Loop 6 exit (`sym = codes`): proceed to `[38] switch (type)` and setup `[39..48]`
          intro hge_c
          have hsym_eq : sym = ctx.codesVal.toNat := by
            simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show sym < 2 ^ 32 by omega),
              Nat.mod_eq_of_lt hcv_lt6] at hge_c
            omega
          subst hsym_eq
          rw [← hcv_bits6]
          -- Extract `work[i] = wsAux[i]` via `work_eq_wsAux_of_buckets`
          let wFn : Nat → Nat := fun i =>
            match Sem.readVal prog.tags m6' ctx.wb (Int64.ofInt (ctx.woff.toInt + 2 * i)) (.int .u16) with
            | some (.int .u16 v) => v.toNat
            | _ => 0
          have hwork_ws : ∀ i < Tc ctx.f ctx.codesVal.toNat 15,
              let w := (wsAux ctx.f ctx.codesVal.toNat 15).getD i 0
              readU16At prog.tags m6' ctx.wb ctx.woff i w ∧ w < ctx.codesVal.toNat ∧
              ctx.f w = lenAt ctx.f ctx.codesVal.toNat i := by
            have hbuckets : ∀ l, 1 ≤ l → l ≤ MAXBITS → ∀ j (hj : j < cnt ctx.f ctx.codesVal.toNat l),
                wFn (Tc ctx.f ctx.codesVal.toNat (l - 1) + j) = (fl ctx.f l ctx.codesVal.toNat)[j]'hj := by
              intro l hl1 hl15 j hj
              have hrd := hwork6 l hl1 hl15 j hj
              have hmem := List.getElem_mem hj
              have hlt := (mem_fl.mp hmem).1
              dsimp only [wFn]; unfold readU16At at hrd; rw [hrd]
              exact Nat.mod_eq_of_lt (by omega)
            have hws := work_eq_wsAux_of_buckets hbuckets
            intro i hi
            obtain ⟨hweq, hwn, hfw⟩ := hws i hi
            refine ⟨?_, hweq ▸ hwn, hweq ▸ hfw⟩
            obtain ⟨hl1, hl15⟩ := lenAt_bounds (f := ctx.f) (n := ctx.codesVal.toNat) hi
            have hblk := (lenAt_eq_iff (f := ctx.f) (n := ctx.codesVal.toNat) hl1 hl15 hi).mp rfl
            have hts := Tc_succ' (f := ctx.f) (n := ctx.codesVal.toNat) hl1
            let l := lenAt ctx.f ctx.codesVal.toNat i
            let j := i - Tc ctx.f ctx.codesVal.toNat (l - 1)
            have hj : j < cnt ctx.f ctx.codesVal.toNat l := by dsimp only [l, j]; omega
            have hi_eq : Tc ctx.f ctx.codesVal.toNat (l - 1) + j = i := by dsimp only [l, j]; omega
            have hrd := hwork6 l hl1 hl15 j hj
            rw [hi_eq] at hrd
            have hfl_eq : (fl ctx.f l ctx.codesVal.toNat)[j]'hj = (wsAux ctx.f ctx.codesVal.toNat 15).getD i 0 := by
              change (fl ctx.f l ctx.codesVal.toNat)[j]'hj = (wsAux ctx.f ctx.codesVal.toNat MAXBITS).getD i 0
              rw [← hweq, ← hi_eq]; exact (hbuckets l hl1 hl15 j hj).symm
            rwa [hfl_eq] at hrd
          -- Preserve `count`, `here`, `*table`, `*bits` into `m6'`
          have hcnts6 : ∀ l, 1 ≤ l → l ≤ 15 →
              readU16At prog.tags m6' fr.countBid 0 l (cnt ctx.f ctx.codesVal.toNat l) := fun l _ hl15 => by
            unfold readU16At
            have hnt : ¬ TouchesBlock [(ctx.wb, ctx.woff.toInt.toNat, ctx.woff.toInt.toNat + 2 * 288)] fr.countBid := by
              rintro ⟨r, hr, hrb⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
              exact hwb_ne_cnt hrb
            have hcb : (m5'.blocks fr.countBid).isSome = true := by
              rcases hcnt_sl5.blkProps with ⟨bk, hb, _⟩; simp [hb]
            rw [readVal_eq_of_blocks_eq prog.tags (heff_l6.2.2.1 fr.countBid hcb hnt fr.hcount_ne_offs id)]
            exact hcnts5 l hl15
          have hhere6 : StructAt prog.tags m6' fr.hereBid 0 codeCTySchema true FieldVals.empty := by
            have hhere5 : StructAt prog.tags m5' fr.hereBid 0 codeCTySchema true FieldVals.empty :=
              hhere.of_blocks_eq (hmut_o_all.2.1 fr.hereBid fr.hhere_ne_offs)
            have hnt : ¬ TouchesBlock [(ctx.wb, ctx.woff.toInt.toNat, ctx.woff.toInt.toNat + 2 * 288)] fr.hereBid := by
              rintro ⟨r, hr, hrb⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
              exact hwb_ne_here hrb
            have hhb : (m5'.blocks fr.hereBid).isSome = true := by rcases hhere5.cell with ⟨bk, hb, _⟩; simp [hb]
            exact hhere5.of_blocks_eq (heff_l6.2.2.1 fr.hereBid hhb hnt fr.hhere_ne_offs id)
          have htp6 : Sem.readVal prog.tags m6' ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) := by
            have htp5 : Sem.readVal prog.tags m5' ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) :=
              (readVal_tpb_of_memMut_ne hmut_o_all hoffs_ne_tp.symm).trans htp
            rcases (fr.typedCell_tpb heff5) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
            injection hpt with h1 h2; subst h1 h2
            have htpinB := inBounds_iff.mp htpin
            have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
            rw [hsz8] at htpinB
            have hdisj : ∀ i, ctx.tpo.toInt.toNat ≤ i → i < ctx.tpo.toInt.toNat + sizeofTy prog.tags huffCodeCTy.ptr →
                ¬ InMutRanges [(ctx.wb, ctx.woff.toInt.toNat, ctx.woff.toInt.toNat + 2 * 288)] ctx.tpb i := by
              intro i h1 h2 ⟨r, hr, hrb, hlo, hhi⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only at hrb hlo hhi
              rw [hsz8] at h2
              rcases ctx.hdisj_tp_wb with hne | hlt | hgt
              · exact hne hrb.symm
              · have := (inBounds_iff.mp ctx.hwb_inB).1; omega
              · have := (inBounds_iff.mp ctx.hwb_inB).1; omega
            rw [readVal_eq_of_localEffect_disj heff_l6 htpbk hoffs_ne_tp.symm htpinB.1 (by rw [hsz8]; exact htpinB.2) hdisj]
            exact htp5
          have hbp6 : Sem.readVal prog.tags m6' ctx.bpb ctx.bpo (.int .u32) =
              some (.int .u32 (BitVec.ofNat 32 ctx.root0)) := by
            have hbp5 : Sem.readVal prog.tags m5' ctx.bpb ctx.bpo (.int .u32) =
                some (.int .u32 (BitVec.ofNat 32 ctx.root0)) :=
              (readVal_bpb_of_memMut_ne hmut_o_all hoffs_ne_bp.symm).trans hbp
            rcases (fr.typedCell_bpb heff5) with ⟨_, _, bpbk, hpt, hbpbk, _, hbpin, _⟩
            injection hpt with h1 h2; subst h1 h2
            have hbpinB := inBounds_iff.mp hbpin
            have hsz4 : sizeofTy prog.tags (.int .u32) = 4 := by rw [sizeofTy_int]; rfl
            rw [hsz4] at hbpinB
            have hdisj : ∀ i, ctx.bpo.toInt.toNat ≤ i → i < ctx.bpo.toInt.toNat + sizeofTy prog.tags (.int .u32) →
                ¬ InMutRanges [(ctx.wb, ctx.woff.toInt.toNat, ctx.woff.toInt.toNat + 2 * 288)] ctx.bpb i := by
              intro i h1 h2 ⟨r, hr, hrb, hlo, hhi⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only at hrb hlo hhi
              rw [hsz4] at h2
              rcases ctx.hdisj_bp_wb with hne | hlt | hgt
              · exact hne hrb.symm
              · have := (inBounds_iff.mp ctx.hwb_inB).1; omega
              · have := (inBounds_iff.mp ctx.hwb_inB).1; omega
            rw [readVal_eq_of_localEffect_disj heff_l6 hbpbk hoffs_ne_bp.symm hbpinB.1 (by rw [hsz4]; exact hbpinB.2) hdisj]
            exact hbp5
          -- Helper for post-switch (`[39..48]`): `huff = 0; ...; mask = used - 1; if (used > ENOUGH_*) return 1;`
          have after_switch : ∀ (matchV : Nat) (baseV extraV : Val),
              (ctx.typeCode.toNat = 0 → matchV = 20) →
              (ctx.typeCode.toNat = 1 → matchV = 257 ∧ baseV = .ptr ctx.b_lb 0 ∧ extraV = .ptr ctx.b_le 0) →
              (ctx.typeCode.toNat = 2 → matchV = 0 ∧ baseV = .ptr ctx.b_db 0 ∧ extraV = .ptr ctx.b_de 0) →
              vcStmtListGen true prog zlibPointerConfig
                (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
                (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
                ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
                  ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
                  { rv_l5 with
                    v_sym := .int .u32 ctx.codesVal,
                    v_base := baseV, v_extra := extraV,
                    v_match := .int .u32 (BitVec.ofNat 32 matchV) },
                 mkTableStack fr.hereBid fr.countBid fr.offsBid, m6', os⟩
                (((inflateTableBodyList prog).drop 39).take 10) := by
            intro matchV baseV extraV hm0 hm1 hm2
            dsimp only [inflateTableBodyList, inftreesTU_fn_inflate_table, inflateTableAnnCfg,
              annotateCStmtAux, annotateCStmtListAux, List.append, List.contains, List.elem, List.any,
              List.drop, List.take]
            have htp_blk6 : ∃ blk, m6'.blocks ctx.tpb = some blk := by
              rcases (fr.typedCell_tpb heff6) with ⟨_, _, bk, hpt, hb, _⟩
              injection hpt with h1 _; subst h1; exact ⟨bk, hb⟩
            have hpow_r_le : 2 ^ root ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
            have hpow_r_pos : 1 ≤ 2 ^ root := Nat.two_pow_pos root
            dsimp only [rv_l5, rv_s2]
            -- [39] `huff = 0;` [40] `sym = 0;` [41] `len = min;`
            rw [vcStmtListGen_cons_mk]; vc_tstep; vc_bind
            rw [vcStmtListGen_cons_mk]; vc_tstep; vc_bind
            rw [vcStmtListGen_cons_mk]; vc_tstep; vc_bind
            -- [42] `next = *table;`
            have htp6' : Sem.readVal prog.tags m6' ctx.tpb ctx.tpo codeCTy.ptr = some (.ptr ctx.tb ctx.toff) := htp6
            rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
            simp only [vcExprR_deref_mk, vcExprR_var_mk, vcVarCont_some,
              vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
              valScalarTyped_ptr_eq,
              RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
              decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
              List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
              vcReadDerefPlace, isNonAggRvalTy, htp_blk6, htp6', Sem.assignOpToBin?,
              vcCast_ptr, vcPureCast_ptr]
            vc_bind
            -- [43] `curr = root;` [44] `drop = 0;`
            rw [vcStmtListGen_cons_mk]; vc_tstep; vc_bind
            rw [vcStmtListGen_cons_mk]; vc_tstep; vc_bind
            -- [45] `low = (unsigned)(-1);`
            have hun_m1 : vcUnBody .neg .i32 (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 1))
                (BitVec.ofInt IntKind.i32.bits 1 == 0) =
                (True, .int .i32 (BitVec.ofInt IntKind.i32.bits (-1)), .int .i32) := by
              unfold vcUnBody valIntNum
              have hr : IntKind.i32.inRange (-1) = true := by decide
              have h1 : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := by decide
              simp only [IntKind.signed, ↓reduceIte, h1, hr, true_implies]
            have hpc_m1 : vcPureCast? (.int .u32) (.int .i32 (BitVec.ofInt IntKind.i32.bits (-1))) =
                some (.int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ 32 - 1))) := rfl
            rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
            simp only [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_unary_mk, vcExprR_lit_mk,
              vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
              vcUnary_int_mk, promote_i32, hun_m1,
              RegEnv.lookup, RegEnv.set, string_beq_eq_decide, String.reduceEq,
              decide_false, decide_true, ↓reduceIte, CTy.isConst,
              List.not_mem_nil, not_false_eq_true, reduceCtorEq, true_and,
              Sem.ofIntCast, Sem.assignOpToBin?, vcCast_int, hpc_m1, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
            vc_bind
            -- [46] `used = 1U << root;`
            rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
            simp only [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_var_mk, vcVarCont_some,
              vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
              RegEnv.lookup, RegEnv.set, string_beq_eq_decide, String.reduceEq,
              decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
              List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
              Sem.ofIntCast, vcBinary_u32_shl_one (show root < 32 by omega),
              Sem.assignOpToBin?, vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
            vc_bind
            -- [47] `mask = used - 1;`
            rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
            simp only [vcExprR_binary_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some,
              vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
              RegEnv.lookup, RegEnv.set, string_beq_eq_decide, String.reduceEq,
              decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
              List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
              Sem.ofIntCast, vcBinary_u32_sub_i32_one hpow_r_pos (by omega),
              Sem.assignOpToBin?, vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
            vc_bind
            -- Helper for returning `1` from `m6'`
            have ret_pos1 : k.onReturn (.int .i32 (BitVec.ofInt 32 1))
                (m6'.freeStack [fr.offsBid, fr.countBid, fr.hereBid]) os := by
              apply hk_ret
              have hexit_eff := fr.to_exit_eff heff6
              have hfree_eq : m6'.freeStack [fr.offsBid, fr.countBid, fr.hereBid] =
                  dropBlks m6' [fr.offsBid, fr.countBid, fr.hereBid] := by
                have hstk_cur : ∀ b ∈ ([fr.offsBid, fr.countBid, fr.hereBid] : List BlockId),
                    ∃ blk, m6'.blocks b = some blk ∧ blk.kind = .stack := by
                  intro b hb
                  obtain ⟨blk0, hb0, hk0⟩ := fr.hslot.is_stack b hb
                  have hmb : fr.stkSet b := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                    rcases hb with rfl | rfl | rfl <;> simp [TableFrame.stkSet]
                  obtain ⟨blk', hb', hmeta, _⟩ := heff6.2.2.2.1 b blk0 hb0 (Or.inr hmb) id
                  exact ⟨blk', hb', hmeta.2.2.2.1.trans hk0⟩
                cases m6' with
                | mk blks nb frs =>
                  simp only [Mem.freeStack, dropBlks]; congr 1; funext b
                  by_cases hm : b ∈ ([fr.offsBid, fr.countBid, fr.hereBid] : List BlockId)
                  · obtain ⟨blk, hb, hk⟩ := hstk_cur b hm; dsimp only at hb; simp [hm, hb, hk]
                  · simp [hm]
              have htp_ret : Sem.readVal prog.tags (m6'.freeStack [fr.offsBid, fr.countBid, fr.hereBid])
                  ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) := by
                rw [hfree_eq, readVal_eq_of_blocks_eq prog.tags
                  (dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.htpb_blk))]
                exact htp6
              have hbp_ret : Sem.readVal prog.tags (m6'.freeStack [fr.offsBid, fr.countBid, fr.hereBid])
                  ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0)) := by
                rw [hfree_eq, readVal_eq_of_blocks_eq prog.tags
                  (dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.hbpb_blk))]
                exact hbp6
              exact ctx.post_err_of_exit (r := BitVec.ofInt 32 1) (Or.inr (by decide)) hexit_eff htp_ret hbp_ret
            -- [48] `if ((type == LENS && used > ENOUGH_LENS) || (type == DISTS && used > ENOUGH_DISTS)) return 1;`
            rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
            have hlens_lu := fnStatics_lookup_enum_none ctx (name := "LENS")
              (by decide) (by decide) (by decide) (by decide) (by decide)
            have hdists_lu := fnStatics_lookup_enum_none ctx (name := "DISTS")
              (by decide) (by decide) (by decide) (by decide) (by decide)
            have hlens_en : Sem.enumConst? prog.tags "LENS" = some 1 := ctx.h.prog_tags_eq ▸ enumConst_LENS
            have hdists_en : Sem.enumConst? prog.tags "DISTS" = some 2 := ctx.h.prog_tags_eq ▸ enumConst_DISTS
            let s_post2 : SymState :=
              ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
                ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
                { v_len := .int .u32 (BitVec.ofNat 32 mn),
                  v_sym := .int .u32 (BitVec.ofNat 32 0),
                  v_min := .int .u32 (BitVec.ofNat 32 mn),
                  v_max := .int .u32 (BitVec.ofNat 32 mx),
                  v_root := .int .u32 (BitVec.ofNat 32 root),
                  v_curr := .int .u32 (BitVec.ofNat 32 root),
                  v_drop := .int .u32 (BitVec.ofNat 32 0),
                  v_left := .int .i32 (BitVec.ofInt 32 leftVal),
                  v_used := .int .u32 (BitVec.ofNat 32 (2 ^ root)),
                  v_huff := .int .u32 (BitVec.ofNat 32 0),
                  v_incr := .undef,
                  v_fill := .undef,
                  v_low := .int .u32 (BitVec.ofNat 32 (2 ^ 32 - 1)),
                  v_mask := .int .u32 (BitVec.ofNat 32 (2 ^ root - 1)),
                  v_next := .ptr ctx.tb ctx.toff,
                  v_base := baseV,
                  v_extra := extraV,
                  v_match := .int .u32 (BitVec.ofNat 32 matchV) },
               mkTableStack fr.hereBid fr.countBid fr.offsBid, m6', os⟩
            have finish_s2 : (ctx.typeCode.toNat = 1 → 2 ^ root ≤ 1332) →
                (ctx.typeCode.toNat = 2 → 2 ^ root ≤ 400) →
                k.normal s_post2 := by
              intro h1_le h2_le
              apply hk_norm
              refine ⟨fr, mn, mx, root, matchV, leftVal, baseV, extraV, rfl, rfl, rfl, heff6,
                hmn1, hmn_r, hr_mx, hmx15, hr_r0, hr_clamp, ?_, ?_, ?_, hT_pos, hmn_eq, hmx_eq, hfits, hcase,
                hcnts6, hwork_ws, hhere6, htp6, hbp6⟩
              · intro htc0
                have hmx7 := hmx_c7 htc0
                have hpow7 : 2 ^ root ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
                exact ⟨hmx7, by omega, hm0 htc0⟩
              · intro htc1; obtain ⟨a, b, c⟩ := hm1 htc1; exact ⟨h1_le htc1, a, b, c⟩
              · intro htc2; obtain ⟨a, b, c⟩ := hm2 htc2; exact ⟨h2_le htc2, a, b, c⟩
            have hsc_ct : isScalarPlaceTy codetypeTy = true := by decide
            have hdec_ct : codetypeTy.decay = .int .u32 := rfl
            rw [vcExprR_logOr_mk, vcExprR_paren_mk, vcExprR_logAnd_mk, vcExprR_binary_mk, vcExprR_var_mk]
            simp only [RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
              decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
            rw [vcVarCont_some]
            simp only [hsc_ct, hdec_ct, List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and]
            rw [vcExprR_var_mk]
            simp only [RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
              decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [vcVarCont_none]
            simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_false,
              hlens_lu, hlens_en, Sem.ofIntCast]
            apply (vcBinary_u32_eq_i32 (b := 1) (by omega) (by omega)).mpr
            vc_split
            · intro htc1
              simp only [vcExprR_binary_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some,
                isScalarPlaceTy, CTy.unqual, CTy.decay,
                RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
                List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
                Sem.ofIntCast, vcBinary_u32_gt_i32 (a := 2 ^ root) (b := 1332) (by omega) (by omega) (by omega)]
              vc_split
              · intro _
                rw [vcStmtGen_returnStmt_some_mk]
                simp only [vcExprR_lit_mk, Sem.ofIntCast, vcCast_int, vcPureCast_i32_of_i32]
                exact ret_pos1
              · intro hle_1332
                rw [vcExprR_paren_mk, vcExprR_logAnd_mk, vcExprR_binary_mk, vcExprR_var_mk]
                simp only [RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                  decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
                rw [vcVarCont_some]
                simp only [hsc_ct, hdec_ct, List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and]
                rw [vcExprR_var_mk]
                simp only [RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                  decide_false, Bool.false_eq_true, ↓reduceIte]
                rw [vcVarCont_none]
                simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_false,
                  hdists_lu, hdists_en, Sem.ofIntCast]
                apply (vcBinary_u32_eq_i32 (b := 2) (by omega) (by omega)).mpr
                vc_split
                · intro htc2; omega
                · intro _; exact finish_s2 (fun _ => by omega) (fun h => by omega)
            · intro htc_ne1
              rw [vcExprR_paren_mk, vcExprR_logAnd_mk, vcExprR_binary_mk, vcExprR_var_mk]
              simp only [RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
              rw [vcVarCont_some]
              simp only [hsc_ct, hdec_ct, List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and]
              rw [vcExprR_var_mk]
              simp only [RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [vcVarCont_none]
              simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_false,
                hdists_lu, hdists_en, Sem.ofIntCast]
              apply (vcBinary_u32_eq_i32 (b := 2) (by omega) (by omega)).mpr
              vc_split
              · intro htc2
                simp only [vcExprR_binary_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some,
                  isScalarPlaceTy, CTy.unqual, CTy.decay,
                  RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
                  decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
                  List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
                  Sem.ofIntCast, vcBinary_u32_gt_i32 (a := 2 ^ root) (b := 400) (by omega) (by omega) (by omega)]
                vc_split
                · intro _
                  rw [vcStmtGen_returnStmt_some_mk]
                  simp only [vcExprR_lit_mk, Sem.ofIntCast, vcCast_int, vcPureCast_i32_of_i32]
                  exact ret_pos1
                · intro hle_400
                  exact finish_s2 (fun h => by omega) (fun _ => by omega)
              · intro htc_ne2
                exact finish_s2 (fun h => by omega) (fun h => by omega)
          -- [38] `switch (type)`
          rw [vcStmtListGen_cons_mk]
          apply vcStmtGen_switch_some
          rw [vcExprR_var_mk]; unfold vcVarCont
          simp only [RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
            decide_false, decide_true, ↓reduceIte, List.not_mem_nil, not_false_eq_true,
            isScalarPlaceTy, codetypeTy, true_and]
          refine ⟨by decide, by simp, ?_⟩
          have htc_vai : Sem.valAsInt? (.int .u32 ctx.typeCode) = some (.u32, (ctx.typeCode.toNat : Int)) := by
            unfold Sem.valAsInt?; simp only [IntKind.signed, Bool.false_eq_true, ↓reduceIte]; rfl
          have htc_le := ctx.htc_le
          have hfs_unfold :
              (("dext", ctx.b_de, (CTy.int IntKind.u16).const_.array (some 32)) ::
                ("dbase", ctx.b_db, (CTy.int IntKind.u16).const_.array (some 32)) ::
                ("lext", ctx.b_le, (CTy.int IntKind.u16).const_.array (some 31)) ::
                ("lbase", ctx.b_lb, (CTy.int IntKind.u16).const_.array (some 31)) :: prog.globalEnv) =
              prog.fnStatics "inflate_table" ++ prog.globalEnv := by rw [ctx.hfnst]; rfl
          have h_exit_noop : ∀ (r r0 : RegEnv) (stk0 : Env), r.length = 24 → r0.length = 24 → stk0.length = 3 →
              ({ regs := r, stack := mkTableStack fr.hereBid fr.countBid fr.offsBid, mem := m6', os := os } : SymState).exitBlock
                r0.length stk0.length =
              ⟨r, mkTableStack fr.hereBid fr.countBid fr.offsBid, m6', os⟩ := fun r r0 stk0 hr hr0 hstk0 => by
            unfold SymState.exitBlock
            have hfl : (mkTableStack fr.hereBid fr.countBid fr.offsBid).length = 3 := rfl
            simp only [hr, hr0, hstk0, hfl, Nat.sub_self, List.drop_zero]
            cases m6'; simp [Mem.freeStack]
          rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with
            htc0 | htc1 | htc2
          · -- `case CODES` (0): `match = 20; break;`
            refine ⟨.u32, 0, by rw [htc_vai, htc0]; rfl, _, rfl, ?_⟩
            unfold vcStmtGen; rw [vcStmtListGen_cons_mk, vcStmtGen_nop_mk]; dsimp only
            rw [vcStmtListGen_cons_mk]; vc_tstep; vc_bind
            rw [vcStmtListGen_cons_mk, vcStmtGen_breakStmt_mk]; dsimp only
            rw [h_exit_noop _ _ _ rfl rfl rfl]
            have h20 : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 20).toInt = BitVec.ofNat 32 20 := rfl
            rw [h20]
            exact after_switch 20 .null .null (fun _ => rfl) (fun h => by omega) (fun h => by omega)
          · -- `case LENS` (1): `base = lbase; extra = lext; match = 257; break;`
            refine ⟨.u32, 1, by rw [htc_vai, htc1]; rfl, _, rfl, ?_⟩
            unfold vcStmtGen; rw [vcStmtListGen_cons_mk, vcStmtGen_nop_mk]; dsimp only
            -- `base = lbase;`
            rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
            simp only [vcExprR_var_mk, vcVarCont_none, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
              valScalarTyped_ptr_eq,
              RegEnv.lookup, RegEnv.set, List.lookup, string_beq_eq_decide, String.reduceEq,
              decide_false, decide_true, ↓reduceIte, CTy.unqual, CTy.decay, CTy.isConst,
              List.not_mem_nil, not_false_eq_true, reduceCtorEq, true_and,
              ctx.hfnst, List.cons_append, List.nil_append, vcReadHeapPlace,
              Sem.assignOpToBin?, vcCast_ptr, vcPureCast_ptr]
            vc_bind
            -- `extra = lext;`
            rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
            simp only [vcExprR_var_mk, vcVarCont_none, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
              valScalarTyped_ptr_eq,
              RegEnv.lookup, RegEnv.set, List.lookup, string_beq_eq_decide, String.reduceEq,
              decide_false, decide_true, ↓reduceIte, CTy.unqual, CTy.decay, CTy.isConst,
              List.not_mem_nil, not_false_eq_true, reduceCtorEq, true_and, vcReadHeapPlace,
              Sem.assignOpToBin?, vcCast_ptr, vcPureCast_ptr]
            vc_bind
            -- `match = 257; break;`
            rw [vcStmtListGen_cons_mk]; vc_tstep; vc_bind
            rw [vcStmtListGen_cons_mk, vcStmtGen_breakStmt_mk]; dsimp only
            rw [hfs_unfold, h_exit_noop _ _ _ rfl rfl rfl]
            have h257 : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 257).toInt = BitVec.ofNat 32 257 := rfl
            rw [h257]
            exact after_switch 257 (.ptr ctx.b_lb 0) (.ptr ctx.b_le 0)
              (fun h => by omega) (fun _ => ⟨rfl, rfl, rfl⟩) (fun h => by omega)
          · -- `case DISTS` (2): `base = dbase; extra = dext;`
            refine ⟨.u32, 2, by rw [htc_vai, htc2]; rfl, _, rfl, ?_⟩
            unfold vcStmtGen; rw [vcStmtListGen_cons_mk, vcStmtGen_nop_mk]; dsimp only
            -- `base = dbase;`
            rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
            simp only [vcExprR_var_mk, vcVarCont_none, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
              valScalarTyped_ptr_eq,
              RegEnv.lookup, RegEnv.set, List.lookup, string_beq_eq_decide, String.reduceEq,
              decide_false, decide_true, ↓reduceIte, CTy.unqual, CTy.decay, CTy.isConst,
              List.not_mem_nil, not_false_eq_true, reduceCtorEq, true_and,
              ctx.hfnst, List.cons_append, List.nil_append, vcReadHeapPlace,
              Sem.assignOpToBin?, vcCast_ptr, vcPureCast_ptr]
            vc_bind
            -- `extra = dext;`
            rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
            simp only [vcExprR_var_mk, vcVarCont_none, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
              valScalarTyped_ptr_eq,
              RegEnv.lookup, RegEnv.set, List.lookup, string_beq_eq_decide, String.reduceEq,
              decide_false, decide_true, ↓reduceIte, CTy.unqual, CTy.decay, CTy.isConst,
              List.not_mem_nil, not_false_eq_true, reduceCtorEq, true_and, vcReadHeapPlace,
              Sem.assignOpToBin?, vcCast_ptr, vcPureCast_ptr]
            vc_bind
            rw [hfs_unfold, h_exit_noop _ _ _ rfl rfl rfl]
            exact after_switch 0 (.ptr ctx.b_db 0) (.ptr ctx.b_de 0)
              (fun h => by omega) (fun h => by omega) (fun _ => ⟨rfl, rfl, rfl⟩)

end Stage2

end Zlib.Proof
