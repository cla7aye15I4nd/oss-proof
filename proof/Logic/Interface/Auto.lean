import Logic.Interface.WPRules
import Logic.Interface.SimpSets

/-!
# `@[c_vc]` Pure-Eval Simplification Lemmas (`Logic.Interface.Auto`)

0-TCB pure-evaluation lemmas used by the Iris symbolic executor (`Logic.Auto`).
-/

namespace Logic.Interface

open Core

/-! ## Reusable Pure-Math Integer & Pointer VC Lemmas (`@[c_vc]`) -/

@[c_vc] theorem normInt_i32_of_bounds {v : Int}
    (hlo : -2147483648 ≤ v) (hhi : v ≤ 2147483647) :
    PureEval.normInt .i32 v = v := by
  simp only [PureEval.normInt, IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

@[c_vc] theorem ofIntExact_i32_of_bounds {v : Int}
    (hlo : -2147483648 ≤ v) (hhi : v ≤ 2147483647) :
    PureEval.ofIntExact .i32 v = some (.int .i32 v) := by
  have hr : IntKind.i32.inRange v = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
      ↓reduceIte, decide_eq_true_eq]
    omega
  simp [PureEval.ofIntExact, IntKind.signed, hr]

@[c_vc] theorem evalCast_i32_of_bounds {v : Int}
    (hlo : -2147483648 ≤ v) (hhi : v ≤ 2147483647) :
    PureEval.evalCast (.int .i32) (.int .i32 v) = some (.int .i32 v) := by
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast,
    normInt_i32_of_bounds hlo hhi]

private theorem usualArith_i32 : IntKind.usualArith .i32 .i32 = .i32 := rfl

@[c_vc] theorem evalIntBin_i32_add {a b : Int}
    (ha1 : -2147483648 ≤ a) (ha2 : a ≤ 2147483647)
    (hb1 : -2147483648 ≤ b) (hb2 : b ≤ 2147483647)
    (hr1 : -2147483648 ≤ a + b) (hr2 : a + b ≤ 2147483647) :
    PureEval.evalIntBin .add (.int .i32 a) (.int .i32 b) = some (.int .i32 (a + b)) := by
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_i32,
    normInt_i32_of_bounds ha1 ha2, normInt_i32_of_bounds hb1 hb2]
  exact ofIntExact_i32_of_bounds hr1 hr2

@[c_vc] theorem evalIntBin_i32_lt {a b : Int}
    (ha1 : -2147483648 ≤ a) (ha2 : a ≤ 2147483647)
    (hb1 : -2147483648 ≤ b) (hb2 : b ≤ 2147483647) :
    PureEval.evalIntBin .lt (.int .i32 a) (.int .i32 b) = some (.int .i32 (if a < b then 1 else 0)) := by
  simp [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_i32,
    normInt_i32_of_bounds ha1 ha2, normInt_i32_of_bounds hb1 hb2]

@[c_vc] theorem evalIntBin_i32_gt {a b : Int}
    (ha1 : -2147483648 ≤ a) (ha2 : a ≤ 2147483647)
    (hb1 : -2147483648 ≤ b) (hb2 : b ≤ 2147483647) :
    PureEval.evalIntBin .gt (.int .i32 a) (.int .i32 b) = some (.int .i32 (if a > b then 1 else 0)) := by
  simp [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_i32,
    normInt_i32_of_bounds ha1 ha2, normInt_i32_of_bounds hb1 hb2]

@[c_vc] theorem normInt_i64_of_bounds {v : Int}
    (hlo : -9223372036854775808 ≤ v) (hhi : v ≤ 9223372036854775807) :
    PureEval.normInt .i64 v = v := by
  simp only [PureEval.normInt, IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

@[c_vc] theorem ofIntExact_i64_of_bounds {v : Int}
    (hlo : -9223372036854775808 ≤ v) (hhi : v ≤ 9223372036854775807) :
    PureEval.ofIntExact .i64 v = some (.int .i64 v) := by
  have hr : IntKind.i64.inRange v = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
      ↓reduceIte, decide_eq_true_eq]
    omega
  simp [PureEval.ofIntExact, IntKind.signed, hr]

@[c_vc] theorem evalCast_i64_of_bounds {k : IntKind} {v : Int}
    (hlo : -9223372036854775808 ≤ v) (hhi : v ≤ 9223372036854775807) :
    PureEval.evalCast (.int .i64) (.int k v) = some (.int .i64 v) := by
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast,
    normInt_i64_of_bounds hlo hhi]

private theorem usualArith_i64 : IntKind.usualArith .i64 .i64 = .i64 := rfl

@[c_vc] theorem evalIntBin_i64_add {a b : Int}
    (ha1 : -9223372036854775808 ≤ a) (ha2 : a ≤ 9223372036854775807)
    (hb1 : -9223372036854775808 ≤ b) (hb2 : b ≤ 9223372036854775807)
    (hr1 : -9223372036854775808 ≤ a + b) (hr2 : a + b ≤ 9223372036854775807) :
    PureEval.evalIntBin .add (.int .i64 a) (.int .i64 b) = some (.int .i64 (a + b)) := by
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_i64,
    normInt_i64_of_bounds ha1 ha2, normInt_i64_of_bounds hb1 hb2]
  exact ofIntExact_i64_of_bounds hr1 hr2

@[c_vc] theorem evalIntBin_i64_mul {a b : Int}
    (ha1 : -9223372036854775808 ≤ a) (ha2 : a ≤ 9223372036854775807)
    (hb1 : -9223372036854775808 ≤ b) (hb2 : b ≤ 9223372036854775807)
    (hr1 : -9223372036854775808 ≤ a * b) (hr2 : a * b ≤ 9223372036854775807) :
    PureEval.evalIntBin .mul (.int .i64 a) (.int .i64 b) = some (.int .i64 (a * b)) := by
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_i64,
    normInt_i64_of_bounds ha1 ha2, normInt_i64_of_bounds hb1 hb2]
  exact ofIntExact_i64_of_bounds hr1 hr2

@[c_vc] theorem evalIntBin_i64_div {a b : Int}
    (ha1 : -9223372036854775808 ≤ a) (ha2 : a ≤ 9223372036854775807)
    (hb1 : -9223372036854775808 ≤ b) (hb2 : b ≤ 9223372036854775807)
    (hbne : b ≠ 0)
    (hr1 : -9223372036854775808 ≤ Int.tdiv a b) (hr2 : Int.tdiv a b ≤ 9223372036854775807) :
    PureEval.evalIntBin .div (.int .i64 a) (.int .i64 b) = some (.int .i64 (Int.tdiv a b)) := by
  have hne : (b != 0) = true := bne_iff_ne.mpr hbne
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, guard, pure, Pure.pure,
    usualArith_i64, normInt_i64_of_bounds ha1 ha2, normInt_i64_of_bounds hb1 hb2, hne, ↓reduceIte]
  exact ofIntExact_i64_of_bounds hr1 hr2

@[c_vc] theorem evalIntBin_i64_mod {a b : Int}
    (ha1 : -9223372036854775808 ≤ a) (ha2 : a ≤ 9223372036854775807)
    (hb1 : -9223372036854775808 ≤ b) (hb2 : b ≤ 9223372036854775807)
    (hbne : b ≠ 0)
    (hq1 : -9223372036854775808 ≤ Int.tdiv a b) (hq2 : Int.tdiv a b ≤ 9223372036854775807)
    (hr1 : -9223372036854775808 ≤ Int.tmod a b) (hr2 : Int.tmod a b ≤ 9223372036854775807) :
    PureEval.evalIntBin .mod (.int .i64 a) (.int .i64 b) = some (.int .i64 (Int.tmod a b)) := by
  have hne : (b != 0) = true := bne_iff_ne.mpr hbne
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, guard, pure, Pure.pure,
    usualArith_i64, normInt_i64_of_bounds ha1 ha2, normInt_i64_of_bounds hb1 hb2, hne, ↓reduceIte,
    ofIntExact_i64_of_bounds hq1 hq2]
  exact ofIntExact_i64_of_bounds hr1 hr2

@[c_vc] theorem evalIntBin_i64_lt {a b : Int}
    (ha1 : -9223372036854775808 ≤ a) (ha2 : a ≤ 9223372036854775807)
    (hb1 : -9223372036854775808 ≤ b) (hb2 : b ≤ 9223372036854775807) :
    PureEval.evalIntBin .lt (.int .i64 a) (.int .i64 b) = some (.int .i32 (if a < b then 1 else 0)) := by
  simp [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_i64,
    normInt_i64_of_bounds ha1 ha2, normInt_i64_of_bounds hb1 hb2]

@[c_vc] theorem evalIntBin_i64_gt {a b : Int}
    (ha1 : -9223372036854775808 ≤ a) (ha2 : a ≤ 9223372036854775807)
    (hb1 : -9223372036854775808 ≤ b) (hb2 : b ≤ 9223372036854775807) :
    PureEval.evalIntBin .gt (.int .i64 a) (.int .i64 b) = some (.int .i32 (if a > b then 1 else 0)) := by
  simp [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_i64,
    normInt_i64_of_bounds ha1 ha2, normInt_i64_of_bounds hb1 hb2]

@[c_vc] theorem i32_bounds_of_minMax {r : Int}
    (hlo : IntKind.i32.minVal ≤ r) (hhi : r ≤ IntKind.i32.maxVal) :
    -2147483648 ≤ r ∧ r ≤ 2147483647 := by
  simp only [IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits, ↓reduceIte] at hlo hhi
  omega

@[c_vc] theorem evalCast_i32_normInt (v : Int) :
    PureEval.evalCast (.int .i32) (.int .i32 (PureEval.normInt .i32 v)) =
      some (.int .i32 (PureEval.normInt .i32 v)) := by
  have hnorm : PureEval.normInt .i32 v = (BitVec.ofInt 32 v).toInt := rfl
  rw [hnorm]
  have h1 : -(2 ^ (32 - 1) : Int) ≤ (BitVec.ofInt 32 v).toInt := BitVec.le_toInt (BitVec.ofInt 32 v)
  have h2 : (BitVec.ofInt 32 v).toInt < (2 ^ (32 - 1) : Int) := @BitVec.toInt_lt 32 (BitVec.ofInt 32 v)
  exact evalCast_i32_of_bounds (by omega) (by omega)

@[c_vc] theorem evalIntBin_i32_eq {a b : Int}
    (ha1 : -2147483648 ≤ a) (ha2 : a ≤ 2147483647)
    (hb1 : -2147483648 ≤ b) (hb2 : b ≤ 2147483647) :
    PureEval.evalIntBin .eq (.int .i32 a) (.int .i32 b) = some (.int .i32 (if a == b then 1 else 0)) := by
  simp [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_i32,
    normInt_i32_of_bounds ha1 ha2, normInt_i32_of_bounds hb1 hb2]

@[c_vc] theorem evalIntBin_i32_ne {a b : Int}
    (ha1 : -2147483648 ≤ a) (ha2 : a ≤ 2147483647)
    (hb1 : -2147483648 ≤ b) (hb2 : b ≤ 2147483647) :
    PureEval.evalIntBin .ne (.int .i32 a) (.int .i32 b) = some (.int .i32 (if a != b then 1 else 0)) := by
  simp [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_i32,
    normInt_i32_of_bounds ha1 ha2, normInt_i32_of_bounds hb1 hb2]

@[c_vc] theorem u32_bounds_of_max {r : Int}
    (hlo : 0 ≤ r) (hhi : r ≤ IntKind.u32.maxVal) :
    0 ≤ r ∧ r ≤ 4294967295 := by
  simp only [IntKind.maxVal, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte] at hhi
  omega

@[c_vc] theorem normInt_u32_of_bounds {v : Int} (hlo : 0 ≤ v) (hhi : v ≤ 4294967295) :
    PureEval.normInt .u32 v = v := by
  unfold PureEval.normInt
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte]
  have hNat : (BitVec.ofInt 32 v).toNat = v.toNat := by
    rw [BitVec.toNat_ofInt]
    have hmod : v % ((2 ^ 32 : Nat) : Int) = v := Int.emod_eq_of_lt hlo (by omega)
    rw [hmod]
  rw [hNat]; omega

@[c_vc] theorem ofIntExact_u32_of_bounds {v : Int} (hlo : 0 ≤ v) (hhi : v ≤ 4294967295) :
    PureEval.ofIntExact .u32 v = some (.int .u32 v) := by
  simp [PureEval.ofIntExact, IntKind.signed, normInt_u32_of_bounds hlo hhi]

@[c_vc] theorem evalCast_u32_of_bounds {v : Int} (hlo : 0 ≤ v) (hhi : v ≤ 4294967295) :
    PureEval.evalCast (.int .u32) (.int .u32 v) = some (.int .u32 v) := by
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast,
    normInt_u32_of_bounds hlo hhi]

@[c_vc] theorem evalCast_u32_of_int {k : IntKind} {v : Int} (hlo : 0 ≤ v) (hhi : v ≤ 4294967295) :
    PureEval.evalCast (.int .u32) (.int k v) = some (.int .u32 v) := by
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast,
    normInt_u32_of_bounds hlo hhi]

@[c_vc] theorem normInt_u64_of_bounds {v : Int} (hlo : 0 ≤ v) (hhi : v < 2 ^ 64) :
    PureEval.normInt .u64 v = v := by
  unfold PureEval.normInt
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte]
  have hNat : (BitVec.ofInt 64 v).toNat = v.toNat := by
    rw [BitVec.toNat_ofInt]
    have hmod : v % ((2 ^ 64 : Nat) : Int) = v := Int.emod_eq_of_lt hlo (by omega)
    rw [hmod]
  rw [hNat]; omega

@[c_vc] theorem ofIntExact_u64_of_bounds {v : Int} (hlo : 0 ≤ v) (hhi : v < 2 ^ 64) :
    PureEval.ofIntExact .u64 v = some (.int .u64 v) := by
  simp [PureEval.ofIntExact, IntKind.signed, normInt_u64_of_bounds hlo hhi]

@[c_vc] theorem evalCast_u64_of_bounds {v : Int} (hlo : 0 ≤ v) (hhi : v < 2 ^ 64) :
    PureEval.evalCast (.int .u64) (.int .u64 v) = some (.int .u64 v) := by
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast,
    normInt_u64_of_bounds hlo hhi]

@[c_vc] theorem evalCast_u64_of_int {k : IntKind} {v : Int} (hlo : 0 ≤ v) (hhi : v < 2 ^ 64) :
    PureEval.evalCast (.int .u64) (.int k v) = some (.int .u64 v) := by
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast,
    normInt_u64_of_bounds hlo hhi]

private theorem usualArith_u64 : IntKind.usualArith .u64 .u64 = .u64 := rfl

@[c_vc] theorem evalIntBin_u64_add {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64)
    (hb1 : 0 ≤ b) (hb2 : b < 2 ^ 64)
    (hr2 : a + b < 2 ^ 64) :
    PureEval.evalIntBin .add (.int .u64 a) (.int .u64 b) = some (.int .u64 (a + b)) := by
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_u64,
    normInt_u64_of_bounds ha1 ha2, normInt_u64_of_bounds hb1 hb2]
  exact ofIntExact_u64_of_bounds (by omega) hr2

@[c_vc] theorem evalIntBin_u64_sub {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64)
    (hb1 : 0 ≤ b) (hb2 : b < 2 ^ 64)
    (hle : b ≤ a) :
    PureEval.evalIntBin .sub (.int .u64 a) (.int .u64 b) = some (.int .u64 (a - b)) := by
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_u64,
    normInt_u64_of_bounds ha1 ha2, normInt_u64_of_bounds hb1 hb2]
  exact ofIntExact_u64_of_bounds (by omega) (by omega)

@[c_vc] theorem evalIntBin_u64_mul {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64)
    (hb1 : 0 ≤ b) (hb2 : b < 2 ^ 64)
    (hr2 : a * b < 2 ^ 64) :
    PureEval.evalIntBin .mul (.int .u64 a) (.int .u64 b) = some (.int .u64 (a * b)) := by
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_u64,
    normInt_u64_of_bounds ha1 ha2, normInt_u64_of_bounds hb1 hb2]
  exact ofIntExact_u64_of_bounds (Int.mul_nonneg ha1 hb1) hr2

@[c_vc] theorem evalIntBin_u64_lt {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64) (hb1 : 0 ≤ b) (hb2 : b < 2 ^ 64) :
    PureEval.evalIntBin .lt (.int .u64 a) (.int .u64 b) = some (.int .i32 (if a < b then 1 else 0)) := by
  simp [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_u64,
    normInt_u64_of_bounds ha1 ha2, normInt_u64_of_bounds hb1 hb2]

@[c_vc] theorem evalIntBin_u64_le {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64) (hb1 : 0 ≤ b) (hb2 : b < 2 ^ 64) :
    PureEval.evalIntBin .le (.int .u64 a) (.int .u64 b) = some (.int .i32 (if a ≤ b then 1 else 0)) := by
  simp [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_u64,
    normInt_u64_of_bounds ha1 ha2, normInt_u64_of_bounds hb1 hb2]

@[c_vc] theorem evalIntBin_u64_gt {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64) (hb1 : 0 ≤ b) (hb2 : b < 2 ^ 64) :
    PureEval.evalIntBin .gt (.int .u64 a) (.int .u64 b) = some (.int .i32 (if a > b then 1 else 0)) := by
  simp [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_u64,
    normInt_u64_of_bounds ha1 ha2, normInt_u64_of_bounds hb1 hb2]

@[c_vc] theorem evalIntBin_u64_ge {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64) (hb1 : 0 ≤ b) (hb2 : b < 2 ^ 64) :
    PureEval.evalIntBin .ge (.int .u64 a) (.int .u64 b) = some (.int .i32 (if a ≥ b then 1 else 0)) := by
  simp [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_u64,
    normInt_u64_of_bounds ha1 ha2, normInt_u64_of_bounds hb1 hb2]

@[c_vc] theorem evalIntBin_u64_eq {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64) (hb1 : 0 ≤ b) (hb2 : b < 2 ^ 64) :
    PureEval.evalIntBin .eq (.int .u64 a) (.int .u64 b) = some (.int .i32 (if a == b then 1 else 0)) := by
  simp [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_u64,
    normInt_u64_of_bounds ha1 ha2, normInt_u64_of_bounds hb1 hb2]

@[c_vc] theorem evalIntBin_u64_ne {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64) (hb1 : 0 ≤ b) (hb2 : b < 2 ^ 64) :
    PureEval.evalIntBin .ne (.int .u64 a) (.int .u64 b) = some (.int .i32 (if a != b then 1 else 0)) := by
  simp [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_u64,
    normInt_u64_of_bounds ha1 ha2, normInt_u64_of_bounds hb1 hb2]

@[c_vc] theorem normInt_i8_of_bounds {v : Int} (hlo : -128 ≤ v) (hhi : v ≤ 127) :
    PureEval.normInt .i8 v = v := by
  simp only [PureEval.normInt, IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

@[c_vc] theorem evalCast_i8_of_bounds {k : IntKind} {v : Int} (hlo : -128 ≤ v) (hhi : v ≤ 127) :
    PureEval.evalCast (.int .i8) (.int k v) = some (.int .i8 v) := by
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast,
    normInt_i8_of_bounds hlo hhi]

@[c_vc] theorem normInt_u8_of_bounds {v : Int} (hlo : 0 ≤ v) (hhi : v ≤ 255) :
    PureEval.normInt .u8 v = v := by
  unfold PureEval.normInt
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte]
  have hNat : (BitVec.ofInt 8 v).toNat = v.toNat := by
    rw [BitVec.toNat_ofInt]
    have hmod : v % ((2 ^ 8 : Nat) : Int) = v := Int.emod_eq_of_lt hlo (by omega)
    rw [hmod]
  rw [hNat]; omega

@[c_vc] theorem evalCast_u8_of_bounds {k : IntKind} {v : Int} (hlo : 0 ≤ v) (hhi : v ≤ 255) :
    PureEval.evalCast (.int .u8) (.int k v) = some (.int .u8 v) := by
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast,
    normInt_u8_of_bounds hlo hhi]

@[c_vc] theorem evalPtrAdd_byte (tags : TypeEnv) {b lo hi : Nat} {off idx : Int}
    (h0 : 0 ≤ off + idx) (h63 : off + idx < 2 ^ 63)
    (hlo : lo ≤ (off + idx).toNat) (hhi : (off + idx).toNat ≤ hi) :
    PureEval.evalPtrAdd tags (.ptr b off lo hi) (.int .i8) idx =
      some (.ptr b (off + idx) lo hi) := by
  have hsz : sizeofTy tags (.int .i8) = 1 := rfl
  have h63' : off + idx < 9223372036854775808 := by omega
  simp [PureEval.evalPtrAdd, hsz, h0, h63', hlo, hhi]

@[c_vc] theorem evalCast_const (ty : Core.CTy) (v : AbsVal) :
    PureEval.evalCast (.const_ ty) v = PureEval.evalCast ty v := by
  simp [PureEval.evalCast, Core.CTy.unqual]

@[c_vc] theorem evalCast_ptr_null (ty : Core.CTy) :
    PureEval.evalCast (.ptr ty) .null = some .null := rfl

@[c_vc] theorem evalCast_ptr_ptr (ty : Core.CTy) (b : Nat) (off : Int) (lo hi : Nat) :
    PureEval.evalCast (.ptr ty) (.ptr b off lo hi) = some (.ptr b off lo hi) := rfl

@[c_vc] theorem evalCast_fnPtr_same (rty : Core.CTy) (ptys : List Core.CTy) (va : Bool)
    (sym : Core.SymRef) :
    PureEval.evalCast (.fnPtr rty ptys va) (.fnPtr sym (.fnPtr rty ptys va)) =
      some (.fnPtr sym (.fnPtr rty ptys va)) := by
  simp [PureEval.evalCast, Core.CTy.unqual, Core.CTy.isVoid, Core.CTy.intKind?]

@[c_vc] theorem isTruthy_null : PureEval.isTruthy .null = some false := rfl

@[c_vc] theorem isTruthy_ptr (b : Nat) (off : Int) (lo hi : Nat) :
    PureEval.isTruthy (.ptr b off lo hi) = some true := rfl

@[c_vc] theorem isTruthy_int (k : Core.IntKind) (v : Int) :
    PureEval.isTruthy (.int k v) = some (v != 0) := rfl

@[c_vc high] theorem isTruthy_ite_i32 (P : Prop) [Decidable P] :
    PureEval.isTruthy (.int .i32 (if P then 1 else 0)) = some (decide P) := by
  by_cases h : P <;> simp [h, PureEval.isTruthy]

@[c_vc high] theorem isTruthy_ite_logNot (b : Bool) :
    PureEval.isTruthy (.int .i32 (if b = true then 0 else 1)) = some (!b) := by
  cases b <;> rfl

@[c_vc] theorem absEnv_update_vals (env : AbsEnv) (k : String) (v : AbsVal) (y : String) :
    (env.update k v).vals y = if y = k then some v else env.vals y := by
  simp [AbsEnv.update]

@[c_vc] theorem absEnv_ofFn_vals (f : String → Option AbsVal) (y : String) :
    (AbsEnv.ofFn f).vals y = f y := rfl

@[c_vc] theorem absEnv_clearVals_vals (env : AbsEnv) (names : List String) (y : String) :
    (env.clearVals names).vals y = if names.contains y then none else env.vals y := rfl

@[c_vc] theorem absEnv_restoreScope_vals (outer inner : AbsEnv) (names : List String) (y : String) :
    (AbsEnv.restoreScope outer inner names).vals y =
      if names.contains y then outer.vals y else inner.vals y := rfl

end Logic.Interface
