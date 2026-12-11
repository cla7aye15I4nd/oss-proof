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

@[c_vc] theorem evalCast_i32_of_int {k : IntKind} {v : Int}
    (hlo : -2147483648 ≤ v) (hhi : v ≤ 2147483647) :
    PureEval.evalCast (.int .i32) (.int k v) = some (.int .i32 v) := by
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

/-- Linear specification of truncated integer division and remainder for positive divisor `b > 0`. -/
theorem tdiv_tmod_pos {a b : Int} (hb : 0 < b) :
    b * Int.tdiv a b + Int.tmod a b = a ∧ -b < Int.tmod a b ∧ Int.tmod a b < b ∧
    (0 ≤ a → 0 ≤ Int.tmod a b) ∧ (a < 0 → Int.tmod a b ≤ 0) := by
  have heq : b * Int.tdiv a b + Int.tmod a b = a := Int.mul_tdiv_add_tmod a b
  have hnn : ∀ x : Int, 0 ≤ x → 0 ≤ Int.tmod x b ∧ Int.tmod x b < b := fun x hx => by
    rw [Int.tmod_eq_emod_of_nonneg hx]
    exact ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x hb⟩
  have hneg : a < 0 → -b < Int.tmod a b ∧ Int.tmod a b ≤ 0 := fun ha => by
    have h1 : Int.tmod (-a) b = -Int.tmod a b := Int.neg_tmod a b
    have ⟨h2, h3⟩ := hnn (-a) (by omega)
    omega
  refine ⟨heq, ?_, ?_, fun ha => (hnn a ha).1, fun ha => (hneg ha).2⟩
  · by_cases ha : 0 ≤ a
    · have := (hnn a ha).1; omega
    · exact (hneg (by omega)).1
  · by_cases ha : 0 ≤ a
    · exact (hnn a ha).2
    · have := (hneg (by omega)).2; omega

@[c_vc] theorem evalIntBin_i32_sub {a b : Int}
    (ha1 : -2147483648 ≤ a) (ha2 : a ≤ 2147483647)
    (hb1 : -2147483648 ≤ b) (hb2 : b ≤ 2147483647)
    (hr1 : -2147483648 ≤ a - b) (hr2 : a - b ≤ 2147483647) :
    PureEval.evalIntBin .sub (.int .i32 a) (.int .i32 b) = some (.int .i32 (a - b)) := by
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_i32,
    normInt_i32_of_bounds ha1 ha2, normInt_i32_of_bounds hb1 hb2]
  exact ofIntExact_i32_of_bounds hr1 hr2

@[c_vc] theorem evalIntBin_i32_mul {a b : Int}
    (ha1 : -2147483648 ≤ a) (ha2 : a ≤ 2147483647)
    (hb1 : -2147483648 ≤ b) (hb2 : b ≤ 2147483647)
    (hr1 : -2147483648 ≤ a * b) (hr2 : a * b ≤ 2147483647) :
    PureEval.evalIntBin .mul (.int .i32 a) (.int .i32 b) = some (.int .i32 (a * b)) := by
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_i32,
    normInt_i32_of_bounds ha1 ha2, normInt_i32_of_bounds hb1 hb2]
  exact ofIntExact_i32_of_bounds hr1 hr2

@[c_vc high] theorem evalIntBin_i32_div_nonneg {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a ≤ 2147483647) (hb1 : 0 < b) (hb2 : b ≤ 2147483647) :
    PureEval.evalIntBin .div (.int .i32 a) (.int .i32 b) = some (.int .i32 (a / b)) := by
  have hne : (b != 0) = true := bne_iff_ne.mpr (by omega)
  have htd : Int.tdiv a b = a / b := Int.tdiv_eq_ediv_of_nonneg ha1
  have hq0 : 0 ≤ a / b := Int.ediv_nonneg ha1 (by omega)
  have hqLe : a / b ≤ a := Int.ediv_le_self b ha1
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, guard, pure, Pure.pure,
    usualArith_i32, normInt_i32_of_bounds (by omega) ha2, normInt_i32_of_bounds (by omega) hb2,
    hne, ↓reduceIte, htd]
  exact ofIntExact_i32_of_bounds (by omega) (by omega)

@[c_vc high] theorem evalIntBin_i32_mod_nonneg {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a ≤ 2147483647) (hb1 : 0 < b) (hb2 : b ≤ 2147483647) :
    PureEval.evalIntBin .mod (.int .i32 a) (.int .i32 b) = some (.int .i32 (a % b)) := by
  have hne : (b != 0) = true := bne_iff_ne.mpr (by omega)
  have htd : Int.tdiv a b = a / b := Int.tdiv_eq_ediv_of_nonneg ha1
  have htm : Int.tmod a b = a % b := Int.tmod_eq_emod_of_nonneg ha1
  have hq0 : 0 ≤ a / b := Int.ediv_nonneg ha1 (by omega)
  have hqLe : a / b ≤ a := Int.ediv_le_self b ha1
  have hr0 : 0 ≤ a % b := Int.emod_nonneg a (by omega)
  have hrLt : a % b < b := Int.emod_lt_of_pos a hb1
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, guard, pure, Pure.pure,
    usualArith_i32, normInt_i32_of_bounds (by omega) ha2, normInt_i32_of_bounds (by omega) hb2,
    hne, ↓reduceIte, htd, htm, ofIntExact_i32_of_bounds (v := a / b) (by omega) (by omega)]
  exact ofIntExact_i32_of_bounds (v := a % b) (by omega) (by omega)

private theorem tdiv_range_of_pos {a b lo hi : Int} (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    (ha1 : lo ≤ a) (ha2 : a ≤ hi) (hb : 0 < b) :
    lo ≤ Int.tdiv a b ∧ Int.tdiv a b ≤ hi := by
  have ⟨heq, h1, h2, hnn, hneg⟩ := tdiv_tmod_pos (a := a) hb
  by_cases ha : 0 ≤ a
  · have htd : Int.tdiv a b = a / b := Int.tdiv_eq_ediv_of_nonneg ha
    have := Int.ediv_nonneg ha (by omega : 0 ≤ b)
    have := Int.ediv_le_self b ha
    omega
  · have htd : Int.tdiv (-a) b = (-a) / b := Int.tdiv_eq_ediv_of_nonneg (by omega)
    have hnd : Int.tdiv (-a) b = -Int.tdiv a b := Int.neg_tdiv a b
    have := Int.ediv_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ b)
    have := Int.ediv_le_self b (by omega : 0 ≤ -a)
    omega

@[c_vc] theorem evalIntBin_i32_div_pos {a b : Int}
    (ha1 : -2147483648 ≤ a) (ha2 : a ≤ 2147483647) (hb1 : 0 < b) (hb2 : b ≤ 2147483647) :
    PureEval.evalIntBin .div (.int .i32 a) (.int .i32 b) = some (.int .i32 (Int.tdiv a b)) := by
  have hne : (b != 0) = true := bne_iff_ne.mpr (by omega)
  have ⟨hq1, hq2⟩ := tdiv_range_of_pos (by omega) (by omega) ha1 ha2 hb1
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, guard, pure, Pure.pure,
    usualArith_i32, normInt_i32_of_bounds ha1 ha2, normInt_i32_of_bounds (by omega) hb2,
    hne, ↓reduceIte]
  exact ofIntExact_i32_of_bounds hq1 hq2

@[c_vc] theorem evalIntBin_i32_mod_pos {a b : Int}
    (ha1 : -2147483648 ≤ a) (ha2 : a ≤ 2147483647) (hb1 : 0 < b) (hb2 : b ≤ 2147483647) :
    PureEval.evalIntBin .mod (.int .i32 a) (.int .i32 b) = some (.int .i32 (Int.tmod a b)) := by
  have hne : (b != 0) = true := bne_iff_ne.mpr (by omega)
  have ⟨hq1, hq2⟩ := tdiv_range_of_pos (by omega) (by omega) ha1 ha2 hb1
  have ⟨_, hr1, hr2, _, _⟩ := tdiv_tmod_pos (a := a) hb1
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, guard, pure, Pure.pure,
    usualArith_i32, normInt_i32_of_bounds ha1 ha2, normInt_i32_of_bounds (by omega) hb2,
    hne, ↓reduceIte, ofIntExact_i32_of_bounds hq1 hq2]
  exact ofIntExact_i32_of_bounds (by omega) (by omega)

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

@[c_vc] theorem evalIntBin_i32_le {a b : Int}
    (ha1 : -2147483648 ≤ a) (ha2 : a ≤ 2147483647)
    (hb1 : -2147483648 ≤ b) (hb2 : b ≤ 2147483647) :
    PureEval.evalIntBin .le (.int .i32 a) (.int .i32 b) = some (.int .i32 (if a ≤ b then 1 else 0)) := by
  simp [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_i32,
    normInt_i32_of_bounds ha1 ha2, normInt_i32_of_bounds hb1 hb2]

@[c_vc] theorem evalIntBin_i32_ge {a b : Int}
    (ha1 : -2147483648 ≤ a) (ha2 : a ≤ 2147483647)
    (hb1 : -2147483648 ≤ b) (hb2 : b ≤ 2147483647) :
    PureEval.evalIntBin .ge (.int .i32 a) (.int .i32 b) = some (.int .i32 (if a ≥ b then 1 else 0)) := by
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

@[c_vc] theorem evalCast_structTy_agg {tag : String} {bs : List (Option UInt8)} :
    PureEval.evalCast (.structTy tag) (.agg bs) = some (.agg bs) := by
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?]

@[c_vc] theorem evalCast_unionTy_agg {tag : String} {bs : List (Option UInt8)} :
    PureEval.evalCast (.unionTy tag) (.agg bs) = some (.agg bs) := by
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?]

private theorem usualArith_i64 : IntKind.usualArith .i64 .i64 = .i64 := rfl

@[c_vc] theorem evalIntBin_i64_add {a b : Int}
    (ha1 : -9223372036854775808 ≤ a) (ha2 : a ≤ 9223372036854775807)
    (hb1 : -9223372036854775808 ≤ b) (hb2 : b ≤ 9223372036854775807)
    (hr1 : -9223372036854775808 ≤ a + b) (hr2 : a + b ≤ 9223372036854775807) :
    PureEval.evalIntBin .add (.int .i64 a) (.int .i64 b) = some (.int .i64 (a + b)) := by
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_i64,
    normInt_i64_of_bounds ha1 ha2, normInt_i64_of_bounds hb1 hb2]
  exact ofIntExact_i64_of_bounds hr1 hr2

@[c_vc] theorem evalIntBin_i64_sub {a b : Int}
    (ha1 : -9223372036854775808 ≤ a) (ha2 : a ≤ 9223372036854775807)
    (hb1 : -9223372036854775808 ≤ b) (hb2 : b ≤ 9223372036854775807)
    (hr1 : -9223372036854775808 ≤ a - b) (hr2 : a - b ≤ 9223372036854775807) :
    PureEval.evalIntBin .sub (.int .i64 a) (.int .i64 b) = some (.int .i64 (a - b)) := by
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_i64,
    normInt_i64_of_bounds ha1 ha2, normInt_i64_of_bounds hb1 hb2]
  exact ofIntExact_i64_of_bounds hr1 hr2

@[c_vc high] theorem evalIntBin_i64_div_nonneg {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a ≤ 9223372036854775807) (hb1 : 0 < b) (hb2 : b ≤ 9223372036854775807) :
    PureEval.evalIntBin .div (.int .i64 a) (.int .i64 b) = some (.int .i64 (a / b)) := by
  have hne : (b != 0) = true := bne_iff_ne.mpr (by omega)
  have htd : Int.tdiv a b = a / b := Int.tdiv_eq_ediv_of_nonneg ha1
  have hq0 : 0 ≤ a / b := Int.ediv_nonneg ha1 (by omega)
  have hqLe : a / b ≤ a := Int.ediv_le_self b ha1
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, guard, pure, Pure.pure,
    usualArith_i64, normInt_i64_of_bounds (by omega) ha2, normInt_i64_of_bounds (by omega) hb2,
    hne, ↓reduceIte, htd]
  exact ofIntExact_i64_of_bounds (by omega) (by omega)

@[c_vc high] theorem evalIntBin_i64_mod_nonneg {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a ≤ 9223372036854775807) (hb1 : 0 < b) (hb2 : b ≤ 9223372036854775807) :
    PureEval.evalIntBin .mod (.int .i64 a) (.int .i64 b) = some (.int .i64 (a % b)) := by
  have hne : (b != 0) = true := bne_iff_ne.mpr (by omega)
  have htd : Int.tdiv a b = a / b := Int.tdiv_eq_ediv_of_nonneg ha1
  have htm : Int.tmod a b = a % b := Int.tmod_eq_emod_of_nonneg ha1
  have hq0 : 0 ≤ a / b := Int.ediv_nonneg ha1 (by omega)
  have hqLe : a / b ≤ a := Int.ediv_le_self b ha1
  have hr0 : 0 ≤ a % b := Int.emod_nonneg a (by omega)
  have hrLt : a % b < b := Int.emod_lt_of_pos a hb1
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, guard, pure, Pure.pure,
    usualArith_i64, normInt_i64_of_bounds (by omega) ha2, normInt_i64_of_bounds (by omega) hb2,
    hne, ↓reduceIte, htd, htm, ofIntExact_i64_of_bounds (v := a / b) (by omega) (by omega)]
  exact ofIntExact_i64_of_bounds (v := a % b) (by omega) (by omega)

@[c_vc] theorem evalIntBin_i64_div_pos {a b : Int}
    (ha1 : -9223372036854775808 ≤ a) (ha2 : a ≤ 9223372036854775807)
    (hb1 : 0 < b) (hb2 : b ≤ 9223372036854775807) :
    PureEval.evalIntBin .div (.int .i64 a) (.int .i64 b) = some (.int .i64 (Int.tdiv a b)) := by
  have hne : (b != 0) = true := bne_iff_ne.mpr (by omega)
  have ⟨hq1, hq2⟩ := tdiv_range_of_pos (by omega) (by omega) ha1 ha2 hb1
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, guard, pure, Pure.pure,
    usualArith_i64, normInt_i64_of_bounds ha1 ha2, normInt_i64_of_bounds (by omega) hb2,
    hne, ↓reduceIte]
  exact ofIntExact_i64_of_bounds hq1 hq2

@[c_vc] theorem evalIntBin_i64_mod_pos {a b : Int}
    (ha1 : -9223372036854775808 ≤ a) (ha2 : a ≤ 9223372036854775807)
    (hb1 : 0 < b) (hb2 : b ≤ 9223372036854775807) :
    PureEval.evalIntBin .mod (.int .i64 a) (.int .i64 b) = some (.int .i64 (Int.tmod a b)) := by
  have hne : (b != 0) = true := bne_iff_ne.mpr (by omega)
  have ⟨hq1, hq2⟩ := tdiv_range_of_pos (by omega) (by omega) ha1 ha2 hb1
  have ⟨_, hr1, hr2, _, _⟩ := tdiv_tmod_pos (a := a) hb1
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, guard, pure, Pure.pure,
    usualArith_i64, normInt_i64_of_bounds ha1 ha2, normInt_i64_of_bounds (by omega) hb2,
    hne, ↓reduceIte, ofIntExact_i64_of_bounds hq1 hq2]
  exact ofIntExact_i64_of_bounds (by omega) (by omega)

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

@[c_vc] theorem evalIntBin_i64_le {a b : Int}
    (ha1 : -9223372036854775808 ≤ a) (ha2 : a ≤ 9223372036854775807)
    (hb1 : -9223372036854775808 ≤ b) (hb2 : b ≤ 9223372036854775807) :
    PureEval.evalIntBin .le (.int .i64 a) (.int .i64 b) = some (.int .i32 (if a ≤ b then 1 else 0)) := by
  simp [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_i64,
    normInt_i64_of_bounds ha1 ha2, normInt_i64_of_bounds hb1 hb2]

@[c_vc] theorem evalIntBin_i64_ge {a b : Int}
    (ha1 : -9223372036854775808 ≤ a) (ha2 : a ≤ 9223372036854775807)
    (hb1 : -9223372036854775808 ≤ b) (hb2 : b ≤ 9223372036854775807) :
    PureEval.evalIntBin .ge (.int .i64 a) (.int .i64 b) = some (.int .i32 (if a ≥ b then 1 else 0)) := by
  simp [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_i64,
    normInt_i64_of_bounds ha1 ha2, normInt_i64_of_bounds hb1 hb2]

@[c_vc] theorem evalIntBin_i64_eq {a b : Int}
    (ha1 : -9223372036854775808 ≤ a) (ha2 : a ≤ 9223372036854775807)
    (hb1 : -9223372036854775808 ≤ b) (hb2 : b ≤ 9223372036854775807) :
    PureEval.evalIntBin .eq (.int .i64 a) (.int .i64 b) = some (.int .i32 (if a == b then 1 else 0)) := by
  simp [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_i64,
    normInt_i64_of_bounds ha1 ha2, normInt_i64_of_bounds hb1 hb2]

@[c_vc] theorem evalIntBin_i64_ne {a b : Int}
    (ha1 : -9223372036854775808 ≤ a) (ha2 : a ≤ 9223372036854775807)
    (hb1 : -9223372036854775808 ≤ b) (hb2 : b ≤ 9223372036854775807) :
    PureEval.evalIntBin .ne (.int .i64 a) (.int .i64 b) = some (.int .i32 (if a != b then 1 else 0)) := by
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

@[c_vc low] theorem evalIntBin_u64_add_wrap {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64)
    (hb1 : 0 ≤ b) (hb2 : b < 2 ^ 64) :
    PureEval.evalIntBin .add (.int .u64 a) (.int .u64 b) =
      some (.int .u64 (((a.toNat + b.toNat) % 2 ^ 64 : Nat) : Int)) := by
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, usualArith_u64,
    normInt_u64_of_bounds ha1 ha2, normInt_u64_of_bounds hb1 hb2]
  simp only [PureEval.ofIntExact, IntKind.signed, Bool.false_eq_true, ↓reduceIte,
    PureEval.normInt, IntKind.bits, BitVec.toNat_ofInt]
  have hnn : 0 ≤ (a + b) % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg ha1, Int.toNat_of_nonneg hb1,
    Int.toNat_of_nonneg hnn]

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

@[c_vc] theorem evalIntBin_u64_div {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64)
    (hb1 : 0 < b) (hb2 : b < 2 ^ 64) :
    PureEval.evalIntBin .div (.int .u64 a) (.int .u64 b) = some (.int .u64 (a / b)) := by
  have hne : (b != 0) = true := bne_iff_ne.mpr (by omega)
  have htd : Int.tdiv a b = a / b := Int.tdiv_eq_ediv_of_nonneg ha1
  have hq0 : 0 ≤ a / b := Int.ediv_nonneg ha1 (by omega)
  have hqLe : a / b ≤ a := Int.ediv_le_self b ha1
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, guard, pure, Pure.pure,
    usualArith_u64, normInt_u64_of_bounds ha1 ha2, normInt_u64_of_bounds (by omega) hb2,
    hne, ↓reduceIte, htd]
  exact ofIntExact_u64_of_bounds hq0 (by omega)

@[c_vc] theorem evalIntBin_u64_mod {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64)
    (hb1 : 0 < b) (hb2 : b < 2 ^ 64) :
    PureEval.evalIntBin .mod (.int .u64 a) (.int .u64 b) = some (.int .u64 (a % b)) := by
  have hne : (b != 0) = true := bne_iff_ne.mpr (by omega)
  have htd : Int.tdiv a b = a / b := Int.tdiv_eq_ediv_of_nonneg ha1
  have htm : Int.tmod a b = a % b := Int.tmod_eq_emod_of_nonneg ha1
  have hq0 : 0 ≤ a / b := Int.ediv_nonneg ha1 (by omega)
  have hqLe : a / b ≤ a := Int.ediv_le_self b ha1
  have hr0 : 0 ≤ a % b := Int.emod_nonneg a (by omega)
  have hrLt : a % b < b := Int.emod_lt_of_pos a hb1
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, guard, pure, Pure.pure,
    usualArith_u64, normInt_u64_of_bounds ha1 ha2, normInt_u64_of_bounds (by omega) hb2,
    hne, ↓reduceIte, htd, htm, ofIntExact_u64_of_bounds hq0 (by omega)]
  exact ofIntExact_u64_of_bounds hr0 (by omega)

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

@[c_vc] theorem normInt_u16_of_bounds {v : Int} (hlo : 0 ≤ v) (hhi : v ≤ 65535) :
    PureEval.normInt .u16 v = v := by
  unfold PureEval.normInt
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte]
  have hNat : (BitVec.ofInt 16 v).toNat = v.toNat := by
    rw [BitVec.toNat_ofInt]
    have hmod : v % ((2 ^ 16 : Nat) : Int) = v := Int.emod_eq_of_lt hlo (by omega)
    rw [hmod]
  rw [hNat]; omega

@[c_vc] theorem ofIntExact_u16_of_bounds {v : Int} (hlo : 0 ≤ v) (hhi : v ≤ 65535) :
    PureEval.ofIntExact .u16 v = some (.int .u16 v) := by
  simp [PureEval.ofIntExact, IntKind.signed, normInt_u16_of_bounds hlo hhi]

@[c_vc] theorem evalCast_u16_of_bounds {k : IntKind} {v : Int} (hlo : 0 ≤ v) (hhi : v ≤ 65535) :
    PureEval.evalCast (.int .u16) (.int k v) = some (.int .u16 v) := by
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast,
    normInt_u16_of_bounds hlo hhi]

/-! ### Bitwise, Shift & Bool Evaluation Lemmas -/

@[c_vc] theorem int_ofNat_zero : Int.ofNat 0 = (0 : Int) := rfl
@[c_vc] theorem int_ofNat_one : Int.ofNat 1 = (1 : Int) := rfl

@[c_vc high] theorem evalExpr_bitNot_zero (env : AbsEnv) (ty : CTy) :
    PureEval.evalExpr env (.unary .bitNot (.intLit .i32 0) ty) = some (.int .i32 (-1)) := rfl

@[c_vc high] theorem evalExpr_bitNot_zero_ofNat (env : AbsEnv) (ty : CTy) :
    PureEval.evalExpr env (.unary .bitNot (.intLit .i32 (Int.ofNat 0)) ty) =
      some (.int .i32 (-1)) := rfl

@[c_vc] theorem bitNot_ofInt_32_zero : (~~~(BitVec.ofInt 32 0)).toInt = -1 := rfl

@[c_vc] theorem int_bmod_nat_i32_allOnes :
    (((2 ^ Core.IntKind.i32.bits - 1 : Nat) : Int).bmod (2 ^ Core.IntKind.i32.bits : Nat)) = -1 := by decide

@[c_vc] theorem int_bmod_int_i32_allOnes :
    ((2 ^ Core.IntKind.i32.bits - 1 : Int).bmod (2 ^ Core.IntKind.i32.bits : Nat)) = -1 := by decide

@[c_vc] theorem normInt_u8_neg1 : PureEval.normInt .u8 (-1) = 255 := rfl
@[c_vc] theorem normInt_u16_neg1 : PureEval.normInt .u16 (-1) = 65535 := rfl
@[c_vc] theorem normInt_u32_neg1 : PureEval.normInt .u32 (-1) = 4294967295 := rfl
@[c_vc] theorem normInt_u64_neg1 : PureEval.normInt .u64 (-1) = 18446744073709551615 := rfl
@[c_vc] theorem normInt_i64_u64_max : PureEval.normInt .i64 18446744073709551615 = -1 := rfl

@[c_vc] theorem evalCast_u8_neg1 {k : IntKind} :
    PureEval.evalCast (.int .u8) (.int k (-1)) = some (.int .u8 255) := rfl

@[c_vc] theorem evalCast_u16_neg1 {k : IntKind} :
    PureEval.evalCast (.int .u16) (.int k (-1)) = some (.int .u16 65535) := rfl

@[c_vc] theorem evalCast_u32_neg1 {k : IntKind} :
    PureEval.evalCast (.int .u32) (.int k (-1)) = some (.int .u32 4294967295) := rfl

@[c_vc] theorem evalCast_u64_neg1 {k : IntKind} :
    PureEval.evalCast (.int .u64) (.int k (-1)) = some (.int .u64 18446744073709551615) := rfl

@[c_vc] theorem evalCast_i64_u64_max {k : IntKind} :
    PureEval.evalCast (.int .i64) (.int k 18446744073709551615) = some (.int .i64 (-1)) := rfl

@[c_vc] theorem evalCast_bool_of_int (k : IntKind) (v : Int) :
    PureEval.evalCast .bool (.int k v) = some (.bool (v != 0)) := rfl

@[c_vc] theorem evalCast_bool_bool (b : Bool) :
    PureEval.evalCast .bool (.bool b) = some (.bool b) := rfl

@[c_vc] theorem isTruthy_bool (b : Bool) : PureEval.isTruthy (.bool b) = some b := rfl

@[c_vc] theorem isTruthy_fnPtr (sym : SymRef) (sig : CTy) :
    PureEval.isTruthy (.fnPtr sym sig) = some true := rfl

theorem normInt_u64_eq_emod (v : Int) :
    PureEval.normInt .u64 v = v % 18446744073709551616 := by
  unfold PureEval.normInt
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt]
  have hnn : 0 ≤ v % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg v (by decide)
  have heq : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
  rw [Int.toNat_of_nonneg hnn, heq]

@[c_vc high] theorem evalIntBin_u32_shr_max1 :
    PureEval.evalIntBin .shr (.int .u32 4294967295) (.int .i32 1) = some (.int .u32 2147483647) := rfl

@[c_vc high] theorem evalIntBin_u64_shr_max1 :
    PureEval.evalIntBin .shr (.int .u64 18446744073709551615) (.int .i32 1) =
      some (.int .u64 9223372036854775807) := rfl

@[c_vc] theorem evalIntBin_u32_shr {k2 : IntKind} {a sh : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 32) (hsh1 : 0 ≤ sh) (hsh2 : sh < 32) :
    PureEval.evalIntBin .shr (.int .u32 a) (.int k2 sh) =
      some (.int .u32 ((a.toNat / 2 ^ sh.toNat : Nat) : Int)) := by
  have hNat : (BitVec.ofInt 32 a).toNat = a.toNat := by
    rw [BitVec.toNat_ofInt]
    have hmod : a % ((2 ^ 32 : Nat) : Int) = a := Int.emod_eq_of_lt ha1 (by omega)
    rw [hmod]
  have hg : guard (f := Option) ((0 ≤ sh && sh < ((32 : Nat) : Int)) = true) = some () := by
    simp only [guard, pure, Pure.pure, Bool.and_eq_true, decide_eq_true_eq]
    exact ite_eq_left_iff.mpr (fun h => absurd ⟨hsh1, hsh2⟩ h)
  change (Option.bind (guard (f := Option) ((0 ≤ sh && sh < ((32 : Nat) : Int)) = true)) fun _ =>
      some (AbsVal.int .u32 ((BitVec.ofInt 32 a >>> sh.toNat).toNat : Int))) = _
  rw [hg]
  simp only [Option.bind, BitVec.toNat_ushiftRight, hNat, Nat.shiftRight_eq_div_pow]

@[c_vc] theorem evalIntBin_u32_shl {k2 : IntKind} {a sh : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 32) (hsh1 : 0 ≤ sh) (hsh2 : sh < 32) :
    PureEval.evalIntBin .shl (.int .u32 a) (.int k2 sh) =
      some (.int .u32 (((a.toNat * 2 ^ sh.toNat) % 2 ^ 32 : Nat) : Int)) := by
  have hNat : (BitVec.ofInt 32 a).toNat = a.toNat := by
    rw [BitVec.toNat_ofInt]
    have hmod : a % ((2 ^ 32 : Nat) : Int) = a := Int.emod_eq_of_lt ha1 (by omega)
    rw [hmod]
  have hg : guard (f := Option) ((0 ≤ sh && sh < ((32 : Nat) : Int)) = true) = some () := by
    simp only [guard, pure, Pure.pure, Bool.and_eq_true, decide_eq_true_eq]
    exact ite_eq_left_iff.mpr (fun h => absurd ⟨hsh1, hsh2⟩ h)
  change (Option.bind (guard (f := Option) ((0 ≤ sh && sh < ((32 : Nat) : Int)) = true)) fun _ =>
      some (AbsVal.int .u32 ((BitVec.ofInt 32 a <<< sh.toNat).toNat : Int))) = _
  rw [hg]
  simp only [Option.bind, BitVec.toNat_shiftLeft, hNat, Nat.shiftLeft_eq]

@[c_vc] theorem evalIntBin_u64_shl {k2 : IntKind} {a sh : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64) (hsh1 : 0 ≤ sh) (hsh2 : sh < 64) :
    PureEval.evalIntBin .shl (.int .u64 a) (.int k2 sh) =
      some (.int .u64 (((a.toNat * 2 ^ sh.toNat) % 2 ^ 64 : Nat) : Int)) := by
  have hNat : (BitVec.ofInt 64 a).toNat = a.toNat := by
    rw [BitVec.toNat_ofInt]
    have hmod : a % ((2 ^ 64 : Nat) : Int) = a := Int.emod_eq_of_lt ha1 (by omega)
    rw [hmod]
  have hg : guard (f := Option) ((0 ≤ sh && sh < ((64 : Nat) : Int)) = true) = some () := by
    simp only [guard, pure, Pure.pure, Bool.and_eq_true, decide_eq_true_eq]
    exact ite_eq_left_iff.mpr (fun h => absurd ⟨hsh1, hsh2⟩ h)
  change (Option.bind (guard (f := Option) ((0 ≤ sh && sh < ((64 : Nat) : Int)) = true)) fun _ =>
      some (AbsVal.int .u64 ((BitVec.ofInt 64 a <<< sh.toNat).toNat : Int))) = _
  rw [hg]
  simp only [Option.bind, BitVec.toNat_shiftLeft, hNat, Nat.shiftLeft_eq]

@[c_vc] theorem evalIntBin_u64_bitOr {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64) (hb1 : 0 ≤ b) (hb2 : b < 2 ^ 64) :
    PureEval.evalIntBin .bitOr (.int .u64 a) (.int .u64 b) =
      some (.int .u64 ((a.toNat ||| b.toNat : Nat) : Int)) := by
  have hNa : (BitVec.ofInt 64 a).toNat = a.toNat := by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt ha1 (by omega)]
  have hNb : (BitVec.ofInt 64 b).toNat = b.toNat := by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hb1 (by omega)]
  change some (AbsVal.int .u64 ((BitVec.ofInt 64 a ||| BitVec.ofInt 64 b).toNat : Int)) = _
  simp only [BitVec.toNat_or, hNa, hNb]

@[c_vc] theorem evalIntBin_u64_bitXor {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64) (hb1 : 0 ≤ b) (hb2 : b < 2 ^ 64) :
    PureEval.evalIntBin .bitXor (.int .u64 a) (.int .u64 b) =
      some (.int .u64 ((a.toNat ^^^ b.toNat : Nat) : Int)) := by
  have hNa : (BitVec.ofInt 64 a).toNat = a.toNat := by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt ha1 (by omega)]
  have hNb : (BitVec.ofInt 64 b).toNat = b.toNat := by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hb1 (by omega)]
  change some (AbsVal.int .u64 ((BitVec.ofInt 64 a ^^^ BitVec.ofInt 64 b).toNat : Int)) = _
  simp only [BitVec.toNat_xor, hNa, hNb]

@[c_vc] theorem evalIntBin_u32_ge {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a ≤ 4294967295) (hb1 : 0 ≤ b) (hb2 : b ≤ 4294967295) :
    PureEval.evalIntBin .ge (.int .u32 a) (.int .u32 b) = some (.int .i32 (if a ≥ b then 1 else 0)) := by
  have hua : IntKind.usualArith .u32 .u32 = .u32 := rfl
  simp only [PureEval.evalIntBin, PureEval.asInt?, bind, Option.bind, hua,
    normInt_u32_of_bounds ha1 ha2, normInt_u32_of_bounds hb1 hb2]

@[c_vc] theorem evalIntBin_u32_bitOr {a b : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 32) (hb1 : 0 ≤ b) (hb2 : b < 2 ^ 32) :
    PureEval.evalIntBin .bitOr (.int .u32 a) (.int .u32 b) =
      some (.int .u32 ((a.toNat ||| b.toNat : Nat) : Int)) := by
  have hNa : (BitVec.ofInt 32 a).toNat = a.toNat := by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt ha1 (by omega)]
  have hNb : (BitVec.ofInt 32 b).toNat = b.toNat := by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hb1 (by omega)]
  change some (AbsVal.int .u32 ((BitVec.ofInt 32 a ||| BitVec.ofInt 32 b).toNat : Int)) = _
  simp only [BitVec.toNat_or, hNa, hNb]

@[c_vc] theorem evalIntBin_i32_shl {k2 : IntKind} {a sh : Int}
    (ha1 : 0 ≤ a) (hsh1 : 0 ≤ sh) (hsh2 : sh < 32)
    (hr : a * (2 ^ sh.toNat : Int) ≤ 2147483647) :
    PureEval.evalIntBin .shl (.int .i32 a) (.int k2 sh) =
      some (.int .i32 (a * (2 ^ sh.toNat : Int))) := by
  have hg1 : guard (f := Option) ((0 ≤ sh && sh < ((32 : Nat) : Int)) = true) = some () := by
    simp only [guard, pure, Pure.pure, Bool.and_eq_true, decide_eq_true_eq]
    exact ite_eq_left_iff.mpr (fun h => absurd ⟨hsh1, hsh2⟩ h)
  have hg2 : guard (f := Option) (0 ≤ a) = some () := by
    simp only [guard, pure, Pure.pure]
    exact ite_eq_left_iff.mpr (fun h => absurd ha1 h)
  have hnn : 0 ≤ a * (2 ^ sh.toNat : Int) := Int.mul_nonneg ha1 (Int.pow_nonneg (by omega))
  change (Option.bind (guard (f := Option) ((0 ≤ sh && sh < ((32 : Nat) : Int)) = true)) fun _ =>
      Option.bind (guard (f := Option) (0 ≤ a)) fun _ =>
        PureEval.ofIntExact .i32 (a * (2 ^ sh.toNat : Int))) = _
  rw [hg1, Option.bind_some, hg2, Option.bind_some]
  exact ofIntExact_i32_of_bounds (by omega) hr

@[c_vc] theorem evalIntBin_i32_shr {k2 : IntKind} {a sh : Int}
    (ha1 : 0 ≤ a) (ha2 : a ≤ 2147483647) (hsh1 : 0 ≤ sh) (hsh2 : sh < 32) :
    PureEval.evalIntBin .shr (.int .i32 a) (.int k2 sh) =
      some (.int .i32 ((a.toNat / 2 ^ sh.toNat : Nat) : Int)) := by
  have hg : guard (f := Option) ((0 ≤ sh && sh < ((32 : Nat) : Int)) = true) = some () := by
    simp only [guard, pure, Pure.pure, Bool.and_eq_true, decide_eq_true_eq]
    exact ite_eq_left_iff.mpr (fun h => absurd ⟨hsh1, hsh2⟩ h)
  have hNat : (BitVec.ofInt 32 a).toNat = a.toNat := by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt ha1 (by omega)]
  have hmsb : (BitVec.ofInt 32 a).msb = false := by
    rw [BitVec.msb_eq_decide, hNat]; simp; omega
  have hss : (BitVec.ofInt 32 a).sshiftRight sh.toNat = BitVec.ofInt 32 a >>> sh.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_sshiftRight_of_msb_false hmsb, BitVec.toNat_ushiftRight])
  have hlt : a.toNat / 2 ^ sh.toNat < 2 ^ 31 := by
    rw [← Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (by omega)
  have htoInt : ((BitVec.ofInt 32 a).sshiftRight sh.toNat).toInt = ((a.toNat / 2 ^ sh.toNat : Nat) : Int) := by
    rw [hss, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ushiftRight, hNat, Nat.shiftRight_eq_div_pow]
    have hlt2 : 2 * (a.toNat / 2 ^ sh.toNat) < 2 ^ 32 := by omega
    simp only [hlt2, ↓reduceIte]
  change (Option.bind (guard (f := Option) ((0 ≤ sh && sh < ((32 : Nat) : Int)) = true)) fun _ =>
      some (AbsVal.int .i32 ((BitVec.ofInt 32 a).sshiftRight sh.toNat).toInt)) = _
  rw [hg, Option.bind_some, htoInt]

@[c_vc low] theorem evalCast_u8_mod (k : IntKind) (v : Int) :
    PureEval.evalCast (.int .u8) (.int k v) = some (.int .u8 (v % 256)) := by
  have hnorm : PureEval.normInt .u8 v = v % 256 := by
    unfold PureEval.normInt
    simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt]
    have hnn : 0 ≤ v % ((2 ^ 8 : Nat) : Int) := Int.emod_nonneg v (by decide)
    have h256 : ((2 ^ 8 : Nat) : Int) = 256 := by decide
    rw [h256, Int.toNat_of_nonneg (by rw [← h256]; exact hnn)]
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast, hnorm]

@[c_vc low] theorem evalCast_u64_mod (k : IntKind) (v : Int) :
    PureEval.evalCast (.int .u64) (.int k v) = some (.int .u64 (v % 18446744073709551616)) := by
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast, normInt_u64_eq_emod]

@[c_vc] theorem evalIntBin_u64_shr {k2 : IntKind} {a sh : Int}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64) (hsh1 : 0 ≤ sh) (hsh2 : sh < 64) :
    PureEval.evalIntBin .shr (.int .u64 a) (.int k2 sh) =
      some (.int .u64 ((a.toNat / 2 ^ sh.toNat : Nat) : Int)) := by
  have hNat : (BitVec.ofInt 64 a).toNat = a.toNat := by
    rw [BitVec.toNat_ofInt]
    have hmod : a % ((2 ^ 64 : Nat) : Int) = a := Int.emod_eq_of_lt ha1 (by omega)
    rw [hmod]
  have hg : guard (f := Option) ((0 ≤ sh && sh < ((64 : Nat) : Int)) = true) = some () := by
    simp only [guard, pure, Pure.pure, Bool.and_eq_true, decide_eq_true_eq]
    exact ite_eq_left_iff.mpr (fun h => absurd ⟨hsh1, hsh2⟩ h)
  change (Option.bind (guard (f := Option) ((0 ≤ sh && sh < ((64 : Nat) : Int)) = true)) fun _ =>
      some (AbsVal.int .u64 ((BitVec.ofInt 64 a >>> sh.toNat).toNat : Int))) = _
  rw [hg]
  simp only [Option.bind, BitVec.toNat_ushiftRight, hNat, Nat.shiftRight_eq_div_pow]

private theorem emod_pow_of_le {w m : Nat} (hm : m ≤ w) (a : Int) :
    ((a % ((2 ^ w : Nat) : Int)).toNat % 2 ^ m : Nat) = a % ((2 ^ m : Nat) : Int) := by
  have hposW : (0 : Int) < ((2 ^ w : Nat) : Int) := Int.ofNat_lt.mpr (Nat.two_pow_pos w)
  have hnnW : 0 ≤ a % ((2 ^ w : Nat) : Int) := Int.emod_nonneg a (Int.ne_of_gt hposW)
  have hq : 2 ^ w = 2 ^ m * 2 ^ (w - m) := by rw [← Nat.pow_add, Nat.add_sub_of_le hm]
  have hdvd : ((2 ^ m : Nat) : Int) ∣ ((2 ^ w : Nat) : Int) := ⟨(2 ^ (w - m) : Nat), by exact_mod_cast hq⟩
  rw [Int.natCast_emod, Int.toNat_of_nonneg hnnW, Int.emod_emod_of_dvd a hdvd]

private theorem bitVec_ofInt_and_mask_toNat {w m : Nat} (hm : m ≤ w) (a : Int) :
    ((BitVec.ofInt w a &&& BitVec.ofInt w (((2 ^ m - 1 : Nat) : Int))).toNat : Int) =
      a % ((2 ^ m : Nat) : Int) := by
  rw [BitVec.toNat_and, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hlt : 2 ^ m - 1 < 2 ^ w := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos m) Nat.zero_lt_one)
    (Nat.pow_le_pow_right (by decide) hm)
  have hmaskMod : (((2 ^ m - 1 : Nat) : Int) % ((2 ^ w : Nat) : Int)).toNat = 2 ^ m - 1 := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt), Int.toNat_natCast]
  rw [hmaskMod, Nat.and_two_pow_sub_one_eq_mod]
  exact emod_pow_of_le hm a

theorem evalIntBin_u64_bitAnd_mask {m : Nat} (hm : m ≤ 64) (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .u64 a) (.int .u64 ((2 ^ m - 1 : Nat) : Int)) =
      some (.int .u64 (a % ((2 ^ m : Nat) : Int))) := by
  change some (AbsVal.int .u64 ((BitVec.ofInt 64 a &&& BitVec.ofInt 64 (((2 ^ m - 1 : Nat) : Int))).toNat : Int)) = _
  rw [bitVec_ofInt_and_mask_toNat hm a]

theorem evalIntBin_i64_bitAnd_mask {m : Nat} (hm : m < 64) (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .i64 a) (.int .i64 ((2 ^ m - 1 : Nat) : Int)) =
      some (.int .i64 (a % ((2 ^ m : Nat) : Int))) := by
  change some (AbsVal.int .i64 (BitVec.ofInt 64 a &&& BitVec.ofInt 64 (((2 ^ m - 1 : Nat) : Int))).toInt) = _
  have hNat := bitVec_ofInt_and_mask_toNat (w := 64) (Nat.le_of_lt hm) a
  have hltM : a % ((2 ^ m : Nat) : Int) < ((2 ^ m : Nat) : Int) :=
    Int.emod_lt_of_pos a (Int.ofNat_lt.mpr (Nat.two_pow_pos m))
  have hle63 : 2 ^ m ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hcond : 2 * (BitVec.ofInt 64 a &&& BitVec.ofInt 64 (((2 ^ m - 1 : Nat) : Int))).toNat < 2 ^ 64 := by
    omega
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [hcond, ↓reduceIte, hNat]

@[c_vc] theorem evalIntBin_i64_bitAnd_neg1 {a : Int}
    (ha1 : -9223372036854775808 ≤ a) (ha2 : a ≤ 9223372036854775807) :
    PureEval.evalIntBin .bitAnd (.int .i64 a) (.int .i64 (-1)) = some (.int .i64 a) := by
  change some (AbsVal.int .i64 (BitVec.ofInt 64 a &&& BitVec.ofInt 64 (-1)).toInt) = _
  have hAll : BitVec.ofInt 64 (-1) = BitVec.allOnes 64 := rfl
  rw [hAll, BitVec.and_allOnes, BitVec.toInt_ofInt]
  congr 2
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem evalIntBin_u32_bitAnd_mask {m : Nat} (hm : m ≤ 32) (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .u32 a) (.int .u32 ((2 ^ m - 1 : Nat) : Int)) =
      some (.int .u32 (a % ((2 ^ m : Nat) : Int))) := by
  change some (AbsVal.int .u32 ((BitVec.ofInt 32 a &&& BitVec.ofInt 32 (((2 ^ m - 1 : Nat) : Int))).toNat : Int)) = _
  rw [bitVec_ofInt_and_mask_toNat hm a]

theorem evalIntBin_i32_bitAnd_mask {m : Nat} (hm : m < 32) (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .i32 a) (.int .i32 ((2 ^ m - 1 : Nat) : Int)) =
      some (.int .i32 (a % ((2 ^ m : Nat) : Int))) := by
  change some (AbsVal.int .i32 (BitVec.ofInt 32 a &&& BitVec.ofInt 32 (((2 ^ m - 1 : Nat) : Int))).toInt) = _
  have hNat := bitVec_ofInt_and_mask_toNat (w := 32) (Nat.le_of_lt hm) a
  have hltM : a % ((2 ^ m : Nat) : Int) < ((2 ^ m : Nat) : Int) :=
    Int.emod_lt_of_pos a (Int.ofNat_lt.mpr (Nat.two_pow_pos m))
  have hle31 : 2 ^ m ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have hcond : 2 * (BitVec.ofInt 32 a &&& BitVec.ofInt 32 (((2 ^ m - 1 : Nat) : Int))).toNat < 2 ^ 32 := by
    omega
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [hcond, ↓reduceIte, hNat]

@[c_vc high] theorem evalIntBin_i32_bitAnd_3 (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .i32 a) (.int .i32 3) = some (.int .i32 (a % 4)) :=
  evalIntBin_i32_bitAnd_mask (m := 2) (by decide) a

@[c_vc high] theorem evalIntBin_i32_bitAnd_15 (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .i32 a) (.int .i32 15) = some (.int .i32 (a % 16)) :=
  evalIntBin_i32_bitAnd_mask (m := 4) (by decide) a

@[c_vc high] theorem evalIntBin_i32_bitAnd_63 (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .i32 a) (.int .i32 63) = some (.int .i32 (a % 64)) :=
  evalIntBin_i32_bitAnd_mask (m := 6) (by decide) a

@[c_vc high] theorem evalIntBin_i32_bitAnd_255 (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .i32 a) (.int .i32 255) = some (.int .i32 (a % 256)) :=
  evalIntBin_i32_bitAnd_mask (m := 8) (by decide) a

@[c_vc high] theorem evalIntBin_i32_bitAnd_65535 (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .i32 a) (.int .i32 65535) = some (.int .i32 (a % 65536)) :=
  evalIntBin_i32_bitAnd_mask (m := 16) (by decide) a

@[c_vc] theorem evalIntBin_u32_bitAnd_15 (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .u32 a) (.int .u32 15) = some (.int .u32 (a % 16)) :=
  evalIntBin_u32_bitAnd_mask (m := 4) (by decide) a

@[c_vc] theorem evalIntBin_u32_bitAnd_63 (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .u32 a) (.int .u32 63) = some (.int .u32 (a % 64)) :=
  evalIntBin_u32_bitAnd_mask (m := 6) (by decide) a

@[c_vc] theorem evalIntBin_u32_bitAnd_255 (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .u32 a) (.int .u32 255) = some (.int .u32 (a % 256)) :=
  evalIntBin_u32_bitAnd_mask (m := 8) (by decide) a

@[c_vc] theorem evalIntBin_u64_bitAnd_255 (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .u64 a) (.int .u64 255) = some (.int .u64 (a % 256)) :=
  evalIntBin_u64_bitAnd_mask (m := 8) (by decide) a

@[c_vc] theorem evalIntBin_u64_bitAnd_65535 (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .u64 a) (.int .u64 65535) = some (.int .u64 (a % 65536)) :=
  evalIntBin_u64_bitAnd_mask (m := 16) (by decide) a

@[c_vc] theorem evalIntBin_u64_bitAnd_i32max (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .u64 a) (.int .u64 2147483647) =
      some (.int .u64 (a % 2147483648)) :=
  evalIntBin_u64_bitAnd_mask (m := 31) (by decide) a

@[c_vc] theorem evalIntBin_u64_bitAnd_u32max (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .u64 a) (.int .u64 4294967295) =
      some (.int .u64 (a % 4294967296)) :=
  evalIntBin_u64_bitAnd_mask (m := 32) (by decide) a

@[c_vc] theorem evalIntBin_u64_bitAnd_i64max (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .u64 a) (.int .u64 9223372036854775807) =
      some (.int .u64 (a % 9223372036854775808)) :=
  evalIntBin_u64_bitAnd_mask (m := 63) (by decide) a

@[c_vc] theorem evalIntBin_u64_bitAnd_u64max {a : Int} (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64) :
    PureEval.evalIntBin .bitAnd (.int .u64 a) (.int .u64 18446744073709551615) =
      some (.int .u64 a) := by
  have h := evalIntBin_u64_bitAnd_mask (m := 64) (by decide) a
  rwa [Int.emod_eq_of_lt ha1 (by omega)] at h

@[c_vc] theorem evalIntBin_i64_bitAnd_65535 (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .i64 a) (.int .i64 65535) = some (.int .i64 (a % 65536)) :=
  evalIntBin_i64_bitAnd_mask (m := 16) (by decide) a

@[c_vc] theorem evalIntBin_i64_bitAnd_i32max (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .i64 a) (.int .i64 2147483647) =
      some (.int .i64 (a % 2147483648)) :=
  evalIntBin_i64_bitAnd_mask (m := 31) (by decide) a

@[c_vc] theorem evalIntBin_i64_bitAnd_u32max (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .i64 a) (.int .i64 4294967295) =
      some (.int .i64 (a % 4294967296)) :=
  evalIntBin_i64_bitAnd_mask (m := 32) (by decide) a

@[c_vc] theorem evalIntBin_u32_bitAnd_65535 (a : Int) :
    PureEval.evalIntBin .bitAnd (.int .u32 a) (.int .u32 65535) = some (.int .u32 (a % 65536)) :=
  evalIntBin_u32_bitAnd_mask (m := 16) (by decide) a

@[c_vc] theorem normInt_i32_bvToInt (bv : BitVec 32) :
    PureEval.normInt .i32 bv.toInt = bv.toInt := by
  unfold PureEval.normInt
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte]
  exact congrArg BitVec.toInt (BitVec.ofInt_toInt (x := bv))

@[c_vc] theorem evalCast_i32_bvToInt (bv : BitVec 32) :
    PureEval.evalCast (.int .i32) (.int .i32 bv.toInt) = some (.int .i32 bv.toInt) := by
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast,
    normInt_i32_bvToInt]

@[c_vc] theorem bv32_ofInt_toInt (bv : BitVec 32) : BitVec.ofInt 32 bv.toInt = bv :=
  BitVec.ofInt_toInt

@[c_vc] theorem evalIntBin_i32_bitOr (a b : Int) :
    PureEval.evalIntBin .bitOr (.int .i32 a) (.int .i32 b) =
      some (.int .i32 (BitVec.ofInt 32 a ||| BitVec.ofInt 32 b).toInt) := rfl

@[c_vc] theorem evalIntBin_i32_bitXor (a b : Int) :
    PureEval.evalIntBin .bitXor (.int .i32 a) (.int .i32 b) =
      some (.int .i32 (BitVec.ofInt 32 a ^^^ BitVec.ofInt 32 b).toInt) := rfl

@[c_vc low] theorem evalIntBin_i32_bitAnd (a b : Int) :
    PureEval.evalIntBin .bitAnd (.int .i32 a) (.int .i32 b) =
      some (.int .i32 (BitVec.ofInt 32 a &&& BitVec.ofInt 32 b).toInt) := rfl

theorem bv_toInt_eq_zero_iff {w : Nat} (bv : BitVec w) : bv.toInt = 0 ↔ bv = 0#w := by
  constructor
  · intro h
    have := congrArg (BitVec.ofInt w) h
    rw [BitVec.ofInt_toInt] at this
    exact this
  · rintro rfl; simp

theorem bv32_or_toInt_eq_zero_iff (x y : BitVec 32) :
    (x ||| y).toInt = 0 ↔ x.toInt = 0 ∧ y.toInt = 0 := by
  rw [bv_toInt_eq_zero_iff, bv_toInt_eq_zero_iff, bv_toInt_eq_zero_iff]
  constructor
  · intro h
    have hNat : x.toNat ||| y.toNat = 0 := by
      have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_or] using this
    rw [Nat.or_eq_zero_iff] at hNat
    exact ⟨BitVec.eq_of_toNat_eq (by simpa using hNat.1),
      BitVec.eq_of_toNat_eq (by simpa using hNat.2)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem bv32_xor_toInt_eq_zero_iff (x y : BitVec 32) :
    (x ^^^ y).toInt = 0 ↔ x = y := by
  rw [bv_toInt_eq_zero_iff, BitVec.xor_eq_zero_iff]

theorem bv32_ofInt_eq_iff {x y : Int}
    (hx1 : -2147483648 ≤ x) (hx2 : x ≤ 2147483647)
    (hy1 : -2147483648 ≤ y) (hy2 : y ≤ 2147483647) :
    BitVec.ofInt 32 x = BitVec.ofInt 32 y ↔ x = y := by
  constructor
  · intro h
    have ht := congrArg BitVec.toInt h
    have hx : (BitVec.ofInt 32 x).toInt = x := normInt_i32_of_bounds hx1 hx2
    have hy : (BitVec.ofInt 32 y).toInt = y := normInt_i32_of_bounds hy1 hy2
    omega
  · rintro rfl; rfl

/-- Signed `i8` interpretation of an unsigned byte `b : UInt8` (`-128 .. 127`). -/
def u8ToI8 (b : UInt8) : Int :=
  if b.toNat < 128 then (b.toNat : Int) else (b.toNat : Int) - 256

theorem u8ToI8_bounds (b : UInt8) : -128 ≤ u8ToI8 b ∧ u8ToI8 b ≤ 127 := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  unfold u8ToI8; split <;> omega

theorem u8ToI8_eq_zero_iff (b : UInt8) : u8ToI8 b = 0 ↔ b = 0 := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  constructor
  · intro h
    have h0 : b.toNat = 0 := by unfold u8ToI8 at h; split at h <;> omega
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h0))
  · rintro rfl; rfl

theorem u8ToI8_inj {a b : UInt8} : u8ToI8 a = u8ToI8 b ↔ a = b := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  constructor
  · intro h
    have hn : a.toNat = b.toNat := by unfold u8ToI8 at h; split at h <;> split at h <;> omega
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
  · rintro rfl; rfl

@[c_vc] theorem u8ToI8_zero : u8ToI8 0 = 0 := rfl

@[c_vc] theorem normInt_u8_u8ToI8 (b : UInt8) :
    PureEval.normInt .u8 (u8ToI8 b) = (b.toNat : Int) := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  unfold PureEval.normInt u8ToI8
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt]
  split
  · have hmod : (b.toNat : Int) % ((2 ^ 8 : Nat) : Int) = (b.toNat : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
    rw [hmod]; omega
  · have hmod : ((b.toNat : Int) - 256) % ((2 ^ 8 : Nat) : Int) = (b.toNat : Int) := by
      have h1 : (b.toNat : Int) - 256 = (b.toNat : Int) + (-1) * ((2 ^ 8 : Nat) : Int) := by omega
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
    rw [hmod]; omega

@[c_vc] theorem normInt_i8_u8ToI8 (b : UInt8) :
    PureEval.normInt .i8 (u8ToI8 b) = u8ToI8 b :=
  normInt_i8_of_bounds (u8ToI8_bounds b).1 (u8ToI8_bounds b).2

@[c_vc] theorem normInt_i8_u8 (b : UInt8) :
    PureEval.normInt .i8 (b.toNat : Int) = u8ToI8 b := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  unfold PureEval.normInt u8ToI8
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.toInt_ofInt]
  change Int.bmod (b.toNat : Int) 256 = _
  split
  · exact Int.bmod_eq_of_le (m := 256) (by omega) (by omega)
  · have h1 : (b.toNat : Int) = ((b.toNat : Int) - 256) + 1 * ((256 : Nat) : Int) := by omega
    have h2 : (b.toNat : Int).bmod 256 = ((b.toNat : Int) - 256).bmod 256 := by
      conv => lhs; rw [h1]
      exact Int.add_mul_bmod_self_right _ _ _
    rw [h2]
    exact Int.bmod_eq_of_le (by omega) (by omega)

@[c_vc] theorem evalCast_u8_u8ToI8 (k : IntKind) (b : UInt8) :
    PureEval.evalCast (.int .u8) (.int k (u8ToI8 b)) = some (.int .u8 (b.toNat : Int)) := by
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast,
    normInt_u8_u8ToI8]

@[c_vc] theorem evalCast_i8_u8ToI8 (k : IntKind) (b : UInt8) :
    PureEval.evalCast (.int .i8) (.int k (u8ToI8 b)) = some (.int .i8 (u8ToI8 b)) := by
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast,
    normInt_i8_u8ToI8]

@[c_vc] theorem evalCast_i8_u8 (k : IntKind) (b : UInt8) :
    PureEval.evalCast (.int .i8) (.int k (b.toNat : Int)) = some (.int .i8 (u8ToI8 b)) := by
  simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast,
    normInt_i8_u8]

@[c_vc] theorem evalCast_u8_u8 (k : IntKind) (b : UInt8) :
    PureEval.evalCast (.int .u8) (.int k (b.toNat : Int)) = some (.int .u8 (b.toNat : Int)) := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  exact evalCast_u8_of_bounds (Int.natCast_nonneg _) (by omega)

@[c_vc] theorem evalCast_i32_u8ToI8 (k : IntKind) (b : UInt8) :
    PureEval.evalCast (.int .i32) (.int k (u8ToI8 b)) = some (.int .i32 (u8ToI8 b)) := by
  have hb := u8ToI8_bounds b
  exact evalCast_i32_of_int (by omega) (by omega)

@[c_vc] theorem evalCast_i32_u8 (k : IntKind) (b : UInt8) :
    PureEval.evalCast (.int .i32) (.int k (b.toNat : Int)) = some (.int .i32 (b.toNat : Int)) := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  exact evalCast_i32_of_int (by omega) (by omega)

@[c_vc] theorem evalCast_u32_u8 (k : IntKind) (b : UInt8) :
    PureEval.evalCast (.int .u32) (.int k (b.toNat : Int)) = some (.int .u32 (b.toNat : Int)) := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  exact evalCast_u32_of_int (by omega) (by omega)

@[c_vc] theorem evalCast_u64_u8 (k : IntKind) (b : UInt8) :
    PureEval.evalCast (.int .u64) (.int k (b.toNat : Int)) = some (.int .u64 (b.toNat : Int)) := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  exact evalCast_u64_of_int (by omega) (by omega)

@[c_vc] theorem toNat_natCast_vc (n : Nat) : (n : Int).toNat = n := rfl

@[c_vc] theorem toNat_ofNat_vc (n : Nat) : (Int.ofNat n).toNat = n := rfl

@[c_vc high] theorem evalIntBin_u32_bitOr_nat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    PureEval.evalIntBin .bitOr (.int .u32 (a : Int)) (.int .u32 (b : Int)) =
      some (.int .u32 ((a ||| b : Nat) : Int)) := by
  simpa only [Int.toNat_natCast] using
    evalIntBin_u32_bitOr (a := (a : Int)) (b := (b : Int)) (by omega) (by omega) (by omega) (by omega)

@[c_vc high] theorem evalIntBin_u64_bitOr_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    PureEval.evalIntBin .bitOr (.int .u64 (a : Int)) (.int .u64 (b : Int)) =
      some (.int .u64 ((a ||| b : Nat) : Int)) := by
  simpa only [Int.toNat_natCast] using
    evalIntBin_u64_bitOr (a := (a : Int)) (b := (b : Int)) (by omega) (by omega) (by omega) (by omega)

@[c_vc high] theorem evalIntBin_u64_bitXor_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    PureEval.evalIntBin .bitXor (.int .u64 (a : Int)) (.int .u64 (b : Int)) =
      some (.int .u64 ((a ^^^ b : Nat) : Int)) := by
  simpa only [Int.toNat_natCast] using
    evalIntBin_u64_bitXor (a := (a : Int)) (b := (b : Int)) (by omega) (by omega) (by omega) (by omega)

@[c_vc high] theorem evalIntBin_u32_shl_u8_le24 {k2 : IntKind} {b : UInt8} {sh : Int}
    (hsh1 : 0 ≤ sh) (hsh2 : sh ≤ 24) :
    PureEval.evalIntBin .shl (.int .u32 (b.toNat : Int)) (.int k2 sh) =
      some (.int .u32 ((b.toNat * 2 ^ sh.toNat : Nat) : Int)) := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  have hpow : 2 ^ sh.toNat ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : b.toNat * 2 ^ sh.toNat < 2 ^ 32 := by
    have h1 := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos sh.toNat)
    have h2 := Nat.mul_le_mul_left 256 hpow
    omega
  have h := evalIntBin_u32_shl (k2 := k2) (a := (b.toNat : Int)) (sh := sh) (by omega) (by omega) hsh1 (by omega)
  simpa only [Int.toNat_natCast, Nat.mod_eq_of_lt hmul] using h

@[c_vc high] theorem evalIntBin_u32_shl_u8 {k2 : IntKind} {b : UInt8} {sh : Int}
    (hsh1 : 0 ≤ sh) (hsh2 : sh < 32) :
    PureEval.evalIntBin .shl (.int .u32 (b.toNat : Int)) (.int k2 sh) =
      some (.int .u32 (((b.toNat * 2 ^ sh.toNat) % 2 ^ 32 : Nat) : Int)) := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  simpa only [Int.toNat_natCast] using
    evalIntBin_u32_shl (k2 := k2) (a := (b.toNat : Int)) (sh := sh) (by omega) (by omega) hsh1 hsh2

@[c_vc high] theorem evalIntBin_u32_bitOr_u8_r {a : Int} {b : UInt8}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 32) :
    PureEval.evalIntBin .bitOr (.int .u32 a) (.int .u32 (b.toNat : Int)) =
      some (.int .u32 ((a.toNat ||| b.toNat : Nat) : Int)) := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  simpa only [Int.toNat_natCast] using
    evalIntBin_u32_bitOr (a := a) (b := (b.toNat : Int)) ha1 ha2 (by omega) (by omega)

@[c_vc high] theorem evalIntBin_u64_bitOr_u8_r {a : Int} {b : UInt8}
    (ha1 : 0 ≤ a) (ha2 : a < 2 ^ 64) :
    PureEval.evalIntBin .bitOr (.int .u64 a) (.int .u64 (b.toNat : Int)) =
      some (.int .u64 ((a.toNat ||| b.toNat : Nat) : Int)) := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  simpa only [Int.toNat_natCast] using
    evalIntBin_u64_bitOr (a := a) (b := (b.toNat : Int)) ha1 ha2 (by omega) (by omega)

@[c_vc] theorem u8_ofNat_bv8_u8ToI8 (b : UInt8) :
    UInt8.ofNat (BitVec.ofInt 8 (u8ToI8 b)).toNat = b := by
  have h : ((BitVec.ofInt 8 (u8ToI8 b)).toNat : Int) = (b.toNat : Int) := normInt_u8_u8ToI8 b
  have hNat : (BitVec.ofInt 8 (u8ToI8 b)).toNat = b.toNat := Int.ofNat.inj h
  rw [hNat]
  exact UInt8.ofNat_toNat

@[c_vc] theorem u8_ofNat_bv8_u8 (b : UInt8) :
    UInt8.ofNat (BitVec.ofInt 8 (b.toNat : Int)).toNat = b := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  have hNat : (BitVec.ofInt 8 (b.toNat : Int)).toNat = b.toNat := by
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast]
  rw [hNat]
  exact UInt8.ofNat_toNat

@[c_vc] theorem getElem?_map_some {bs : List UInt8} {i : Nat} (hi : i < bs.length) :
    (bs.map some)[i]? = some (some (bs[i]'hi)) := by
  simp [hi]

@[c_vc] theorem getElem?_cstr_gen {s : List UInt8} {i : Nat} (hi : i ≤ s.length) :
    (s.map some ++ [some (0 : UInt8)])[i]? = some (some (s.getD i 0)) := by
  by_cases hlt : i < s.length
  · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_eq_getElem (by simp [hlt])]
    simp [List.getD, hlt]
  · have heq : i = s.length := by omega
    subst heq
    rw [List.getElem?_append_right (by simp)]
    simp [List.getD]

theorem cstr_getD_eq_zero_iff {s : List UInt8} (hNoNul : s.all (· != 0) = true)
    {i : Nat} (hi : i ≤ s.length) :
    s.getD i 0 = 0 ↔ i = s.length := by
  by_cases hlt : i < s.length
  · simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    have hmem : s[i]'hlt ∈ s := List.getElem_mem hlt
    have hne : (s[i]'hlt != 0) = true := (List.all_eq_true.mp hNoNul) _ hmem
    have hne' : s[i]'hlt ≠ 0 := bne_iff_ne.mp hne
    exact ⟨fun h => False.elim (hne' h), fun h => by omega⟩
  · have heq : i = s.length := by omega
    subst heq; simp [List.getD]

/-- Constant-time XOR/OR step: `m ||| (u8ToI8 c1 ^^^ u8ToI8 c2) = 0 ↔ m = 0 ∧ c1 = c2`. -/
theorem bv32_match_step_eq_zero_iff (m : BitVec 32) (c1 c2 : UInt8) :
    (m ||| (BitVec.ofInt 32 (u8ToI8 c1) ^^^ BitVec.ofInt 32 (u8ToI8 c2))) = 0 ↔
      m = 0 ∧ c1 = c2 := by
  have hz : (0 : BitVec 32) = 0#32 := rfl
  rw [hz, ← bv_toInt_eq_zero_iff, bv32_or_toInt_eq_zero_iff, bv_toInt_eq_zero_iff,
    bv32_xor_toInt_eq_zero_iff]
  constructor
  · rintro ⟨hm0, hx⟩
    have hb1 := u8ToI8_bounds c1; have hb2 := u8ToI8_bounds c2
    exact ⟨hm0, u8ToI8_inj.mp ((bv32_ofInt_eq_iff (by omega) (by omega) (by omega) (by omega)).mp hx)⟩
  · rintro ⟨hm0, rfl⟩; exact ⟨hm0, rfl⟩

/-- Extensionality for two NUL-free byte lists that agree up to `i` and both hit NUL at `i`. -/
theorem cstr_prefix_ext {s1 s2 : List UInt8}
    (hnn1 : s1.all (· != 0) = true) (hnn2 : s2.all (· != 0) = true)
    {i : Nat} (hi1 : i ≤ s1.length) (hi2 : i ≤ s2.length)
    (hpre : ∀ j < i, s1.getD j 0 = s2.getD j 0)
    (hz1 : s1.getD i 0 = 0) (hz2 : s2.getD i 0 = 0) : s1 = s2 := by
  have heq1 : i = s1.length := (cstr_getD_eq_zero_iff hnn1 hi1).mp hz1
  have heq2 : i = s2.length := (cstr_getD_eq_zero_iff hnn2 hi2).mp hz2
  exact List.ext_getElem (by omega) fun j hj1 hj2 => by
    have := hpre j (by omega); simpa [List.getD, hj1, hj2] using this

/-- Byte-by-byte mapped prefix step on a destination byte slice `dstBs`. -/
theorem cstr_slice_set_step (f : UInt8 → UInt8) (dstBs : List (Option UInt8)) (s : List UInt8)
    {k : Nat} (hk : k ≤ s.length) (hkl : k < dstBs.length) :
    let cur := ((s ++ [0]).take k).map (fun c => some (f c)) ++ dstBs.drop k
    cur.take k ++ [some (f (s.getD k 0))] ++ cur.drop (k + 1) =
      ((s ++ [0]).take (k + 1)).map (fun c => some (f c)) ++ dstBs.drop (k + 1) := by
  intro cur
  have h1 : (((s ++ [0]).take k).map (fun c => some (f c))).length = k := by simp; omega
  have htk : cur.take k = ((s ++ [0]).take k).map (fun c => some (f c)) := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdr : cur.drop (k + 1) = dstBs.drop (k + 1) := by
    rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop, h1]
    congr 1; omega
  have hget : (s ++ [0])[k]? = some (s.getD k 0) := by
    by_cases hlt : k < s.length
    · simp [List.getElem?_append_left hlt, List.getD, hlt]
    · have : k = s.length := by omega
      subst this; simp [List.getD]
  have htk1 : (s ++ [0]).take (k + 1) = (s ++ [0]).take k ++ [s.getD k 0] := by
    rw [List.take_add_one, hget]; simp
  rw [htk, hdr, htk1, List.map_append]; simp [List.append_assoc]

@[c_vc] theorem evalPtrAdd_const (tags : TypeEnv) (p : AbsVal) (ty : CTy) (idx : Int) :
    PureEval.evalPtrAdd tags p (.const_ ty) idx = PureEval.evalPtrAdd tags p ty idx := by
  cases p <;> simp only [PureEval.evalPtrAdd, sizeofTy] <;> rfl

@[c_vc] theorem evalPtrAdd_byte (tags : TypeEnv) {b lo hi : Nat} {off idx : Int}
    (h0 : 0 ≤ off + idx) (h63 : off + idx < 2 ^ 63)
    (hlo : lo ≤ (off + idx).toNat) (hhi : (off + idx).toNat ≤ hi) :
    PureEval.evalPtrAdd tags (.ptr b off lo hi) (.int .i8) idx =
      some (.ptr b (off + idx) lo hi) := by
  have hsz : sizeofTy tags (.int .i8) = 1 := rfl
  have h63' : off + idx < 9223372036854775808 := by omega
  simp [PureEval.evalPtrAdd, hsz, h0, h63', hlo, hhi]

@[c_vc] theorem evalPtrAdd_u8 (tags : TypeEnv) {b lo hi : Nat} {off idx : Int}
    (h0 : 0 ≤ off + idx) (h63 : off + idx < 2 ^ 63)
    (hlo : lo ≤ (off + idx).toNat) (hhi : (off + idx).toNat ≤ hi) :
    PureEval.evalPtrAdd tags (.ptr b off lo hi) (.int .u8) idx =
      some (.ptr b (off + idx) lo hi) := by
  have hsz : sizeofTy tags (.int .u8) = 1 := rfl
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

@[c_vc] theorem evalCast_u64_of_ite_bool {k : Core.IntKind} (c : Bool) :
    PureEval.evalCast (.int .u64) (.int k (if c then 1 else 0)) =
      some (.int .u64 (if c then 1 else 0)) := by cases c <;> rfl

@[c_vc] theorem evalCast_i32_of_ite_bool {k : Core.IntKind} (c : Bool) :
    PureEval.evalCast (.int .i32) (.int k (if c then 1 else 0)) =
      some (.int .i32 (if c then 1 else 0)) := by cases c <;> rfl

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
