import Logic.Interface.WPRules
import Logic.Interface.SimpSets

/-!
# Proof-Producing, Semantic-Agnostic Pure-Math VCGen (`Logic.Interface.VCGen`)

Pillar 3: Mechanically reduces Core-IR statements into purely mathematical
verification conditions (`Prop` over `Int`/`AbsVal`/`Bool`) using ONLY the
opaque rules of `Logic.Interface.WPRules` — ZERO imports of `Semantics/` and
ZERO MetaM symbolic execution over operational continuations!
-/

namespace Logic.Interface.VCGen

open Core Logic.Interface

/-- Pure mathematical VC transformer for straight-line + branching + return statements:
reduces `s` directly into a pure mathematical precondition `AbsEnv → Prop` given pure
postconditions `Q : AbsEnv → Prop` and `R : AbsVal → Prop` (preserving an arbitrary
opaque heap frame `Hframe : IProp L.Heap`). -/
def pureVC (fn : FnDef) : Stmt → (AbsEnv → Prop) → (AbsVal → Prop) → (AbsEnv → Prop)
  | .skip, Q, _ => Q
  | .seq s1 s2, Q, R => pureVC fn s1 (pureVC fn s2 Q R) R
  | .setLocal name rhs, Q, _ => fun env =>
    ∃ v v', PureEval.evalExpr env rhs = some v ∧
      castLocal (fnLocalTys fn) name v = some v' ∧
      Q (env.update name v')
  | .ifElse cond t e, Q, R => fun env =>
    ∃ v b, PureEval.evalExpr env cond = some v ∧
      PureEval.isTruthy v = some b ∧
      (if b then pureVC fn t Q R env else pureVC fn e Q R env)
  | .returnStmt (some e), _, R => fun env =>
    ∃ v rv, PureEval.evalExpr env e = some v ∧
      PureEval.evalCast fn.retTy v = some rv ∧
      R rv
  | .returnStmt none, _, R => fun _ =>
    fn.retTy.isVoid = true ∧ R .void
  | _, _, _ => fun _ => False

/-- Pure mathematical soundness of `pureVC` strictly against ANY abstract `L : CProgramLogic`.
Every generated obligation is 100% pure mathematics (zero `Semantics`, zero `Step`, zero `Mem`),
and any heap frame `F` passes through untouched! -/
theorem pureVC_sound (L : CProgramLogic) (prog : Program) (fn : FnDef)
    (s : Stmt) (Q : AbsEnv → Prop) (R : AbsVal → Prop) (F : IProp L.Heap) :
    ∀ env,
      pureVC fn s Q R env →
      IProp.entails F
        (L.wp prog fn s (fun e h => Q e ∧ F h) (fun rv h => R rv ∧ F h) env) := by
  induction s generalizing Q with
  | skip =>
    intro env hvc h hF
    exact L.wp_skip prog fn _ _ env h ⟨hvc, hF⟩
  | seq s1 s2 ih1 ih2 =>
    intro env hvc h hF
    have h1 := ih1 (pureVC fn s2 Q R) env hvc h hF
    apply L.wp_seq prog fn s1 s2 _ _ env h
    refine L.wp_conseq prog fn s1 _ _ _ _ env ?_ (fun _ => IProp.entails_refl _) h h1
    intro e' h' ⟨hvc2, hF'⟩
    exact ih2 Q e' hvc2 h' hF'
  | setLocal name rhs =>
    intro env ⟨v, v', he, hc, hq⟩ h hF
    exact L.wp_setLocal prog fn name rhs v v' _ _ env he hc h ⟨hq, hF⟩
  | ifElse cond t e iht ihe =>
    intro env ⟨v, b, he, ht, hbr⟩ h hF
    apply L.wp_if prog fn cond t e v b _ _ env he ht h
    cases b with
    | true => exact iht Q env hbr h hF
    | false => exact ihe Q env hbr h hF
  | returnStmt val? =>
    cases val? with
    | none =>
      intro env ⟨hvoid, hr⟩ h hF
      exact L.wp_return_void prog fn _ _ env hvoid h ⟨hr, hF⟩
    | some e =>
      intro env ⟨v, rv, he, hc, hr⟩ h hF
      exact L.wp_return_expr prog fn e v rv _ _ env he hc h ⟨hr, hF⟩
  | _ =>
    intro _ hvc; cases hvc

/-! ## Reusable Pure-Math Integer VC Lemmas (`@[c_vc]`) -/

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

theorem evalCast_i32_inv {v : AbsVal}
    (h : PureEval.evalCast (.int .i32) v = some v) :
    ∃ iv : Int, v = .int .i32 iv ∧ -2147483648 ≤ iv ∧ iv ≤ 2147483647 := by
  cases v with
  | int k iv =>
    simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast] at h
    rcases h with ⟨hk, hiv⟩
    subst hk
    refine ⟨iv, rfl, ?_, ?_⟩
    · rw [← hiv]
      simp only [PureEval.normInt, IntKind.signed, IntKind.bits, ↓reduceIte]
      have hb := @BitVec.le_toInt 32 (BitVec.ofInt 32 iv)
      omega
    · rw [← hiv]
      simp only [PureEval.normInt, IntKind.signed, IntKind.bits, ↓reduceIte]
      have hb := @BitVec.toInt_lt 32 (BitVec.ofInt 32 iv)
      omega
  | void | bool _ | flt _ _ | ptr _ _ _ _ | fnPtr _ _ | null =>
    simp [PureEval.evalCast, CTy.unqual, CTy.isVoid, CTy.intKind?, PureEval.ofIntCast] at h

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

/-! ## Reusable 64-Bit Signed Integer VC Lemmas (`@[c_vc]`) -/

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

/-! ## Additional 32-Bit Signed & Unsigned Integer VC Lemmas (`@[c_vc]`) -/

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

/-! ## 64-Bit Unsigned (`size_t`) & 8-Bit Byte (`char` / `unsigned char`) VC Lemmas (`@[c_vc]`) -/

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

/-! ## Reusable WP & Separation-Algebra Combinators (No-Op Loops, Fuel & Byte-Slice Focus) -/

/-- Discharges any empty `do {} while (0)` statement (e.g. expanded C `DEBUGASSERT(...)` macro). -/
theorem noop_do_while_zero_wp (L : CProgramLogic) (prog : Program) (fn : FnDef)
    (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap) (env : AbsEnv) :
    IProp.entails (Q env)
      (L.wp prog fn
        (.whileLoop (.intLit .i32 1)
          (.ifElse (.unary .logNot (.intLit .i32 0) (.int .i32)) .breakStmt .skip))
        Q R env) := by
  apply L.wp_while_if_break prog fn _ _ Q Q R env
  intro env' h hQ
  refine ⟨.int .i32 1, true, ?_, rfl, hQ⟩
  simp [PureEval.evalExpr, ofIntExact_i32_of_bounds (v := 0) (by omega) (by omega), PureEval.isTruthy]

/-- Strips a leading empty `do {} while (0)` statement before `rest`. -/
theorem noop_do_while_zero_seq_wp (L : CProgramLogic) (prog : Program) (fn : FnDef)
    (rest : Stmt) (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap) (env : AbsEnv) :
    IProp.entails (L.wp prog fn rest Q R env)
      (L.wp prog fn
        (.seq
          (.whileLoop (.intLit .i32 1)
            (.ifElse (.unary .logNot (.intLit .i32 0) (.int .i32)) .breakStmt .skip))
          rest)
        Q R env) := by
  intro h hwp
  apply L.wp_seq prog fn _ rest Q R env h
  exact noop_do_while_zero_wp L prog fn (L.wp prog fn rest Q R) R env h hwp

/-- Split `StackFuel (a + b) ∗ P` into `StackFuel a ∗ (StackFuel b ∗ P)`. -/
theorem sep_split_fuel (L : CProgramLogic) (a b : Nat) (P : IProp L.Heap) {h : L.Heap} :
    letI : SepAlg L.Heap := L.sepAlg
    (L.StackFuel (a + b) ∗ P) h → (L.StackFuel a ∗ (L.StackFuel b ∗ P)) h := by
  letI : SepAlg L.Heap := L.sepAlg
  intro hH
  exact IProp.sep_assoc_l (L.StackFuel a) (L.StackFuel b) P h
    (IProp.sep_mono (L.stackFuel_split a b) (IProp.entails_refl P) h hH)

/-- Merge `Q` (frame) and `StackFuel a ∗ (StackFuel b ∗ P)` into `StackFuel (a + b) ∗ (P ∗ Q)`
via reflective AC normalization (`SepExpr.cancel_eq`). -/
theorem sep_merge_fuel_right (L : CProgramLogic) (a b : Nat) (P Q : IProp L.Heap)
    {hf hr : L.Heap} (hc : L.sepAlg.compat hf hr)
    (hFrame : Q hf)
    (hRet : (@IProp.sep L.Heap L.sepAlg (L.StackFuel a)
      (@IProp.sep L.Heap L.sepAlg (L.StackFuel b) P)) hr) :
    (@IProp.sep L.Heap L.sepAlg (L.StackFuel (a + b)) (@IProp.sep L.Heap L.sepAlg P Q))
      (L.sepAlg.op hf hr) := by
  letI : SepAlg L.Heap := L.sepAlg
  have hComb : (Q ∗ (L.StackFuel a ∗ (L.StackFuel b ∗ P))) (L.sepAlg.op hf hr) :=
    ⟨hf, hr, hc, rfl, hFrame, hRet⟩
  have hReord : ((L.StackFuel a ∗ L.StackFuel b) ∗ (P ∗ Q)) (L.sepAlg.op hf hr) :=
    SepExpr.cancel_eq
      (fun (k : Nat) => match k with | 0 => Q | 1 => L.StackFuel a | 2 => L.StackFuel b | _ => P)
      (.sep (.atom 0) (.sep (.atom 1) (.sep (.atom 2) (.atom 3))))
      (.sep (.sep (.atom 1) (.atom 2)) (.sep (.atom 3) (.atom 0)))
      (by decide) _ hComb
  exact IProp.sep_mono (L.stackFuel_merge a b) (IProp.entails_refl (P ∗ Q)) _ hReord

/-- Merge `StackFuel b ∗ F` (frame) and `StackFuel a ∗ P` into `StackFuel (a + b) ∗ (P ∗ F)`
via reflective AC normalization (`SepExpr.cancel_eq`). -/
theorem sep_merge_fuel_frame (L : CProgramLogic) (a b : Nat) (F P : IProp L.Heap)
    {hf hr : L.Heap} (hc : L.sepAlg.compat hf hr)
    (hFrame : (@IProp.sep L.Heap L.sepAlg (L.StackFuel b) F) hf)
    (hRet : (@IProp.sep L.Heap L.sepAlg (L.StackFuel a) P) hr) :
    (@IProp.sep L.Heap L.sepAlg (L.StackFuel (a + b)) (@IProp.sep L.Heap L.sepAlg P F))
      (L.sepAlg.op hf hr) := by
  letI : SepAlg L.Heap := L.sepAlg
  have hComb : ((L.StackFuel b ∗ F) ∗ (L.StackFuel a ∗ P)) (L.sepAlg.op hf hr) :=
    ⟨hf, hr, hc, rfl, hFrame, hRet⟩
  have hReord : ((L.StackFuel a ∗ L.StackFuel b) ∗ (P ∗ F)) (L.sepAlg.op hf hr) :=
    SepExpr.cancel_eq
      (fun (k : Nat) => match k with | 0 => L.StackFuel b | 1 => F | 2 => L.StackFuel a | _ => P)
      (.sep (.sep (.atom 0) (.atom 1)) (.sep (.atom 2) (.atom 3)))
      (.sep (.sep (.atom 2) (.atom 0)) (.sep (.atom 3) (.atom 1)))
      (by decide) _ hComb
  exact IProp.sep_mono (L.stackFuel_merge a b) (IProp.entails_refl (P ∗ F)) _ hReord

/-- Focus an arbitrary contiguous subslice `[idx, idx + n)` out of `ByteSlice b off bs`,
returning a reassembly continuation that splices any replacement slice `newMid` (of length `n`)
back into `ByteSlice b off (bs.take idx ++ newMid ++ bs.drop (idx + n))`. -/
theorem byteSlice_focus_at (L : CProgramLogic) (b : Nat) (off : Int)
    (bs : List (Option UInt8)) (idx n : Nat) (hle : idx + n ≤ bs.length) :
    letI : SepAlg L.Heap := L.sepAlg
    IProp.entails (L.ByteSlice b off bs)
      (L.ByteSlice b (off + idx) ((bs.drop idx).take n) ∗
        fun hk => ∀ newMid hp,
          newMid.length = n →
          L.sepAlg.compat hk hp →
          L.ByteSlice b (off + idx) newMid hp →
          L.ByteSlice b off (bs.take idx ++ newMid ++ bs.drop (idx + n)) (L.sepAlg.op hk hp)) := by
  letI : SepAlg L.Heap := L.sepAlg
  intro h hbs
  have hpLen : (bs.take idx).length = idx := by simp; omega
  have hmLen : ((bs.drop idx).take n).length = n := by simp; omega
  have hEq : bs = bs.take idx ++ ((bs.drop idx).take n ++ bs.drop (idx + n)) := by
    have hdrop : (bs.drop idx).take n ++ bs.drop (idx + n) = bs.drop idx := by
      rw [show bs.drop (idx + n) = (bs.drop idx).drop n from by rw [List.drop_drop],
          List.take_append_drop]
    rw [hdrop, List.take_append_drop]
  rw [hEq] at hbs
  have h1 := L.byteSlice_split b off (bs.take idx) ((bs.drop idx).take n ++ bs.drop (idx + n)) h hbs
  rw [hpLen] at h1
  have h2 := IProp.sep_mono (IProp.entails_refl _)
    (L.byteSlice_split b (off + idx) ((bs.drop idx).take n) (bs.drop (idx + n))) h h1
  rw [hmLen] at h2
  have h3 : (L.ByteSlice b (off + idx) ((bs.drop idx).take n) ∗
      (L.ByteSlice b off (bs.take idx) ∗ L.ByteSlice b (off + idx + n) (bs.drop (idx + n)))) h :=
    SepExpr.cancel_eq
      (fun (k : Nat) => match k with
        | 0 => L.ByteSlice b off (bs.take idx)
        | 1 => L.ByteSlice b (off + idx) ((bs.drop idx).take n)
        | _ => L.ByteSlice b (off + idx + n) (bs.drop (idx + n)))
      (.sep (.atom 0) (.sep (.atom 1) (.atom 2)))
      (.sep (.atom 1) (.sep (.atom 0) (.atom 2)))
      (by decide) h h2
  refine IProp.sep_mono (IProp.entails_refl _) ?_ h h3
  intro hk hPS newMid hp hnewLen hc hMid
  have hComb : ((L.ByteSlice b off (bs.take idx) ∗ L.ByteSlice b (off + idx + n) (bs.drop (idx + n))) ∗
      L.ByteSlice b (off + idx) newMid) (L.sepAlg.op hk hp) :=
    ⟨hk, hp, hc, rfl, hPS, hMid⟩
  have hReord : (L.ByteSlice b off (bs.take idx) ∗
      (L.ByteSlice b (off + idx) newMid ∗ L.ByteSlice b (off + idx + n) (bs.drop (idx + n))))
      (L.sepAlg.op hk hp) :=
    SepExpr.cancel_eq
      (fun (k : Nat) => match k with
        | 0 => L.ByteSlice b off (bs.take idx)
        | 1 => L.ByteSlice b (off + idx + n) (bs.drop (idx + n))
        | _ => L.ByteSlice b (off + idx) newMid)
      (.sep (.sep (.atom 0) (.atom 1)) (.atom 2))
      (.sep (.atom 0) (.sep (.atom 2) (.atom 1)))
      (by decide) _ hComb
  have hM1 := IProp.sep_mono (IProp.entails_refl _)
    (fun h' h'P => by
      have hm := L.byteSlice_merge b (off + idx) newMid (bs.drop (idx + n)) h'
      rw [hnewLen] at hm; exact hm h'P) _ hReord
  have hM2 := L.byteSlice_merge b off (bs.take idx) (newMid ++ bs.drop (idx + n)) _ (by rwa [hpLen])
  simpa [List.append_assoc] using hM2

end Logic.Interface.VCGen
