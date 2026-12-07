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
    | none => intro _ hvc; cases hvc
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

end Logic.Interface.VCGen
