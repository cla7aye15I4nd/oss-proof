import Logic.Interface
import Curl.Code.CurlxTimediff
import Curl.Math.Timediff

/-!
# Opaque-Barrier Proof of `lib/curlx/timediff.c` (`Curl.Proof.CurlxTimediff`)

Verifies BOTH functions of the real upstream `libcurl` unit `lib/curlx/timediff.c`
(`Curl.Code.CurlxTimediff.tu`, byte-for-byte ELF `.o` equal to Clang `-O3`):
- `curlx_mstotv(struct timeval *tv, timediff_t ms)` — refines `Curl.Math.mstotvMath`
- `curlx_tvtoms(struct timeval *tv)` — refines `Curl.Math.tvtomsMath`

Demonstrates Pillars 1–4 simultaneously on real struct memory manipulation:
- NEVER imports `Semantics` or `Logic.Soundness`.
- Uses `L.PointsTo`, `L.ValidPtr`, `L.wp_scope`, `L.wp_load_field`, `L.wp_store_field`.
- Pure mathematical bounds and round-trip theorem live in `Curl.Math.Timediff` (0 framework imports).
-/

namespace Curl.Proof.CurlxTimediff

open Core Logic.Interface Logic.Interface.VCGen Curl.Code.CurlxTimediff Curl.Math

/-- Separation-logic representation predicate for an owned `struct timeval` at pointer `tvPtr`. -/
def timevalStruct (L : CProgramLogic) (tags : TypeEnv) (tvPtr : AbsVal)
    (sec? usec? : Option Int) : IProp L.Heap :=
  letI : SepAlg L.Heap := L.sepAlg
  fun h =>
    ∃ b off lo hi,
      tvPtr = .ptr b off lo hi ∧
      0 ≤ off ∧ lo ≤ off.toNat ∧ off.toNat + 16 ≤ hi ∧
      (L.ValidPtr tvPtr ∗
        (L.PointsTo tags b off (.int .i64) (sec?.map (.int .i64)) ∗
         L.PointsTo tags b (off + 8) (.int .i64) (usec?.map (.int .i64)))) h

/-- Internal (0 TCB) summary for `struct timeval *curlx_mstotv(struct timeval *tv, timediff_t ms)`. -/
def mstotvSummary (L : CProgramLogic) (tags : TypeEnv) : FnSummary L.Heap where
  paramTys := [.ptr (.structTy "timeval"), .int .i64]
  retTy := .ptr (.structTy "timeval")
  variadic := false
  pre args h :=
    ∃ tv ms, args = [tv, .int .i64 ms] ∧ inI64 ms ∧
      ((tv = .null ∧ h = L.sepAlg.emp) ∨ timevalStruct L tags tv none none h)
  post args rv h :=
    match args with
    | [tv, .int .i64 ms] =>
      if tv = .null then rv = .null ∧ h = L.sepAlg.emp
      else match mstotvMath ms with
        | none => rv = .null ∧ timevalStruct L tags tv none none h
        | some out => rv = tv ∧ timevalStruct L tags tv (some out.sec) (some out.usec) h
    | _ => False

/-- Internal (0 TCB) summary for `timediff_t curlx_tvtoms(struct timeval *tv)`. -/
def tvtomsSummary (L : CProgramLogic) (tags : TypeEnv) : FnSummary L.Heap where
  paramTys := [.ptr (.structTy "timeval")]
  retTy := .int .i64
  variadic := false
  pre args h :=
    ∃ (tv : AbsVal) (val : Timeval), args = [tv] ∧ tvtomsSafe val ∧
      timevalStruct L tags tv (some val.sec) (some val.usec) h
  post args rv h :=
    match args with
    | [tv] =>
      ∃ val : Timeval,
        rv = .int .i64 (tvtomsMath val) ∧
        timevalStruct L tags tv (some val.sec) (some val.usec) h
    | _ => False

/-! ## Helper: Store Both Fields of `struct timeval` (`tv->tv_sec = s; tv->tv_usec = u;`) -/

private theorem store_timeval_fields (L : CProgramLogic) (prog : Program) (fn : FnDef)
    (hSecFld : fieldLayout? prog.tags "timeval" "tv_sec" = some ⟨"tv_sec", 0, .int .i64, none⟩)
    (hUsecFld : fieldLayout? prog.tags "timeval" "tv_usec" = some ⟨"tv_usec", 8, .int .i64, none⟩)
    (tvPtr : AbsVal) (b : Nat) (off : Int) (lo hi : Nat)
    (hp : tvPtr = .ptr b off lo hi)
    (hoff : 0 ≤ off) (hlo : lo ≤ off.toNat) (hhi : off.toNat + 16 ≤ hi)
    (tSecName tUsecName : String) (eSec eUsec : Expr)
    (secVal usecVal : Int) (hSecB : inI64 secVal) (hUsecB : inI64 usecVal)
    (env : AbsEnv) (hTvEnv : env "tv" = some tvPtr)
    (hNeSec : tSecName ≠ "tv") (hNeUsec : tUsecName ≠ "tv")
    (hEvalSec : PureEval.evalExpr env eSec = some (.int .i64 secVal))
    (hCastSec : castLocal (fnLocalTys fn) tSecName (.int .i64 secVal) = some (.int .i64 secVal))
    (hEvalUsec : PureEval.evalExpr (env.update tSecName (.int .i64 secVal)) eUsec = some (.int .i64 usecVal))
    (hCastUsec : castLocal (fnLocalTys fn) tUsecName (.int .i64 usecVal) = some (.int .i64 usecVal))
    (Q : Assert L.Heap) (R : AbsVal → IProp L.Heap) :
    let sBody : Stmt :=
      .seq
        (.seq (.setLocal tSecName eSec)
              (.store (.fieldAddr (.var "tv" (.ptr (.structTy "timeval"))) "timeval" "tv_sec")
                      (.int .i64) (.var tSecName (.int .i64))))
        (.seq (.setLocal tUsecName eUsec)
              (.store (.fieldAddr (.var "tv" (.ptr (.structTy "timeval"))) "timeval" "tv_usec")
                      (.int .i64) (.var tUsecName (.int .i64))))
    IProp.entails
      (fun h =>
        timevalStruct L prog.tags tvPtr none none h ∧
        ∀ h', timevalStruct L prog.tags tvPtr (some secVal) (some usecVal) h' →
          Q ((env.update tSecName (.int .i64 secVal)).update tUsecName (.int .i64 usecVal)) h')
      (L.wp prog fn sBody Q R env) := by
  letI : SepAlg L.Heap := L.sepAlg
  dsimp only
  intro h ⟨hTv, hQ⟩
  rcases hTv with ⟨b', off', lo', hi', hp', _, _, _, hSep⟩
  rw [hp] at hp'; cases hp'
  -- Step 1: `tSecName = eSec; tv->tv_sec = tSecName;`
  apply L.wp_seq prog fn
  apply L.wp_seq prog fn
  apply L.wp_setLocal prog fn tSecName eSec (.int .i64 secVal) (.int .i64 secVal) _ R env hEvalSec hCastSec
  let env1 := env.update tSecName (.int .i64 secVal)
  have hTv1 : env1 "tv" = some (.ptr b off lo hi) := by
    simp [env1, AbsEnv.update, beq_false_of_ne hNeSec.symm, hTvEnv, hp]
  have hSec1 : env1 tSecName = some (.int .i64 secVal) := by simp [env1, AbsEnv.update]
  -- Rearrange `ValidPtr ∗ (PointsTo sec ∗ PointsTo usec)` into `PointsTo sec ∗ (ValidPtr ∗ PointsTo usec)`
  have hArr1 : (L.PointsTo prog.tags b (off + (0 : Nat)) (.int .i64) none ∗
      (L.ValidPtr (.ptr b off lo hi) ∗ L.PointsTo prog.tags b (off + 8) (.int .i64) none)) h := by
    have h0 : (off + (0 : Nat) : Int) = off := by omega
    rw [h0]
    have hA := IProp.sep_assoc_r (L.ValidPtr (.ptr b off lo hi))
      (L.PointsTo prog.tags b off (.int .i64) none) (L.PointsTo prog.tags b (off + 8) (.int .i64) none) _ (by simpa [hp] using hSep)
    have hB := IProp.sep_mono
      (IProp.sep_comm (L.ValidPtr (.ptr b off lo hi)) (L.PointsTo prog.tags b off (.int .i64) none))
      (IProp.entails_refl _) _ hA
    exact IProp.sep_assoc_l (L.PointsTo prog.tags b off (.int .i64) none)
      (L.ValidPtr (.ptr b off lo hi)) (L.PointsTo prog.tags b (off + 8) (.int .i64) none) _ hB
  apply L.wp_store_field prog fn (.var "tv" (.ptr (.structTy "timeval"))) "timeval" "tv_sec"
    (.int .i64) (.var tSecName (.int .i64)) b off lo hi ⟨"tv_sec", 0, .int .i64, none⟩
    none (.int .i64 secVal) (.int .i64 secVal) _ R env1
    (by simp [PureEval.evalExpr, hTv1])
    (by simp [PureEval.evalExpr, hSec1])
    (evalCast_i64_of_bounds (k := .i64) hSecB.1 hSecB.2)
    (fun _ h => by cases h) rfl hSecFld rfl rfl hoff (by omega) (by simp [sizeofTy, IntKind.bytes, IntKind.bits]; omega)
    (Nat.le_refl _)
  refine IProp.sep_mono (IProp.entails_refl _) ?_ h hArr1
  intro hk1 hk1H
  refine ⟨IProp.sep_mono (IProp.entails_refl _) (fun _ _ => trivial) hk1 hk1H, ?_⟩
  intro hp1 hc1 hSecNew
  have h0eq : (off + (0 : Nat) : Int) = off := by omega
  rw [h0eq] at hSecNew
  -- Step 2: `tUsecName = eUsec; tv->tv_usec = tUsecName;`
  apply L.wp_seq prog fn
  apply L.wp_setLocal prog fn tUsecName eUsec (.int .i64 usecVal) (.int .i64 usecVal) _ R env1 hEvalUsec hCastUsec
  let env2 := env1.update tUsecName (.int .i64 usecVal)
  have hTv2 : env2 "tv" = some (.ptr b off lo hi) := by
    simp [env2, AbsEnv.update, beq_false_of_ne hNeUsec.symm, hTv1]
  have hUsec2 : env2 tUsecName = some (.int .i64 usecVal) := by simp [env2, AbsEnv.update]
  -- Rearrange `(ValidPtr ∗ PointsTo usec) ∗ PointsTo sec(some)` into `PointsTo usec ∗ (ValidPtr ∗ PointsTo sec(some))`
  have hArr2 : (L.PointsTo prog.tags b (off + (8 : Nat)) (.int .i64) none ∗
      (L.ValidPtr (.ptr b off lo hi) ∗ L.PointsTo prog.tags b off (.int .i64) (some (.int .i64 secVal))))
      (L.sepAlg.op hk1 hp1) := by
    have h12 : ((L.ValidPtr (.ptr b off lo hi) ∗ L.PointsTo prog.tags b (off + 8) (.int .i64) none) ∗
        L.PointsTo prog.tags b off (.int .i64) (some (.int .i64 secVal))) (L.sepAlg.op hk1 hp1) :=
      ⟨hk1, hp1, hc1, rfl, hk1H, hSecNew⟩
    have hA := IProp.sep_mono
      (IProp.sep_comm (L.ValidPtr (.ptr b off lo hi)) (L.PointsTo prog.tags b (off + 8) (.int .i64) none))
      (IProp.entails_refl _) _ h12
    exact IProp.sep_assoc_l (L.PointsTo prog.tags b (off + 8) (.int .i64) none)
      (L.ValidPtr (.ptr b off lo hi)) (L.PointsTo prog.tags b off (.int .i64) (some (.int .i64 secVal))) _ hA
  apply L.wp_store_field prog fn (.var "tv" (.ptr (.structTy "timeval"))) "timeval" "tv_usec"
    (.int .i64) (.var tUsecName (.int .i64)) b off lo hi ⟨"tv_usec", 8, .int .i64, none⟩
    none (.int .i64 usecVal) (.int .i64 usecVal) Q R env2
    (by simp [PureEval.evalExpr, hTv2])
    (by simp [PureEval.evalExpr, hUsec2])
    (evalCast_i64_of_bounds (k := .i64) hUsecB.1 hUsecB.2)
    (fun _ h => by cases h) rfl hUsecFld rfl rfl hoff (by omega) (by simp [sizeofTy, IntKind.bytes, IntKind.bits]; omega)
    (Nat.le_refl _)
  refine IProp.sep_mono (IProp.entails_refl _) ?_ _ hArr2
  intro hk2 hk2H
  refine ⟨IProp.sep_mono (IProp.entails_refl _) (fun _ _ => trivial) hk2 hk2H, ?_⟩
  intro hp2 hc2 hUsecNew
  apply hQ (L.sepAlg.op hk2 hp2)
  refine ⟨b, off, lo, hi, hp, hoff, hlo, hhi, ?_⟩
  have h12 : ((L.ValidPtr tvPtr ∗ L.PointsTo prog.tags b off (.int .i64) (some (.int .i64 secVal))) ∗
      L.PointsTo prog.tags b (off + 8) (.int .i64) (some (.int .i64 usecVal))) (L.sepAlg.op hk2 hp2) :=
    ⟨hk2, hp2, hc2, rfl, by simpa [hp] using hk2H, hUsecNew⟩
  exact IProp.sep_assoc_l (L.ValidPtr tvPtr)
    (L.PointsTo prog.tags b off (.int .i64) (some (.int .i64 secVal)))
    (L.PointsTo prog.tags b (off + 8) (.int .i64) (some (.int .i64 usecVal))) _ h12

/-! ## Part 1: Verification of `curlx_mstotv` -/

/-- Full opaque-barrier verification of real upstream `lib/curlx/timediff.c:curlx_mstotv`. -/
theorem curlx_mstotv_valid (L : CProgramLogic) (prog : Program)
    (hFind : prog.findFn? (Curl.Code.CurlxTimediff.tu.fns[0]!).sym = some (Curl.Code.CurlxTimediff.tu.fns[0]!))
    (hSecFld : fieldLayout? prog.tags "timeval" "tv_sec" = some ⟨"tv_sec", 0, .int .i64, none⟩)
    (hUsecFld : fieldLayout? prog.tags "timeval" "tv_usec" = some ⟨"tv_usec", 8, .int .i64, none⟩) :
    L.FnValid prog (Curl.Code.CurlxTimediff.tu.fns[0]!).sym (mstotvSummary L prog.tags) := by
  let fn := Curl.Code.CurlxTimediff.tu.fns[0]!
  apply L.fnValid_of_wp prog fn (mstotvSummary L prog.tags) hFind rfl rfl rfl rfl
  intro args _ _
  dsimp only
  intro h hpre
  rcases hpre with ⟨tv, ms, rfl, hmsB, htvPre⟩
  let initEnv : AbsEnv := fun name => ((fn.params.map (·.1)).zip [tv, .int .i64 ms]).lookup name
  have hTvEnv : initEnv "tv" = some tv := rfl
  have hMsEnv : initEnv "ms" = some (.int .i64 ms) := rfl
  let R : AbsVal → IProp L.Heap := (mstotvSummary L prog.tags).post [tv, .int .i64 ms]
  -- 1. `if (!tv) return NULL;`
  apply L.wp_seq prog fn
  rcases htvPre with ⟨rfl, rfl⟩ | hTvOwn
  · -- Case `tv = NULL`: `!tv` is `1` (truthy) -> `return NULL;`
    apply L.wp_if prog fn _ _ .skip (.int .i32 1) true _ R initEnv
    · simp [PureEval.evalExpr, hTvEnv, PureEval.isTruthy]
    · rfl
    simp only [↓reduceIte]
    apply L.wp_return_expr prog fn (.nullPtr (.structTy "timeval")) .null .null
    · rfl
    · rfl
    · simp [R, mstotvSummary]
  · -- Case `tv = .ptr b off lo hi`: `!tv` is `0` (falsy) -> continue
    rcases hTvOwn with ⟨b, off, lo, hi, hp, hoff, hlo, hhi, hSep⟩
    have hTvOwn' : timevalStruct L prog.tags tv none none h := ⟨b, off, lo, hi, hp, hoff, hlo, hhi, hSep⟩
    have hNotNull : tv ≠ .null := by rw [hp]; intro h; cases h
    apply L.wp_if prog fn _ _ .skip (.int .i32 0) false _ R initEnv
    · simp [PureEval.evalExpr, hTvEnv, hp, PureEval.isTruthy]
    · rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply L.wp_skip prog fn
    -- 2. `if (ms < 0) return NULL;`
    apply L.wp_seq prog fn
    apply L.wp_if prog fn _ _ .skip (.int .i32 (if ms < 0 then 1 else 0)) (decide (ms < 0)) _ R initEnv
    · simp [PureEval.evalExpr, hMsEnv,
        ofIntExact_i32_of_bounds (v := 0) (by omega) (by omega),
        evalCast_i64_of_bounds (k := .i32) (v := 0) (by omega) (by omega),
        evalIntBin_i64_lt (b := 0) hmsB.1 hmsB.2 (by omega) (by omega)]
    · by_cases hlt : ms < 0 <;> simp [hlt, PureEval.isTruthy]
    · by_cases hlt : ms < 0
      · simp only [hlt, decide_true, ↓reduceIte]
        apply L.wp_return_expr prog fn (.nullPtr (.structTy "timeval")) .null .null
        · rfl
        · rfl
        · simp [R, mstotvSummary, hNotNull, mstotvMath, hlt, hTvOwn']
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        apply L.wp_skip prog fn
        -- 3. `if (ms > 0) { scope ... } else { scope ... }; return tv;`
        apply L.wp_seq prog fn
        have hmsNonneg : 0 ≤ ms := by omega
        obtain ⟨out, hMath, _, _, _, _, hOutSecB, hOutUsecB, _⟩ := mstotvMath_bounds hmsNonneg hmsB.2
        apply L.wp_if prog fn _ _ _ (.int .i32 (if ms > 0 then 1 else 0)) (decide (ms > 0)) _ R initEnv
        · simp [PureEval.evalExpr, hMsEnv,
            ofIntExact_i32_of_bounds (v := 0) (by omega) (by omega),
            evalCast_i64_of_bounds (k := .i32) (v := 0) (by omega) (by omega),
            evalIntBin_i64_gt (b := 0) hmsB.1 hmsB.2 (by omega) (by omega)]
        · by_cases hgt : ms > 0 <;> simp [hgt, PureEval.isTruthy]
        · by_cases hgt : ms > 0
          · -- Branch `ms > 0`: `scope [tv_sec, tv_usec, __t0, __t1]`
            simp only [hgt, decide_true, ↓reduceIte]
            apply L.wp_scope prog fn _ _ _ R initEnv rfl
            let envS1 : AbsEnv := fun x =>
              if (["tv_sec", "tv_usec", "__t0", "__t1"] : List String).contains x
              then none else initEnv x
            have hMsS1 : envS1 "ms" = some (.int .i64 ms) := rfl
            have hTvS1 : envS1 "tv" = some tv := rfl
            have hMathPos : out = ⟨Int.tdiv ms 1000, Int.tmod ms 1000 * 1000⟩ := by
              unfold mstotvMath at hMath
              simp [hlt, hgt] at hMath
              exact hMath.symm
            have hSecEq : out.sec = Int.tdiv ms 1000 := by rw [hMathPos]
            have hUsecEq : out.usec = Int.tmod ms 1000 * 1000 := by rw [hMathPos]
            have hModB : inI64 (Int.tmod ms 1000) := by
              have hm : Int.tmod ms 1000 = ms % 1000 := Int.tmod_eq_emod_of_nonneg hmsNonneg
              rw [hm]; exact ⟨by unfold i64Min; omega, by unfold i64Max; omega⟩
            -- `tv_sec = ms / 1000;`
            apply L.wp_seq prog _
            apply L.wp_setLocal prog _ "tv_sec" _ (.int .i64 out.sec) (.int .i64 out.sec) _ R envS1
            · simp [PureEval.evalExpr, hMsS1, hSecEq,
                ofIntExact_i32_of_bounds (v := 1000) (by omega) (by omega),
                evalCast_i64_of_bounds (k := .i32) (v := 1000) (by omega) (by omega),
                evalIntBin_i64_div hmsB.1 hmsB.2 (b := 1000) (by omega) (by omega) (by omega)
                  (hSecEq ▸ hOutSecB.1) (hSecEq ▸ hOutSecB.2)]
            · exact evalCast_i64_of_bounds (k := .i64) hOutSecB.1 hOutSecB.2
            let env1 := envS1.update "tv_sec" (.int .i64 out.sec)
            -- `tv_usec = (ms % 1000) * 1000;`
            apply L.wp_seq prog _
            apply L.wp_setLocal prog _ "tv_usec" _ (.int .i64 out.usec) (.int .i64 out.usec) _ R env1
            · simp [PureEval.evalExpr, env1, AbsEnv.update, hMsS1, hUsecEq,
                ofIntExact_i32_of_bounds (v := 1000) (by omega) (by omega),
                evalCast_i64_of_bounds (k := .i32) (v := 1000) (by omega) (by omega),
                evalIntBin_i64_mod hmsB.1 hmsB.2 (b := 1000) (by omega) (by omega) (by omega)
                  (hSecEq ▸ hOutSecB.1) (hSecEq ▸ hOutSecB.2) hModB.1 hModB.2,
                evalIntBin_i64_mul hModB.1 hModB.2 (b := 1000) (by omega) (by omega)
                  (hUsecEq ▸ hOutUsecB.1) (hUsecEq ▸ hOutUsecB.2)]
            · exact evalCast_i64_of_bounds (k := .i64) hOutUsecB.1 hOutUsecB.2
            let env2 := env1.update "tv_usec" (.int .i64 out.usec)
            -- `__t0 = tv_sec; tv->tv_sec = __t0; __t1 = tv_usec; tv->tv_usec = __t1;`
            refine store_timeval_fields L prog _ hSecFld hUsecFld tv b off lo hi hp hoff hlo hhi
              "__t0" "__t1" (.var "tv_sec" (.int .i64)) (.var "tv_usec" (.int .i64))
              out.sec out.usec hOutSecB hOutUsecB env2 (by simp [env2, env1, AbsEnv.update, hTvS1])
              (by decide) (by decide)
              (by simp [PureEval.evalExpr, env2, env1, AbsEnv.update]) ?_
              (by simp [PureEval.evalExpr, env2, AbsEnv.update]) ?_
              _ R h ⟨hTvOwn', fun h' hTvOut => ?_⟩
            · exact evalCast_i64_of_bounds (k := .i64) hOutSecB.1 hOutSecB.2
            · exact evalCast_i64_of_bounds (k := .i64) hOutUsecB.1 hOutUsecB.2
            · -- `return tv;`
              apply L.wp_return_expr prog fn (.var "tv" (.ptr (.structTy "timeval"))) tv tv _ R _
              · simp [PureEval.evalExpr, env2, env1, AbsEnv.update, hTvS1]
              · rw [hp]; rfl
              · simp [R, mstotvSummary, hNotNull, hMath, hTvOut]
          · -- Branch `ms = 0`: `scope [__t2, __t3]`
            simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
            apply L.wp_scope prog fn _ _ _ R initEnv rfl
            let envS2 : AbsEnv := fun x =>
              if (["__t2", "__t3"] : List String).contains x
              then none else initEnv x
            have hTvS2 : envS2 "tv" = some tv := rfl
            have hMathZero : out = ⟨0, 0⟩ := by
              unfold mstotvMath at hMath
              simp [hlt, hgt] at hMath
              exact hMath.symm
            have hSec0 : out.sec = 0 := by rw [hMathZero]
            have hUsec0 : out.usec = 0 := by rw [hMathZero]
            have h0Ev : ∀ e : AbsEnv, PureEval.evalExpr e (.cast (.int .i64) (.intLit .i32 0)) = some (.int .i64 0) := by
              intro e
              simp [PureEval.evalExpr, ofIntExact_i32_of_bounds (v := 0) (by omega) (by omega),
                evalCast_i64_of_bounds (k := .i32) (v := 0) (by omega) (by omega)]
            refine store_timeval_fields L prog _ hSecFld hUsecFld tv b off lo hi hp hoff hlo hhi
              "__t2" "__t3"
              (.cast (.int .i64) (.intLit .i32 0)) (.cast (.int .i64) (.intLit .i32 0))
              out.sec out.usec hOutSecB hOutUsecB envS2 hTvS2
              (by decide) (by decide)
              (by rw [hSec0]; exact h0Ev envS2) ?_
              (by rw [hUsec0]; exact h0Ev _) ?_
              _ R h ⟨hTvOwn', fun h' hTvOut => ?_⟩
            · exact evalCast_i64_of_bounds (k := .i64) hOutSecB.1 hOutSecB.2
            · exact evalCast_i64_of_bounds (k := .i64) hOutUsecB.1 hOutUsecB.2
            · -- `return tv;`
              apply L.wp_return_expr prog fn (.var "tv" (.ptr (.structTy "timeval"))) tv tv _ R _
              · simp [PureEval.evalExpr, AbsEnv.update, hTvS2]
              · rw [hp]; rfl
              · simp [R, mstotvSummary, hNotNull, hMath, hTvOut]

/-! ## Part 2: Verification of `curlx_tvtoms` -/

/-- Full opaque-barrier verification of real upstream `lib/curlx/timediff.c:curlx_tvtoms`. -/
theorem curlx_tvtoms_valid (L : CProgramLogic) (prog : Program)
    (hFind : prog.findFn? (Curl.Code.CurlxTimediff.tu.fns[1]!).sym = some (Curl.Code.CurlxTimediff.tu.fns[1]!))
    (hSecFld : fieldLayout? prog.tags "timeval" "tv_sec" = some ⟨"tv_sec", 0, .int .i64, none⟩)
    (hUsecFld : fieldLayout? prog.tags "timeval" "tv_usec" = some ⟨"tv_usec", 8, .int .i64, none⟩) :
    L.FnValid prog (Curl.Code.CurlxTimediff.tu.fns[1]!).sym (tvtomsSummary L prog.tags) := by
  letI : SepAlg L.Heap := L.sepAlg
  let fn := Curl.Code.CurlxTimediff.tu.fns[1]!
  apply L.fnValid_of_wp prog fn (tvtomsSummary L prog.tags) hFind rfl rfl rfl rfl
  intro args _ _
  dsimp only
  intro h hpre
  rcases hpre with ⟨tv, val, rfl, hSafe, hTvOwn⟩
  rcases hSafe with ⟨hSecB, hUsecB, hMulB, hDivB, hSumB⟩
  rcases hTvOwn with ⟨b, off, lo, hi, hp, hoff, hlo, hhi, hSep⟩
  have hTvOwn' : timevalStruct L prog.tags tv (some val.sec) (some val.usec) h :=
    ⟨b, off, lo, hi, hp, hoff, hlo, hhi, hSep⟩
  let initEnv : AbsEnv := fun name => ((fn.params.map (·.1)).zip [tv]).lookup name
  have hTvEnv : initEnv "tv" = some tv := rfl
  let R : AbsVal → IProp L.Heap := (tvtomsSummary L prog.tags).post [tv]
  -- 1. `__t0 = tv->tv_sec;`
  apply L.wp_seq prog fn
  apply L.wp_load_field prog fn "__t0" (.var "tv" (.ptr (.structTy "timeval"))) "timeval" "tv_sec"
    (.int .i64) b off lo hi ⟨"tv_sec", 0, .int .i64, none⟩ (.int .i64 val.sec) (.int .i64 val.sec) _ R initEnv
    (by simp [PureEval.evalExpr, hTvEnv, hp]) hSecFld rfl hoff (by omega)
    (by simp [sizeofTy, IntKind.bytes, IntKind.bits]; omega) (Nat.le_refl _)
    (evalCast_i64_of_bounds (k := .i64) hSecB.1 hSecB.2)
  refine ⟨?_, ?_⟩
  · have h0 : (off + (0 : Nat) : Int) = off := by omega
    rw [h0]
    exact IProp.sep_mono (IProp.entails_refl _)
      (IProp.sep_mono (IProp.entails_refl _) (fun _ _ => trivial)) h (by simpa [hp] using hSep)
  let env1 := initEnv.update "__t0" (.int .i64 val.sec)
  -- 2. `__t1 = tv->tv_usec;`
  apply L.wp_seq prog fn
  apply L.wp_load_field prog fn "__t1" (.var "tv" (.ptr (.structTy "timeval"))) "timeval" "tv_usec"
    (.int .i64) b off lo hi ⟨"tv_usec", 8, .int .i64, none⟩ (.int .i64 val.usec) (.int .i64 val.usec) _ R env1
    (by simp [PureEval.evalExpr, env1, AbsEnv.update, hTvEnv, hp]) hUsecFld rfl hoff (by omega)
    (by simp [sizeofTy, IntKind.bytes, IntKind.bits]; omega) (Nat.le_refl _)
    (evalCast_i64_of_bounds (k := .i64) hUsecB.1 hUsecB.2)
  refine ⟨?_, ?_⟩
  · have hComm := IProp.sep_mono (IProp.entails_refl (L.ValidPtr (.ptr b off lo hi)))
      (IProp.sep_comm (L.PointsTo prog.tags b off (.int .i64) (some (.int .i64 val.sec)))
        (L.PointsTo prog.tags b (off + 8) (.int .i64) (some (.int .i64 val.usec)))) h (by simpa [hp] using hSep)
    exact IProp.sep_mono (IProp.entails_refl _)
      (IProp.sep_mono (IProp.entails_refl _) (fun _ _ => trivial)) h hComm
  let env2 := env1.update "__t1" (.int .i64 val.usec)
  -- 3. `return (__t0 * 1000) + (__t1 / 1000);`
  apply L.wp_return_expr prog fn _ (.int .i64 (tvtomsMath val)) (.int .i64 (tvtomsMath val)) _ R env2
  · simp [PureEval.evalExpr, env2, env1, AbsEnv.update, tvtomsMath,
      ofIntExact_i32_of_bounds (v := 1000) (by omega) (by omega),
      evalCast_i64_of_bounds (k := .i32) (v := 1000) (by omega) (by omega),
      evalIntBin_i64_mul hSecB.1 hSecB.2 (b := 1000) (by omega) (by omega) hMulB.1 hMulB.2,
      evalIntBin_i64_div hUsecB.1 hUsecB.2 (b := 1000) (by omega) (by omega) (by omega) hDivB.1 hDivB.2,
      evalIntBin_i64_add hMulB.1 hMulB.2 hDivB.1 hDivB.2 hSumB.1 hSumB.2]
  · exact evalCast_i64_of_bounds (k := .i64) hSumB.1 hSumB.2
  · exact ⟨val, rfl, hTvOwn'⟩

end Curl.Proof.CurlxTimediff
