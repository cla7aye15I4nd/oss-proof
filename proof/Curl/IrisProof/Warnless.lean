import Logic.Auto
import Curl.Code.All.Lib__curlx__warnless

/-!
# `curl/lib/curlx/warnless.c` on the Iris-based logic (`Curl.IrisProof.Warnless`)

Verifies all 18 integer conversion and clamping functions of
`Curl.Code.All.Lib__curlx__warnless.tu` unconditionally over all representable C inputs:
* `curlx_ultouc`, `curlx_uztosi`, `curlx_uztoul`, `curlx_uztoui`, `curlx_sltosi`, `curlx_sltoui`,
  `curlx_sltous`, `curlx_uztosz`, `curlx_sotouz`, `curlx_sztosi`, `curlx_uitous`, `curlx_sitouz`,
  `curlx_uitouz`, `curlx_sotouz_range`, `curlx_sztouz`, `curlx_sotouz_fits`, `curlx_sltouz`,
  `curlx_uztoso`.
-/

namespace Curl.IrisProof.Warnless

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal)
open Curl.Code.All.Lib__curlx__warnless

local stepindex Nat

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]

local bi (IProp GF)

/-- Specification of a total single-integer conversion `f(n : kIn) → kOut` returning `g n`. -/
def int1Spec (kIn kOut : IntKind) (g : Int → Int) : FnSpec GF where
  pre args := iprop(∃ n : Int, ⌜args = [.int kIn n] ∧ kIn.minVal ≤ n ∧ n ≤ kIn.maxVal⌝)
  post args rv := match args with
    | [.int _ n] => iprop(⌜rv = .int kOut (g n)⌝)
    | _ => iprop(False)

/-- Specification of `size_t curlx_sotouz_range(curl_off_t sonum, size_t uzmin, size_t uzmax)`. -/
def sotouzRangeSpec : FnSpec GF where
  pre args := iprop(∃ (sonum uzmin uzmax : Int),
    ⌜args = [.int .i64 sonum, .int .u64 uzmin, .int .u64 uzmax] ∧
      -9223372036854775808 ≤ sonum ∧ sonum ≤ 9223372036854775807 ∧
      0 ≤ uzmin ∧ uzmin < 2 ^ 64 ∧ 0 ≤ uzmax ∧ uzmax < 2 ^ 64⌝)
  post args rv := match args with
    | [.int .i64 sonum, .int .u64 uzmin, .int .u64 uzmax] =>
      iprop(⌜rv = .int .u64 (if sonum < 0 then uzmin else min (max sonum uzmin) uzmax)⌝)
    | _ => iprop(False)

/-- Specification of `bool curlx_{sz,so,sl}touz(i64 n, size_t *puznum)`. -/
def fitsU64Spec (tags : TypeEnv) : FnSpec GF where
  pre args := iprop(∃ (n : Int) (b : Nat) (off : Int) (lo hi : Nat) (old? : Option AbsVal),
    ⌜args = [.int .i64 n, .ptr b off lo hi] ∧
      -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 ∧
      0 ≤ off ∧ lo ≤ off.toNat ∧ off.toNat + 8 ≤ hi⌝ ∗
    lift (c99LivePtr (.ptr b off lo hi)) ∗
    lift (c99PointsTo tags b off (.int .u64) old?))
  post args rv := match args with
    | [.int .i64 n, .ptr b off lo hi] =>
      iprop(⌜rv = .bool (decide (0 ≤ n))⌝ ∗
        lift (c99LivePtr (.ptr b off lo hi)) ∗
        lift (c99PointsTo tags b off (.int .u64) (some (.int .u64 (if n < 0 then 0 else n)))))
    | _ => iprop(False)

local macro "wp_int1" : tactic => `(tactic| (
  wp_start
  iintro ⟨%n, %hp⟩
  obtain ⟨hargsEq, hlo, hhi⟩ := hp
  subst hargsEq
  simp only [Core.IntKind.minVal, Core.IntKind.maxVal, Core.IntKind.signed, Core.IntKind.bits,
    Bool.false_eq_true, ↓reduceIte] at hlo hhi
  wp_run; wp_post))

/-- `lib/curlx/warnless.c:curlx_ultouc`. -/
theorem curlx_ultouc_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! (int1Spec .u64 .u8 (· % 256)) := by
  wp_int1

/-- `lib/curlx/warnless.c:curlx_uztosi`. -/
theorem curlx_uztosi_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[1]! (int1Spec .u64 .i32 (· % 2147483648)) := by
  wp_int1

/-- `lib/curlx/warnless.c:curlx_uztoul`. -/
theorem curlx_uztoul_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[2]! (int1Spec .u64 .u64 id) := by
  wp_int1

/-- `lib/curlx/warnless.c:curlx_uztoui`. -/
theorem curlx_uztoui_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[3]! (int1Spec .u64 .u32 (· % 4294967296)) := by
  wp_int1

/-- `lib/curlx/warnless.c:curlx_sltosi`. -/
theorem curlx_sltosi_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[4]! (int1Spec .i64 .i32 (· % 2147483648)) := by
  wp_int1

/-- `lib/curlx/warnless.c:curlx_sltoui`. -/
theorem curlx_sltoui_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[5]! (int1Spec .i64 .u32 (· % 4294967296)) := by
  wp_int1

/-- `lib/curlx/warnless.c:curlx_sltous`. -/
theorem curlx_sltous_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[6]! (int1Spec .i64 .u16 (· % 65536)) := by
  wp_int1

/-- `lib/curlx/warnless.c:curlx_uztosz`. -/
theorem curlx_uztosz_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[7]! (int1Spec .u64 .i64 (· % 9223372036854775808)) := by
  wp_int1

/-- `lib/curlx/warnless.c:curlx_sotouz`. -/
theorem curlx_sotouz_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[8]!
        (int1Spec .i64 .u64 (Logic.Interface.PureEval.normInt .u64)) := by
  wp_int1

/-- `lib/curlx/warnless.c:curlx_sztosi`. -/
theorem curlx_sztosi_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[9]! (int1Spec .i64 .i32 (· % 2147483648)) := by
  wp_int1

/-- `lib/curlx/warnless.c:curlx_uitous`. -/
theorem curlx_uitous_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[10]! (int1Spec .u32 .u16 (· % 65536)) := by
  wp_int1

/-- `lib/curlx/warnless.c:curlx_sitouz`. -/
theorem curlx_sitouz_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[11]!
        (int1Spec .i32 .u64 (Logic.Interface.PureEval.normInt .u64)) := by
  wp_int1

/-- `lib/curlx/warnless.c:curlx_uitouz`. -/
theorem curlx_uitouz_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[12]! (int1Spec .u32 .u64 id) := by
  wp_int1

/-- `lib/curlx/warnless.c:curlx_sotouz_range`. -/
theorem curlx_sotouz_range_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[13]! sotouzRangeSpec := by
  wp_start
  iintro ⟨%sonum, %uzmin, %uzmax, %hp⟩
  obtain ⟨rfl, hlo, hhi, hmin0, hmin64, hmax0, hmax64⟩ := hp
  wp_run <;> (ipureintro; congr 1; omega)

local macro "wp_fits_u64" : tactic => `(tactic| (
  wp_start
  iintro ⟨%n, %b, %off, %lo, %hi, %old?, %hp, Hlive, Hp⟩
  obtain ⟨hargsEq, hlo, hhi, hoff, hblo, hbhi⟩ := hp
  subst hargsEq
  wp_run
  · isplitr; · (ipureintro; congr 1; simp; omega)
    isplitl [Hlive]; · iexact Hlive
    rw [show (if n < 0 then (0 : Int) else n) = 0 by simp; omega]; iexact Hp
  · isplitr; · (ipureintro; congr 1; simp; omega)
    isplitl [Hlive]; · iexact Hlive
    rw [show (if n < 0 then (0 : Int) else n) = n by simp; omega]; iexact Hp))

/-- `lib/curlx/warnless.c:curlx_sztouz`. -/
theorem curlx_sztouz_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[14]! (fitsU64Spec prog.tags) := by
  wp_fits_u64

/-- `lib/curlx/warnless.c:curlx_sotouz_fits`. -/
theorem curlx_sotouz_fits_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[15]! (fitsU64Spec prog.tags) := by
  wp_fits_u64

/-- `lib/curlx/warnless.c:curlx_sltouz`. -/
theorem curlx_sltouz_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[16]! (fitsU64Spec prog.tags) := by
  wp_fits_u64

/-- `lib/curlx/warnless.c:curlx_uztoso`. -/
theorem curlx_uztoso_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[17]!
        (int1Spec .u64 .i64 (fun n => if n > 9223372036854775807 then 9223372036854775807 else n)) := by
  wp_start
  iintro ⟨%n, %hp⟩
  obtain ⟨rfl, hlo, hhi⟩ := hp
  simp only [Core.IntKind.minVal, Core.IntKind.maxVal, Core.IntKind.signed, Core.IntKind.bits,
    Bool.false_eq_true, ↓reduceIte] at hlo hhi
  wp_run <;> (ipureintro; congr 1; omega)

end

end Curl.IrisProof.Warnless
