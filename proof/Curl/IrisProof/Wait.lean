import Logic.Auto
import Curl.Code.All.Lib__curlx__wait
import Curl.IrisProof.Timediff

/-!
# `curl/lib/curlx/wait.c` on the Iris-based logic (`Curl.IrisProof.Wait`)

Verifies `curlx_wait_ms` (`Curl.Code.All.Lib__curlx__wait.tu.fns[0]!`) on the Iris-based logic,
exercising address-taken stack-allocated `struct timeval`, direct call to `curlx_mstotv`,
`select(0, NULL, NULL, NULL, &pending_tv)` via `SelectSleepValid`, and `SOCKERRNO` / `errno`.
-/

namespace Curl.IrisProof.Wait
open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal)
open Curl.Code.All.Lib__curlx__wait Curl.IrisProof.Timediff Curl.Math
local stepindex Nat
noncomputable section
variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]
local bi (IProp GF)

def timevalLayout : RecordLayout :=
  { tag := "timeval", isUnion := false, size := 16, align := 8
    fields := [{ name := "tv_sec", offset := 0, ty := .int .i64 }, { name := "tv_usec", offset := 8, ty := .int .i64 }] }

/-- `curlx_wait_ms(ms)`: returns `0` (success / `EINTR` / `ms == 0`) or `-1` (invalid / error),
updating `errno` when `ms < 0` or `select` fails. -/
def waitMsSpec (tags : TypeEnv) : FnSpec GF where
  pre args := iprop(∃ ms : Int, ⌜args = [.int .i64 ms] ∧ i64Min ≤ ms ∧ ms ≤ i64Max⌝ ∗
    stackFuel 1 ∗ errnoAny tags)
  post _ rv := iprop(∃ r : Int, ⌜rv = .int .i32 r ∧ (r = 0 ∨ r = -1)⌝ ∗
    stackFuel 1 ∗ errnoAny tags)

/-- `lib/curlx/wait.c:curlx_wait_ms`. -/
theorem curlx_wait_ms_holds (prog : Program) (ext : ExtFn)
    (hTag : lookupRecord? prog.tags "timeval" = some timevalLayout)
    (hMstotv : prog.findFn? ⟨none, "curlx_mstotv"⟩ = some Curl.Code.All.Lib__curlx__timediff.tu.fns[0]!)
    (hExtErrno : prog.findFn? ⟨none, "__errno_location"⟩ = none)
    (hExtSelect : prog.findFn? ⟨none, "select"⟩ = none)
    (hErrno : ErrnoLocValid ext) (hSelect : SelectSleepValid ext prog.tags) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! (waitMsSpec prog.tags) := by
  have hSzTv : sizeofTy prog.tags (.structTy "timeval") = 16 := by simp [sizeofTy, hTag, timevalLayout]
  have hAlTv : alignofTy prog.tags (.structTy "timeval") = 8 := by simp [alignofTy, hTag, timevalLayout]
  have hFlSec : FieldOk prog.tags 0 0 16 "timeval" "tv_sec" (.int .i64) { name := "tv_sec", offset := 0, ty := .int .i64 } :=
    ⟨by simp [fieldLayout?, hTag, timevalLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy, IntKind.bytes, IntKind.bits]⟩
  have hFlUsec : FieldOk prog.tags 0 0 16 "timeval" "tv_usec" (.int .i64) { name := "tv_usec", offset := 8, ty := .int .i64 } :=
    ⟨by simp [fieldLayout?, hTag, timevalLayout], rfl, rfl, by omega, by omega, by simp [sizeofTy, IntKind.bytes, IntKind.bits]⟩
  have hMstotvH := curlx_mstotv_holds (GF := GF) prog ext
  wp_start; iintro ⟨%ms, %hp, Hfuel, Herr⟩; obtain ⟨rfl, hmsLo, hmsHi⟩ := hp
  dsimp only [i64Min, i64Max] at hmsLo hmsHi; wp_straight
  by_cases h0 : ms = 0
  · subst h0; wp_run; iexists 0; isplitr; (ipureintro; exact ⟨rfl, .inl rfl⟩); iframe
  · wp_straight; by_cases hneg : ms < 0
    · wp_straight; wp_errno_location hErrno; unfold errnoAny errnoPt; icases Herr with ⟨%oldErr, Herr⟩
      wp_run; iexists (-1); isplitr; (ipureintro; exact ⟨rfl, .inr rfl⟩); iframe
    · have hpos : 0 < ms := by omega
      obtain ⟨out, hmath, _⟩ := mstotvMath_bounds (by omega) hmsHi; wp_straight
      rename_i blks K hlen
      cases blks with | nil => simp at hlen | cons b rest => cases rest with | cons _ _ => simp at hlen | nil =>
      simp only [stackLocalsHeap_cons_true, stackLocalsHeap_nil, updateAddrs_cons_true,
        updateAddrs_nil, hSzTv, hAlTv, show max 1 16 = 16 by decide, show max 1 8 = 8 by decide] at *
      icases lift_stackLocal_single $$ Hstk with ⟨Hown, Hal, Hbs⟩
      icases struct2_of_alloc hFlSec hFlUsec (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
        (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
        (by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
        (by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
        (by simp [alignofTy, CTy.unqual, IntKind.bytes, IntKind.bits]) $$ [$Hown $Hal $Hbs] with ⟨Hown, Hsz, Hsec, Husec⟩
      wp_call (Curl.Code.All.Lib__curlx__timediff.tu.fns[0]!) hMstotvH
      isplitl [Hsz Hsec Husec]
      · iexists (.ptr b 0 0 16), ms; isplitr; (ipureintro; exact ⟨rfl, hmsLo, hmsHi⟩)
        iright; dsimp only [timevalStruct]; iexists b, 0, 0, 16; wp_post
      iintro %tvRv HtvPost
      have hneNull : AbsVal.ptr b (Int.ofNat 0) 0 16 ≠ .null := by intro h; cases h
      simp only [hneNull, ↓reduceIte, hmath]; icases HtvPost with ⟨%htvEq, Htv⟩; subst htvEq
      dsimp only [timevalStruct]; icases Htv with ⟨%b', %off', %lo', %hi', %hptrEq, Hsz, Hsec, Husec⟩
      obtain ⟨⟨rfl, rfl, rfl, rfl⟩, _, _, _⟩ := hptrEq; wp_bind; iintro Hfuel; wp_straight
      wp_select_sleep hSelect; iintro %r %hr Herr; wp_straight
      ihave Hbs16 := struct2_to_byteSlice hFlSec hFlUsec
        (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits])
        (by simp [sizeofTy, CTy.unqual, IntKind.bytes, IntKind.bits]) $$ [$Hsec $Husec]
      ihave HstkBack := lift_stackOwned_singleton (sz := 16) (by decide) $$ [$Hown $Hbs16]
      isplitl [HstkBack]; (iexact HstkBack); iintro !>
      rcases hr with rfl | rfl
      · wp_run; iexists 0; isplitr; (ipureintro; exact ⟨rfl, .inl rfl⟩); iframe
      · wp_straight; wp_errno_location hErrno; unfold errnoAny errnoPt; icases Herr with ⟨%errVal, Herr⟩; wp_straight
        have hErrBnd : -2147483648 ≤ Logic.Interface.PureEval.normInt .i32 errVal ∧
            Logic.Interface.PureEval.normInt .i32 errVal ≤ 2147483647 := by
          simp only [Logic.Interface.PureEval.normInt, IntKind.signed, IntKind.bits, ↓reduceIte, BitVec.toInt_ofInt]
          have h1 := Int.le_bmod (x := errVal) (m := 2 ^ 32) (by decide)
          have h2 := Int.bmod_lt (x := errVal) (m := 2 ^ 32) (by decide); omega
        by_cases heintr : Logic.Interface.PureEval.normInt .i32 errVal = 4
        · wp_run; iexists 0; isplitr; (ipureintro; exact ⟨rfl, .inl rfl⟩); iframe
        · wp_run; iexists (-1); isplitr; (ipureintro; exact ⟨rfl, .inr rfl⟩); iframe

end
end Curl.IrisProof.Wait
