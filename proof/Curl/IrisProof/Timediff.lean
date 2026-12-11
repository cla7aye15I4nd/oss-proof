import Logic.Auto
import Curl.Code.All.Lib__curlx__timediff
import Curl.Math.Timediff

/-!
# `curl/lib/curlx/timediff.c` on the Iris-based logic (`Curl.IrisProof.Timediff`)

Verifies both functions of `Curl.Code.All.Lib__curlx__timediff.tu`:
* `curlx_mstotv` — refines `Curl.Math.mstotvMath`
* `curlx_tvtoms` — refines `Curl.Math.tvtomsMath`
-/

namespace Curl.IrisProof.Timediff

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal)
open Curl.Code.All.Lib__curlx__timediff Curl.Math

local stepindex Nat

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]

local bi (IProp GF)

/-- Owned `struct timeval` at pointer `tvPtr` with fields `tv_sec` and `tv_usec`.
Uses `c99BlkSizeGe` so it works identically for stack-allocated, heap-allocated, and
caller-borrowed `struct timeval` instances. -/
def timevalStruct (tags : TypeEnv) (tvPtr : AbsVal) (sec? usec? : Option Int) : IProp GF :=
  iprop(∃ (b : Nat) (off : Int) (lo hi : Nat),
    ⌜tvPtr = .ptr b off lo hi ∧ 0 ≤ off ∧ lo ≤ off.toNat ∧ off.toNat + 16 ≤ hi⌝ ∗
    lift (c99BlkSizeGe b hi) ∗
    fieldPt tags b off lo hi "timeval" "tv_sec" (.int .i64)
      (match sec? with | none => none | some s => some (.int .i64 s)) ∗
    fieldPt tags b off lo hi "timeval" "tv_usec" (.int .i64)
      (match usec? with | none => none | some u => some (.int .i64 u)))

/-- Specification of `struct timeval *curlx_mstotv(struct timeval *tv, timediff_t ms)`. -/
def mstotvSpec (tags : TypeEnv) : FnSpec GF where
  pre args := iprop(∃ (tv : AbsVal) (ms : Int),
    ⌜args = [tv, .int .i64 ms] ∧ inI64 ms⌝ ∗
    (⌜tv = .null⌝ ∨ timevalStruct tags tv none none))
  post args rv := match args with
    | [tv, .int .i64 ms] =>
      if tv = .null then iprop(⌜rv = .null⌝)
      else match mstotvMath ms with
        | none => iprop(⌜rv = .null⌝ ∗ timevalStruct tags tv none none)
        | some out => iprop(⌜rv = tv⌝ ∗ timevalStruct tags tv (some out.sec) (some out.usec))
    | _ => iprop(False)

/-- Specification of `timediff_t curlx_tvtoms(struct timeval *tv)`. -/
def tvtomsSpec (tags : TypeEnv) : FnSpec GF where
  pre args := iprop(∃ (tv : AbsVal) (val : Timeval),
    ⌜args = [tv] ∧ tvtomsSafe val⌝ ∗
    timevalStruct tags tv (some val.sec) (some val.usec))
  post args rv := match args with
    | [tv] => iprop(∃ val : Timeval,
        ⌜rv = .int .i64 (tvtomsMath val)⌝ ∗
        timevalStruct tags tv (some val.sec) (some val.usec))
    | _ => iprop(False)

/-- `lib/curlx/timediff.c:curlx_mstotv`. -/
theorem curlx_mstotv_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! (mstotvSpec prog.tags) := by
  wp_start
  dsimp only [timevalStruct]
  iintro ⟨%tv, %ms, %hp, Htv⟩
  obtain ⟨rfl, hmsLo, hmsHi⟩ := hp
  dsimp only [i64Min, i64Max] at hmsLo hmsHi
  icases Htv with (%hnull | ⟨%b, %off, %lo, %hi, %htv, Hlive, Hsec, Husec⟩)
  · subst hnull; wp_run; dsimp only; simp only [↓reduceIte]; wp_post
  · obtain ⟨rfl, hoff, hlo, hhi⟩ := htv
    have hne : AbsVal.ptr b off lo hi ≠ .null := by intro h; cases h
    wp_straight
    by_cases hlt : ms < 0
    · wp_run
      dsimp only; simp only [hne, ↓reduceIte, mstotvMath, hlt]
      isplitr; · ipureintro; trivial
      iexists b, off, lo, hi; wp_post
    · have hnonneg : 0 ≤ ms := by omega
      obtain ⟨out, hmath, _, _, _, _, hsecB, husecB, _⟩ := mstotvMath_bounds hnonneg hmsHi
      have ⟨hsecLo, hsecHi⟩ := hsecB; have ⟨husecLo, husecHi⟩ := husecB
      dsimp only [i64Min, i64Max] at hsecLo hsecHi husecLo husecHi
      wp_straight
      by_cases hgt : ms > 0
      · have hout : out = ⟨Int.tdiv ms 1000, Int.tmod ms 1000 * 1000⟩ := by
          simp [mstotvMath, hlt, hgt] at hmath; exact hmath.symm
        subst hout; dsimp only at hsecLo hsecHi husecLo husecHi
        have hremLo : -9223372036854775808 ≤ Int.tmod ms 1000 := by
          have := Int.tmod_nonneg (b := 1000) hnonneg; omega
        have hremHi : Int.tmod ms 1000 ≤ 9223372036854775807 := by
          have := Int.tmod_lt_of_pos ms (b := 1000) (by omega); omega
        wp_run
        dsimp only; simp only [hne, ↓reduceIte, hmath, Int.tdiv_eq_ediv_of_nonneg hnonneg,
          Int.tmod_eq_emod_of_nonneg hnonneg]
        isplitr; · ipureintro; trivial
        iexists b, off, lo, hi; wp_post
      · have hzero : ms = 0 := by omega
        subst hzero
        have hout : out = ⟨0, 0⟩ := by simp [mstotvMath] at hmath; exact hmath.symm
        subst hout
        wp_run
        dsimp only; simp only [hne, ↓reduceIte, hmath]
        isplitr; · ipureintro; trivial
        iexists b, off, lo, hi; wp_post

/-- `lib/curlx/timediff.c:curlx_tvtoms`. -/
theorem curlx_tvtoms_holds (prog : Program) (ext : ExtFn) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[1]! (tvtomsSpec prog.tags) := by
  wp_start
  dsimp only [timevalStruct]
  iintro ⟨%tv, %val, %hp, %b, %off, %lo, %hi, %htv, Hlive, Hsec, Husec⟩
  obtain ⟨rfl, ⟨hsLo, hsHi⟩, ⟨huLo, huHi⟩, ⟨hmLo, hmHi⟩, ⟨hdLo, hdHi⟩, ⟨htLo, htHi⟩⟩ := hp
  obtain ⟨rfl, hoff, hlo, hhi⟩ := htv
  dsimp only [i64Min, i64Max, tvtomsMath] at *
  wp_run
  iexists val
  isplitr; · ipureintro; rfl
  iexists b, off, lo, hi; wp_post

end

end Curl.IrisProof.Timediff
