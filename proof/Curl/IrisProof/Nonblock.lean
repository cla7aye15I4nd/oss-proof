import Logic.Auto
import Curl.Code.All.Lib__curlx__nonblock

/-!
# `curl/lib/curlx/nonblock.c` on the Iris-based logic (`Curl.IrisProof.Nonblock`)

Verifies `curlx_nonblock` of `Curl.Code.All.Lib__curlx__nonblock.tu` against the `fcntl`
(`F_GETFL` / `F_SETFL`) external specification.
-/

namespace Curl.IrisProof.Nonblock

open Iris Iris.ProgramLogic Iris.BI Core Semantics Logic Logic.Soundness
open Logic.Interface (AbsVal)
open Curl.Code.All.Lib__curlx__nonblock

local stepindex Nat

noncomputable section

variable {hlc : HasLC} {GF : BundledGFunctors} [CGS hlc GF]

local bi (IProp GF)

/-- Specification of `int curlx_nonblock(curl_socket_t sockfd, int nonblock)`. -/
def nonblockSpec (tags : TypeEnv) : FnSpec GF where
  pre args := iprop(∃ sockfd nonblock : Int,
    ⌜args = [.int .i32 sockfd, .int .i32 nonblock] ∧
      IntKind.i32.inRange sockfd ∧ IntKind.i32.inRange nonblock⌝ ∗
    errnoAny tags)
  post _ rv := iprop(∃ r : Int, ⌜rv = .int .i32 r ∧ IntKind.i32.inRange r⌝ ∗ errnoAny tags)

/-- `lib/curlx/nonblock.c:curlx_nonblock`. -/
theorem curlx_nonblock_holds (prog : Program) (ext : ExtFn)
    (hExtFcntl : prog.findFn? ⟨none, "fcntl"⟩ = none)
    (hFcntl : FcntlFlValid ext prog.tags) :
    ⊢ fnHolds (GF := GF) prog ext tu.fns[0]! (nonblockSpec prog.tags) := by
  wp_start
  iintro ⟨%sockfd, %nonblock, %hp, Herr⟩
  obtain ⟨rfl, hfd, hnb⟩ := hp
  simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
    ↓reduceIte, decide_eq_true_eq] at hfd hnb
  wp_straight
  wp_fcntl_fl hFcntl
  iintro %flags %hfl Herr
  simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
    ↓reduceIte, decide_eq_true_eq] at hfl
  wp_straight
  by_cases hneg : flags < 0
  · wp_run; iexists (-1); isplitr; · (ipureintro; exact ⟨rfl, by decide⟩)
    iexact Herr
  · wp_straight
    by_cases hbit : (BitVec.ofInt 32 flags &&& 2048#32).toInt = 0 <;>
    by_cases hnb0 : nonblock = 0
    · wp_run; iexists 0; isplitr; · (ipureintro; exact ⟨rfl, by decide⟩)
      iexact Herr
    · wp_straight
      wp_fcntl_fl hFcntl
      iintro %r %hr Herr
      have hr' := hr
      simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
        ↓reduceIte, decide_eq_true_eq] at hr'
      wp_run; iexists r; isplitr; · (ipureintro; exact ⟨rfl, hr⟩)
      iexact Herr
    · wp_straight
      wp_fcntl_fl hFcntl
      iintro %r %hr Herr
      have hr' := hr
      simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
        ↓reduceIte, decide_eq_true_eq] at hr'
      wp_run; iexists r; isplitr; · (ipureintro; exact ⟨rfl, hr⟩)
      iexact Herr
    · wp_run; iexists 0; isplitr; · (ipureintro; exact ⟨rfl, by decide⟩)
      iexact Herr

end

end Curl.IrisProof.Nonblock
