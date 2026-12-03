import Curl.Code.lib.«progress.c»
import SepLogic.PCM.AutoSegment
import SepLogic.Hoare

/-!
# `lib/progress.c`: `trspeed`

`trspeed(size, us)` turns a byte count and a duration in microseconds into bytes per second:

    if (us < 1) return size * 1000000;
    else if (size < LONG_MAX / 1000000) return (size * 1000000) / us;
    else if (us >= 1000000) return size / (us / 1000000);
    else return LONG_MAX;

The two products `size * 1000000` are signed (`curl_off_t`) and overflow, which is undefined,
when `size` is far from 0: in the first branch for any `|size| > LONG_MAX / 1000000` (the
branch does not look at `size` at all), in the second for `size < LONG_MIN / 1000000` (the guard
only bounds `size` from above). `trspeed_body` therefore assumes exactly that the product is
representable whenever it is computed (`TrspeedNoOverflow`); nothing else is assumed. The two
divisions are safe: their divisors are at least 1.

`pcm_big` runs the three `if`s; it stops at each signed `*` and `/` whose safety depends on the
branch guard or on the precondition, and each of those five operations is taken by hand
(`applyBinary_i64_arith`, `evalIntBinary_div_i64`, `evalIntBinary_signed_div`) before `pcm_big`
resumes.

The function is `static` and has no contract of its own; this theorem is a statement about its
body in the PCM logic and is not a conjunct of `Curl.Spec.Goal.safety`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Progress

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Curl.Lib.Progress

/-- `size * 1000000` is a `curl_off_t` whenever `trspeed` computes it: when `us < 1`, and when
`size < LONG_MAX / 1000000`. -/
def TrspeedNoOverflow (size us : BitVec 64) : Prop :=
  (us.toInt < 1 ∨ size.toInt < 9223372036854) →
    -9223372036854775808 ≤ size.toInt * 1000000 ∧ size.toInt * 1000000 ≤ 9223372036854775807

/-- `trspeed(size, us)` for any two `curl_off_t`s whose product with 1000000 does not overflow
where it is computed. -/
def trspeedSpec : PCMFnSpec where
  paramTys := sourceTU_fn_trspeed.params.map (·.ty)
  retTy := sourceTU_fn_trspeed.retTy
  ghost := BitVec IntKind.i64.bits × BitVec IntKind.i64.bits
  pre := fun g args =>
    ⌜args = [.int .i64 g.1, .int .i64 g.2] ∧ TrspeedNoOverflow g.1 g.2⌝ ∗ pemp
  post := fun _ _ rv => ⌜PCMRetCanon sourceTU_fn_trspeed.retTy rv⌝

theorem bmod_toInt_self {w : Nat} (x : BitVec w) (m : Nat) (hm : m = 2 ^ w) :
    x.toInt.bmod m = x.toInt := by
  subst hm; exact BitVec.toInt_bmod_cancel x

theorem toInt_ofInt64 {x : Int} (h1 : -9223372036854775808 ≤ x) (h2 : x < 9223372036854775808) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  split <;> omega

/-- Bring the guard of a `curl_off_t` comparison with a literal into the form `x.toInt < c`. -/
macro "trspeed_guard_simp" " at " h:ident : tactic => `(tactic| (
  simp [C99.Sem.cmpOrd, Machine.IntKind.usualArith, Machine.IntKind.promote, Machine.IntKind.bits,
    Machine.IntKind.signed, Machine.IntKind.rank] at $h:ident
  try (erw [bmod_toInt_self] at $h:ident; rotate_left; decide)))

/-- `a * b`, `a / b` of two `curl_off_t`s as `evalIntBinary`. -/
theorem applyBinary_off_t {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} (op : BinOp)
    (a b : BitVec 64) :
    C99.Sem.applyBinary cfg tags m op (.int .i64 a) (.int .i64)
      (.int .i64 b) (CTy.typedef "curl_off_t" (.int .i64)).decay =
    C99.Sem.evalIntBinary op (.int .i64 a) (.int .i64 b) := rfl

theorem trspeed_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "trspeed" sourceTU_fn_trspeed trspeedSpec := by
  pcm_enter
  rcases _g with ⟨size, us⟩
  have ⟨heq, hno⟩ := _hSt.elim_pure_sep_right.1
  replace _hSt := _hSt.elim_pure_sep_right.2
  injection heq with h1 htl
  injection htl with h2 _
  injection h1 with _ h1
  injection h2 with _ h2
  have h1' := h1.symm
  have h2' := h2.symm
  subst h1' h2'
  dsimp only [TrspeedNoOverflow] at hno
  pcm_big
  · -- `us < 1`: `size * 1000000`
    trspeed_guard_simp at _hbr
    refine WP.of_exprPure (by
      unfold C99.Sem.stepExprPure
      dsimp only
      rw [applyBinary_i64_arith rfl rfl (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) rfl
        (by have h := hno (Or.inl _hbr); exact h)]
      rfl) ?_
    pcm_big
  · -- `size < LONG_MAX / 1000000`: `(size * 1000000) / us`
    trspeed_guard_simp at _hbr
    rename_i hb1 _
    trspeed_guard_simp at hb1
    refine WP.of_exprPure (by
      unfold C99.Sem.stepExprPure
      dsimp only
      rw [applyBinary_i64_arith rfl rfl (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) rfl
        (by have h := hno (Or.inr _hbr); exact h)]
      rfl) ?_
    pcm_big
    refine WP.of_exprPure (by
      unfold C99.Sem.stepExprPure
      dsimp only
      erw [applyBinary_off_t, evalIntBinary_div_i64 _ _ (by omega) (by omega)]
      rfl) ?_
    pcm_big
  · -- `us >= 1000000`: `size / (us / 1000000)`
    trspeed_guard_simp at _hbr
    have hus : 1000000 ≤ us.toInt := _hbr
    have hlt : us.toInt < 9223372036854775808 := by
      have := BitVec.toInt_lt (x := us); simp only [IntKind.bits] at this ⊢; omega
    have hq : (BitVec.ofInt IntKind.i64.bits (BitVec.ofInt IntKind.i32.bits 1000000).toInt).toInt =
        1000000 := by decide
    have hu : (BitVec.ofInt IntKind.i64.bits us.toInt).toInt = us.toInt := by
      simp only [BitVec.toInt_ofInt]; exact bmod_toInt_self us _ rfl
    refine WP.of_exprPure (by
      unfold C99.Sem.stepExprPure
      dsimp only
      erw [show C99.Sem.applyBinary cfg prog.tags _m .div (.int .i64 us)
          (CTy.typedef "curl_off_t" (.int .i64)).decay (.int .i32 (BitVec.ofInt IntKind.i32.bits 1000000))
          (.int .i32) = C99.Sem.evalIntBinary .div (.int .i64 us) (.int .i32 (BitVec.ofInt IntKind.i32.bits 1000000))
          from rfl]
      rw [evalIntBinary_signed_div (ck := .i64) rfl rfl _ _ (by simp only [IntKind.signed, ↓reduceIte]; rw [hq]; decide)
        (by
          simp only [IntKind.signed, ↓reduceIte]
          rw [hq, hu, Int.tdiv_eq_ediv_of_nonneg (by omega)]
          simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
            ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          have := BitVec.toInt_lt (x := us)
          simp only [IntKind.bits] at this hus hlt ⊢
          omega)]
      rfl) ?_
    simp only [IntKind.signed, ↓reduceIte, hq, hu]
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    have hq1 : (BitVec.ofInt IntKind.i64.bits (us.toInt / 1000000)).toInt = us.toInt / 1000000 :=
      toInt_ofInt64 (by omega) (by omega)
    refine WP.of_exprPure (by
      unfold C99.Sem.stepExprPure
      dsimp only
      erw [applyBinary_off_t, evalIntBinary_div_i64 _ _ (by erw [hq1]; omega) (by erw [hq1]; omega)]
      rfl) ?_
    pcm_big

/-- info: 'Curl.Proof.Progress.trspeed_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trspeed_body

end Curl.Proof.Progress
