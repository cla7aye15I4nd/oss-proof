import Curl.Code.lib.«progress.c»
import SepLogic.PCM.AutoSegment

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

The proof is one call of `pcm_run`: it runs the three `if`s and proves each of the five signed
`*` and `/` defined from the branch guards and the precondition.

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
  pcm_run

/-- info: 'Curl.Proof.Progress.trspeed_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trspeed_body

end Curl.Proof.Progress
