import Curl.Code.lib.«setopt.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/setopt.c`: `value_range`

`value_range(value, below_error, min, max)` rejects `*value < below_error` and otherwise clamps
`*value` into `[min, max]`. `value_range_body` proves the body in `SepLogic.PCM`: `value`
points at any offset of any block, the `long` there is writable and initialised, the three
bounds are any `long`s; the `long` is given back writable, holding some value.

The function is `static` and has no contract of its own; this theorem is a statement about its
body in the PCM logic and is not a conjunct of `Curl.Spec.Goal.safety`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Setopt

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Curl.Lib.Setopt

/-- `value_range(value, below_error, min, max)`: `*value` is a writable, initialised `long`. -/
def valueRangeSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := sourceTU_fn_value_range.params.map (·.ty)
  retTy := sourceTU_fn_value_range.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    let (b, o, v, be, lo, hi) := g
    ⌜args = [.ptr b (Int64.ofInt (o : Int)), .int .i64 be, .int .i64 lo, .int .i64 hi] ∧
      o < ptrDiffLimit⌝ ∗
    PointsToRW tags b o (.int .i64) (.int .i64 v)
  post := fun g _ rv =>
    ⌜PCMRetCanon sourceTU_fn_value_range.retTy rv⌝ ∗
    pexists fun v' : BitVec 64 => PointsToRW tags g.1 g.2.1 (.int .i64) (.int .i64 v')

theorem value_range_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hOk : enumConst? prog.tags "CURLE_OK" = some 0)
    (hBad : enumConst? prog.tags "CURLE_BAD_FUNCTION_ARGUMENT" = some 43)
    (hgOk : (prog.fnStatics "value_range" ++ prog.globalEnv).lookup "CURLE_OK" = none)
    (hgBad : (prog.fnStatics "value_range" ++ prog.globalEnv).lookup
      "CURLE_BAD_FUNCTION_ARGUMENT" = none) :
    PCMBodyValid prog cfg ext n "value_range" sourceTU_fn_value_range
      (valueRangeSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, v, be, lo, hi⟩
  have ⟨heq, hlim⟩ := _hSt.elim_pure_sep_right.1
  replace _hSt := _hSt.elim_pure_sep_right.2
  injection heq with hp htl
  injection htl with h1 htl
  injection htl with h2 htl
  injection htl with h3 _
  injection h1 with _ h1
  injection h2 with _ h2
  injection h3 with _ h3
  subst hp h1 h2 h3
  pcm_big

/-- info: 'Curl.Proof.Setopt.value_range_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms value_range_body

end Curl.Proof.Setopt
