import Curl.Code.lib.curlx.«timediff.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/curlx/timediff.c`: `curlx_mstotv`

`curlx_mstotv(tv, ms)` returns NULL when `tv` is NULL or `ms < 0`; otherwise it stores
`ms / 1000` and `(ms % 1000) * 1000` (or two zeros when `ms == 0`) into `tv->tv_sec` and
`tv->tv_usec` and returns `tv`. `curlx_mstotv_body` proves the body in `SepLogic.PCM` for both
cases of `tv`, chosen by the ghost `Option (BlockId × Nat)`:

- `none`: `tv` is NULL and nothing is owned;
- `some (b, o)`: `tv` points at offset `o` of block `b` and its two fields are writable (they
  may be uninitialised); they are given back writable.

`ms` is any `timediff_t`: the product `(ms % 1000) * 1000` cannot overflow, because the
remainder lies strictly between -1000 and 1000. The field layout of `struct timeval` is a
hypothesis.

Each case is one call of `pcm_run`: it closes the "valid pointer" side of the NULL test in the
NULL case, proves the signed `/`, `%` and `*` defined, merges the two branches of `if (ms > 0)`
(both leave the two fields written) and hands the fields back without their values.

This theorem is a statement about the body in the PCM logic and is not a conjunct of
`Curl.Spec.Goal.safety`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Timediff

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM
open Curl.LibCurlx.Timediff

/-- `time_t`, the type of `tv_sec`. -/
abbrev timeTy : CTy := .typedef "__time_t" (.int .i64)
/-- `suseconds_t`, the type of `tv_usec`. -/
abbrev usecTy : CTy := .typedef "__suseconds_t" (.int .i64)

/-- The argument `tv`. -/
def tvArg : Option (BlockId × Nat) → Val
  | none => .null
  | some (b, o) => .ptr b (Int64.ofInt (o : Int))

/-- The offset of a non-NULL `tv` leaves room for the struct. -/
def TvBounds : Option (BlockId × Nat) → Prop
  | none => True
  | some (_, o) => o + 8 < ptrDiffLimit

/-- The two fields of a non-NULL `tv`, writable. -/
def TvOwn (tags : TypeEnv) : Option (BlockId × Nat) → PProp
  | none => pemp
  | some (b, o) => PointsToAny tags b (o + 0) timeTy ∗ PointsToAny tags b (o + 8) usecTy

/-- `curlx_mstotv(tv, ms)`. -/
def mstotvSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := sourceTU_fn_curlx_mstotv.params.map (·.ty)
  retTy := sourceTU_fn_curlx_mstotv.retTy
  ghost := Option (BlockId × Nat) × BitVec IntKind.i64.bits
  pre := fun g args =>
    ⌜args = [tvArg g.1, .int .i64 g.2] ∧ TvBounds g.1⌝ ∗ TvOwn tags g.1
  post := fun g _ rv => ⌜PCMRetCanon sourceTU_fn_curlx_mstotv.retTy rv⌝ ∗ TvOwn tags g.1

theorem curlx_mstotv_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfSec : fieldLayout? prog.tags (.structTy "timeval") "tv_sec" = some (0, timeTy))
    (hfUsec : fieldLayout? prog.tags (.structTy "timeval") "tv_usec" = some (8, usecTy)) :
    PCMBodyValid prog cfg ext n "curlx_mstotv" sourceTU_fn_curlx_mstotv
      (mstotvSpec prog.tags) := by
  pcm_enter
  rcases _g with ⟨tv, ms⟩
  have ⟨heq, hb⟩ := _hSt.elim_pure_sep_right.1
  replace _hSt := _hSt.elim_pure_sep_right.2
  injection heq with h1 htl
  injection htl with h2 _
  injection h2 with _ h2
  have h2' := h2.symm
  subst h2'
  rcases tv with _ | ⟨b, o⟩
  · dsimp only [tvArg] at h1
    subst h1
    dsimp only [TvOwn] at _hSt hk
    pcm_run
  · dsimp only [tvArg] at h1
    subst h1
    dsimp only [TvOwn, TvBounds] at _hSt hk hb
    pcm_run

end Curl.Proof.Timediff
