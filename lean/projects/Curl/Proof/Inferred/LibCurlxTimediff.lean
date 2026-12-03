import Curl.Code.lib.curlx.«timediff.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/curlx/timediff.c`: bodies proved under an inferred footprint

`curlx_mstotv`, `curlx_tvtoms`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibCurlxTimediff

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_mstotv`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def curlx_mstotv_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Timediff.sourceTU_fn_curlx_mstotv.params.map (·.ty)
  retTy := Curl.LibCurlx.Timediff.sourceTU_fn_curlx_mstotv.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "__time_t" (.int .i64)) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "__suseconds_t" (.int .i64))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Timediff.sourceTU_fn_curlx_mstotv.retTy rv⌝

theorem curlx_mstotv_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "timeval") "tv_sec" = some (0, (.typedef "__time_t" (.int .i64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "timeval") "tv_usec" = some (8, (.typedef "__suseconds_t" (.int .i64)))) :
    PCMBodyValid prog cfg ext n "curlx_mstotv" Curl.LibCurlx.Timediff.sourceTU_fn_curlx_mstotv (curlx_mstotv_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_tvtoms`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the 2 conditions under which the arithmetic of the body is defined
(no signed overflow, no shift out of range, no division by zero): the body is not safe
without them, and a caller has to establish them.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def curlx_tvtoms_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Timediff.sourceTU_fn_curlx_tvtoms.params.map (·.ty)
  retTy := Curl.LibCurlx.Timediff.sourceTU_fn_curlx_tvtoms.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ (-9223372036854775808 ≤ g.2.2.2.1.toInt * 1000 ∧ g.2.2.2.1.toInt * 1000 ≤ 9223372036854775807) ∧ (-9223372036854775808 ≤ (g.2.2.2.1.toInt * 1000).bmod 18446744073709551616 + (g.2.2.2.2.toInt.tdiv 1000).bmod 18446744073709551616 ∧  (g.2.2.2.1.toInt * 1000).bmod 18446744073709551616 + (g.2.2.2.2.toInt.tdiv 1000).bmod 18446744073709551616 ≤ 9223372036854775807)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "__time_t" (.int .i64)) (.int .i64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "__suseconds_t" (.int .i64)) (.int .i64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.LibCurlx.Timediff.sourceTU_fn_curlx_tvtoms.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "__time_t" (.int .i64)) (.int .i64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "__suseconds_t" (.int .i64)) (.int .i64 g.2.2.2.2)

theorem curlx_tvtoms_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "timeval") "tv_sec" = some (0, (.typedef "__time_t" (.int .i64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "timeval") "tv_usec" = some (8, (.typedef "__suseconds_t" (.int .i64)))) :
    PCMBodyValid prog cfg ext n "curlx_tvtoms" Curl.LibCurlx.Timediff.sourceTU_fn_curlx_tvtoms (curlx_tvtoms_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0 _hreq1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred.LibCurlxTimediff
