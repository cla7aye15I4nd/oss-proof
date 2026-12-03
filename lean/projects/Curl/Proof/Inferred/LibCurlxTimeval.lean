import Curl.Code.lib.curlx.«timeval.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/curlx/timeval.c`: bodies proved under an inferred footprint

`curlx_ptimediff_ms`, `curlx_us_to_ceil_ms`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibCurlxTimeval

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_ptimediff_ms`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the 3 conditions under which the arithmetic of the body is defined
(no signed overflow, no shift out of range, no division by zero): the body is not safe
without them, and a caller has to establish them.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def curlx_ptimediff_ms_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Timeval.sourceTU_fn_curlx_ptimediff_ms.params.map (·.ty)
  retTy := Curl.LibCurlx.Timeval.sourceTU_fn_curlx_ptimediff_ms.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 32 × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ (-9223372036854775808 ≤ g.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.1.toInt ∧ g.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.1.toInt ≤ 9223372036854775807) ∧ (-2147483648 ≤ g.2.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.2.toInt ∧ g.2.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.2.toInt ≤ 2147483647) ∧ (¬(g.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.1.toInt).bmod 18446744073709551616 ≥ 9223372036854775 →  ¬(g.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.1.toInt).bmod 18446744073709551616 ≤ -9223372036854775 →   -9223372036854775808 ≤     ((g.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.1.toInt).bmod 18446744073709551616 * 1000).bmod 18446744073709551616 +      ((((g.2.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.2.toInt).bmod 4294967296).tdiv 1000).bmod 4294967296).bmod 18446744073709551616 ∧    ((g.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.1.toInt).bmod 18446744073709551616 * 1000).bmod 18446744073709551616 +      ((((g.2.2.2.2.2.2.1.toInt - g.2.2.2.2.2.2.2.2.toInt).bmod 4294967296).tdiv 1000).bmod 4294967296).bmod 18446744073709551616 ≤     9223372036854775807)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "time_t" (.typedef "__time_t" (.int .i64))) (.int .i64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "time_t" (.typedef "__time_t" (.int .i64))) (.int .i64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.LibCurlx.Timeval.sourceTU_fn_curlx_ptimediff_ms.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "time_t" (.typedef "__time_t" (.int .i64))) (.int .i64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "time_t" (.typedef "__time_t" (.int .i64))) (.int .i64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2)

theorem curlx_ptimediff_ms_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "curltime") "tv_sec" = some (0, (.typedef "time_t" (.typedef "__time_t" (.int .i64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "curltime") "tv_usec" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "curlx_ptimediff_ms" Curl.LibCurlx.Timeval.sourceTU_fn_curlx_ptimediff_ms (curlx_ptimediff_ms_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2, v1, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0, _hreq1, _hreq2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0 _hreq1 _hreq2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_us_to_ceil_ms`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def curlx_us_to_ceil_ms_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Timeval.sourceTU_fn_curlx_us_to_ceil_ms.params.map (·.ty)
  retTy := Curl.LibCurlx.Timeval.sourceTU_fn_curlx_us_to_ceil_ms.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .i64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Timeval.sourceTU_fn_curlx_us_to_ceil_ms.retTy rv⌝

theorem curlx_us_to_ceil_ms_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "curlx_us_to_ceil_ms" Curl.LibCurlx.Timeval.sourceTU_fn_curlx_us_to_ceil_ms (curlx_us_to_ceil_ms_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Curl.Proof.Inferred.LibCurlxTimeval
