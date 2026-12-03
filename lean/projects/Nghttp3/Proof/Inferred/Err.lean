import Nghttp3.Code.lib.«nghttp3_err.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/nghttp3_err.c`: bodies proved under an inferred footprint

`nghttp3_err_infer_quic_app_error_code`, `nghttp3_err_is_fatal`, `nghttp3_strerror`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp3/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp3.Proof.Inferred.Err

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_err_infer_quic_app_error_code`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_err_infer_quic_app_error_code_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Err.errTU_fn_nghttp3_err_infer_quic_app_error_code.params.map (·.ty)
  retTy := Nghttp3.Err.errTU_fn_nghttp3_err_infer_quic_app_error_code.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Err.errTU_fn_nghttp3_err_infer_quic_app_error_code.retTy rv⌝

theorem nghttp3_err_infer_quic_app_error_code_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_err_infer_quic_app_error_code" Nghttp3.Err.errTU_fn_nghttp3_err_infer_quic_app_error_code (nghttp3_err_infer_quic_app_error_code_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_err_is_fatal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_err_is_fatal_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Err.errTU_fn_nghttp3_err_is_fatal.params.map (·.ty)
  retTy := Nghttp3.Err.errTU_fn_nghttp3_err_is_fatal.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Err.errTU_fn_nghttp3_err_is_fatal.retTy rv⌝

theorem nghttp3_err_is_fatal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_err_is_fatal" Nghttp3.Err.errTU_fn_nghttp3_err_is_fatal (nghttp3_err_is_fatal_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_strerror`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_strerror_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Nghttp3.Err.errTU_fn_nghttp3_strerror.params.map (·.ty)
  retTy := Nghttp3.Err.errTU_fn_nghttp3_strerror.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Err.errTU_fn_nghttp3_strerror.retTy rv⌝

theorem nghttp3_strerror_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp3_strerror" Nghttp3.Err.errTU_fn_nghttp3_strerror (nghttp3_strerror_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Nghttp3.Proof.Inferred.Err
