import OpenSSL.Code.crypto.ec.curve448.«curve448.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ec/curve448/curve448.c`: bodies proved under an inferred footprint

`c448_succeed_if`, `constant_time_msb_64`, `mask_to_bool`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoEcCurve448Curve448

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `c448_succeed_if`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def c448_succeed_if_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEcCurve448.Curve448.sourceTU_fn_c448_succeed_if.params.map (·.ty)
  retTy := OpenSSL.CryptoEcCurve448.Curve448.sourceTU_fn_c448_succeed_if.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEcCurve448.Curve448.sourceTU_fn_c448_succeed_if.retTy rv⌝

theorem c448_succeed_if_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "c448_succeed_if" OpenSSL.CryptoEcCurve448.Curve448.sourceTU_fn_c448_succeed_if (c448_succeed_if_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `constant_time_msb_64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def constant_time_msb_64_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEcCurve448.Curve448.sourceTU_fn_constant_time_msb_64.params.map (·.ty)
  retTy := OpenSSL.CryptoEcCurve448.Curve448.sourceTU_fn_constant_time_msb_64.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEcCurve448.Curve448.sourceTU_fn_constant_time_msb_64.retTy rv⌝

theorem constant_time_msb_64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "constant_time_msb_64" OpenSSL.CryptoEcCurve448.Curve448.sourceTU_fn_constant_time_msb_64 (constant_time_msb_64_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `mask_to_bool`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def mask_to_bool_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoEcCurve448.Curve448.sourceTU_fn_mask_to_bool.params.map (·.ty)
  retTy := OpenSSL.CryptoEcCurve448.Curve448.sourceTU_fn_mask_to_bool.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoEcCurve448.Curve448.sourceTU_fn_mask_to_bool.retTy rv⌝

theorem mask_to_bool_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "mask_to_bool" OpenSSL.CryptoEcCurve448.Curve448.sourceTU_fn_mask_to_bool (mask_to_bool_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoEcCurve448Curve448
