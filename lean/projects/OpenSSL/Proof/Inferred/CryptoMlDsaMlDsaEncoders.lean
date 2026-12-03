import OpenSSL.Code.crypto.ml_dsa.«ml_dsa_encoders.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ml_dsa/ml_dsa_encoders.c`: bodies proved under an inferred footprint

`__uint16_identity`, `__uint32_identity`, `reduce_once`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaEncoders

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `__uint16_identity`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def __uint16_identity_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaEncoders.sourceTU_fn___uint16_identity.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaEncoders.sourceTU_fn___uint16_identity.retTy
  ghost := BitVec 16
  pre := fun g args =>
    ⌜args = [.int .u16 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaEncoders.sourceTU_fn___uint16_identity.retTy rv⌝

theorem __uint16_identity_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "__uint16_identity" OpenSSL.CryptoMlDsa.MlDsaEncoders.sourceTU_fn___uint16_identity (__uint16_identity_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `__uint32_identity`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def __uint32_identity_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaEncoders.sourceTU_fn___uint32_identity.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaEncoders.sourceTU_fn___uint32_identity.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaEncoders.sourceTU_fn___uint32_identity.retTy rv⌝

theorem __uint32_identity_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "__uint32_identity" OpenSSL.CryptoMlDsa.MlDsaEncoders.sourceTU_fn___uint32_identity (__uint32_identity_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `reduce_once`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def reduce_once_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoMlDsa.MlDsaEncoders.sourceTU_fn_reduce_once.params.map (·.ty)
  retTy := OpenSSL.CryptoMlDsa.MlDsaEncoders.sourceTU_fn_reduce_once.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoMlDsa.MlDsaEncoders.sourceTU_fn_reduce_once.retTy rv⌝

theorem reduce_once_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "reduce_once" OpenSSL.CryptoMlDsa.MlDsaEncoders.sourceTU_fn_reduce_once (reduce_once_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoMlDsaMlDsaEncoders
