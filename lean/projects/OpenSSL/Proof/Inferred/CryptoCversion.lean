import OpenSSL.Code.crypto.«cversion.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/cversion.c`: bodies proved under an inferred footprint

`OPENSSL_version_build_metadata`, `OPENSSL_version_major`, `OPENSSL_version_minor`,
`OPENSSL_version_patch`, `OPENSSL_version_pre_release`, `OpenSSL_version_num`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoCversion

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OPENSSL_version_build_metadata`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OPENSSL_version_build_metadata_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_build_metadata.params.map (·.ty)
  retTy := OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_build_metadata.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_build_metadata.retTy rv⌝

theorem OPENSSL_version_build_metadata_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "OPENSSL_version_build_metadata" OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_build_metadata (OPENSSL_version_build_metadata_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OPENSSL_version_major`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OPENSSL_version_major_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_major.params.map (·.ty)
  retTy := OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_major.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_major.retTy rv⌝

theorem OPENSSL_version_major_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "OPENSSL_version_major" OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_major (OPENSSL_version_major_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OPENSSL_version_minor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OPENSSL_version_minor_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_minor.params.map (·.ty)
  retTy := OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_minor.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_minor.retTy rv⌝

theorem OPENSSL_version_minor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "OPENSSL_version_minor" OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_minor (OPENSSL_version_minor_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OPENSSL_version_patch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OPENSSL_version_patch_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_patch.params.map (·.ty)
  retTy := OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_patch.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_patch.retTy rv⌝

theorem OPENSSL_version_patch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "OPENSSL_version_patch" OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_patch (OPENSSL_version_patch_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OPENSSL_version_pre_release`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OPENSSL_version_pre_release_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_pre_release.params.map (·.ty)
  retTy := OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_pre_release.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_pre_release.retTy rv⌝

theorem OPENSSL_version_pre_release_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "OPENSSL_version_pre_release" OpenSSL.Crypto.Cversion.sourceTU_fn_OPENSSL_version_pre_release (OPENSSL_version_pre_release_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OpenSSL_version_num`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OpenSSL_version_num_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Cversion.sourceTU_fn_OpenSSL_version_num.params.map (·.ty)
  retTy := OpenSSL.Crypto.Cversion.sourceTU_fn_OpenSSL_version_num.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Cversion.sourceTU_fn_OpenSSL_version_num.retTy rv⌝

theorem OpenSSL_version_num_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "OpenSSL_version_num" OpenSSL.Crypto.Cversion.sourceTU_fn_OpenSSL_version_num (OpenSSL_version_num_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoCversion
