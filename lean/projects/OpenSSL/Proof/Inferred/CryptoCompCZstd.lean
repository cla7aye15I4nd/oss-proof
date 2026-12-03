import OpenSSL.Code.crypto.comp.«c_zstd.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/comp/c_zstd.c`: bodies proved under an inferred footprint

`BIO_f_zstd`, `COMP_zstd`, `COMP_zstd_oneshot`, `ossl_comp_zstd_cleanup`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoCompCZstd

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_f_zstd`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BIO_f_zstd_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoComp.CZstd.sourceTU_fn_BIO_f_zstd.params.map (·.ty)
  retTy := OpenSSL.CryptoComp.CZstd.sourceTU_fn_BIO_f_zstd.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoComp.CZstd.sourceTU_fn_BIO_f_zstd.retTy rv⌝

theorem BIO_f_zstd_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BIO_f_zstd" OpenSSL.CryptoComp.CZstd.sourceTU_fn_BIO_f_zstd (BIO_f_zstd_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `COMP_zstd`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def COMP_zstd_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoComp.CZstd.sourceTU_fn_COMP_zstd.params.map (·.ty)
  retTy := OpenSSL.CryptoComp.CZstd.sourceTU_fn_COMP_zstd.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoComp.CZstd.sourceTU_fn_COMP_zstd.retTy rv⌝

theorem COMP_zstd_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "COMP_zstd" OpenSSL.CryptoComp.CZstd.sourceTU_fn_COMP_zstd (COMP_zstd_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `COMP_zstd_oneshot`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def COMP_zstd_oneshot_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoComp.CZstd.sourceTU_fn_COMP_zstd_oneshot.params.map (·.ty)
  retTy := OpenSSL.CryptoComp.CZstd.sourceTU_fn_COMP_zstd_oneshot.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoComp.CZstd.sourceTU_fn_COMP_zstd_oneshot.retTy rv⌝

theorem COMP_zstd_oneshot_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "COMP_zstd_oneshot" OpenSSL.CryptoComp.CZstd.sourceTU_fn_COMP_zstd_oneshot (COMP_zstd_oneshot_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_comp_zstd_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_comp_zstd_cleanup_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoComp.CZstd.sourceTU_fn_ossl_comp_zstd_cleanup.params.map (·.ty)
  retTy := OpenSSL.CryptoComp.CZstd.sourceTU_fn_ossl_comp_zstd_cleanup.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoComp.CZstd.sourceTU_fn_ossl_comp_zstd_cleanup.retTy rv⌝

theorem ossl_comp_zstd_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_comp_zstd_cleanup" OpenSSL.CryptoComp.CZstd.sourceTU_fn_ossl_comp_zstd_cleanup (ossl_comp_zstd_cleanup_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoCompCZstd
