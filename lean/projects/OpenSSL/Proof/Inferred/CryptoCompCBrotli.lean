import OpenSSL.Code.crypto.comp.«c_brotli.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/comp/c_brotli.c`: bodies proved under an inferred footprint

`BIO_f_brotli`, `COMP_brotli`, `COMP_brotli_oneshot`, `ossl_comp_brotli_cleanup`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoCompCBrotli

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIO_f_brotli`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BIO_f_brotli_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoComp.CBrotli.sourceTU_fn_BIO_f_brotli.params.map (·.ty)
  retTy := OpenSSL.CryptoComp.CBrotli.sourceTU_fn_BIO_f_brotli.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoComp.CBrotli.sourceTU_fn_BIO_f_brotli.retTy rv⌝

theorem BIO_f_brotli_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BIO_f_brotli" OpenSSL.CryptoComp.CBrotli.sourceTU_fn_BIO_f_brotli (BIO_f_brotli_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `COMP_brotli`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def COMP_brotli_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoComp.CBrotli.sourceTU_fn_COMP_brotli.params.map (·.ty)
  retTy := OpenSSL.CryptoComp.CBrotli.sourceTU_fn_COMP_brotli.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoComp.CBrotli.sourceTU_fn_COMP_brotli.retTy rv⌝

theorem COMP_brotli_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "COMP_brotli" OpenSSL.CryptoComp.CBrotli.sourceTU_fn_COMP_brotli (COMP_brotli_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `COMP_brotli_oneshot`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def COMP_brotli_oneshot_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoComp.CBrotli.sourceTU_fn_COMP_brotli_oneshot.params.map (·.ty)
  retTy := OpenSSL.CryptoComp.CBrotli.sourceTU_fn_COMP_brotli_oneshot.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoComp.CBrotli.sourceTU_fn_COMP_brotli_oneshot.retTy rv⌝

theorem COMP_brotli_oneshot_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "COMP_brotli_oneshot" OpenSSL.CryptoComp.CBrotli.sourceTU_fn_COMP_brotli_oneshot (COMP_brotli_oneshot_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_comp_brotli_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_comp_brotli_cleanup_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoComp.CBrotli.sourceTU_fn_ossl_comp_brotli_cleanup.params.map (·.ty)
  retTy := OpenSSL.CryptoComp.CBrotli.sourceTU_fn_ossl_comp_brotli_cleanup.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoComp.CBrotli.sourceTU_fn_ossl_comp_brotli_cleanup.retTy rv⌝

theorem ossl_comp_brotli_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_comp_brotli_cleanup" OpenSSL.CryptoComp.CBrotli.sourceTU_fn_ossl_comp_brotli_cleanup (ossl_comp_brotli_cleanup_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoCompCBrotli
