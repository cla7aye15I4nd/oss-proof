import OpenSSL.Code.crypto.«defaults.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/defaults.c`: bodies proved under an inferred footprint

`ossl_get_modulesdir`, `ossl_get_openssldir`, `ossl_get_wininstallcontext`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoDefaults

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_get_modulesdir`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_get_modulesdir_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Defaults.sourceTU_fn_ossl_get_modulesdir.params.map (·.ty)
  retTy := OpenSSL.Crypto.Defaults.sourceTU_fn_ossl_get_modulesdir.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Defaults.sourceTU_fn_ossl_get_modulesdir.retTy rv⌝

theorem ossl_get_modulesdir_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_get_modulesdir" OpenSSL.Crypto.Defaults.sourceTU_fn_ossl_get_modulesdir (ossl_get_modulesdir_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_get_openssldir`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_get_openssldir_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Defaults.sourceTU_fn_ossl_get_openssldir.params.map (·.ty)
  retTy := OpenSSL.Crypto.Defaults.sourceTU_fn_ossl_get_openssldir.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Defaults.sourceTU_fn_ossl_get_openssldir.retTy rv⌝

theorem ossl_get_openssldir_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_get_openssldir" OpenSSL.Crypto.Defaults.sourceTU_fn_ossl_get_openssldir (ossl_get_openssldir_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_get_wininstallcontext`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_get_wininstallcontext_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.Crypto.Defaults.sourceTU_fn_ossl_get_wininstallcontext.params.map (·.ty)
  retTy := OpenSSL.Crypto.Defaults.sourceTU_fn_ossl_get_wininstallcontext.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.Crypto.Defaults.sourceTU_fn_ossl_get_wininstallcontext.retTy rv⌝

theorem ossl_get_wininstallcontext_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_get_wininstallcontext" OpenSSL.Crypto.Defaults.sourceTU_fn_ossl_get_wininstallcontext (ossl_get_wininstallcontext_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoDefaults
