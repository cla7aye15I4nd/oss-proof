import OpenSSL.Code.crypto.x509.«v3_info.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/x509/v3_info.c`: bodies proved under an inferred footprint

`ACCESS_DESCRIPTION_it`, `AUTHORITY_INFO_ACCESS_it`,
`ossl_check_ACCESS_DESCRIPTION_compfunc_type`, `ossl_check_ACCESS_DESCRIPTION_freefunc_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoX509V3Info

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ACCESS_DESCRIPTION_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ACCESS_DESCRIPTION_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Info.sourceTU_fn_ACCESS_DESCRIPTION_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Info.sourceTU_fn_ACCESS_DESCRIPTION_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Info.sourceTU_fn_ACCESS_DESCRIPTION_it.retTy rv⌝

theorem ACCESS_DESCRIPTION_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ACCESS_DESCRIPTION_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "ACCESS_DESCRIPTION_it" OpenSSL.CryptoX509.V3Info.sourceTU_fn_ACCESS_DESCRIPTION_it (ACCESS_DESCRIPTION_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `AUTHORITY_INFO_ACCESS_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def AUTHORITY_INFO_ACCESS_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Info.sourceTU_fn_AUTHORITY_INFO_ACCESS_it.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Info.sourceTU_fn_AUTHORITY_INFO_ACCESS_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Info.sourceTU_fn_AUTHORITY_INFO_ACCESS_it.retTy rv⌝

theorem AUTHORITY_INFO_ACCESS_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "AUTHORITY_INFO_ACCESS_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "AUTHORITY_INFO_ACCESS_it" OpenSSL.CryptoX509.V3Info.sourceTU_fn_AUTHORITY_INFO_ACCESS_it (AUTHORITY_INFO_ACCESS_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_ACCESS_DESCRIPTION_compfunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_ACCESS_DESCRIPTION_compfunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Info.sourceTU_fn_ossl_check_ACCESS_DESCRIPTION_compfunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Info.sourceTU_fn_ossl_check_ACCESS_DESCRIPTION_compfunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Info.sourceTU_fn_ossl_check_ACCESS_DESCRIPTION_compfunc_type.retTy rv⌝

theorem ossl_check_ACCESS_DESCRIPTION_compfunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_ACCESS_DESCRIPTION_compfunc_type" OpenSSL.CryptoX509.V3Info.sourceTU_fn_ossl_check_ACCESS_DESCRIPTION_compfunc_type (ossl_check_ACCESS_DESCRIPTION_compfunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_ACCESS_DESCRIPTION_freefunc_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_ACCESS_DESCRIPTION_freefunc_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoX509.V3Info.sourceTU_fn_ossl_check_ACCESS_DESCRIPTION_freefunc_type.params.map (·.ty)
  retTy := OpenSSL.CryptoX509.V3Info.sourceTU_fn_ossl_check_ACCESS_DESCRIPTION_freefunc_type.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoX509.V3Info.sourceTU_fn_ossl_check_ACCESS_DESCRIPTION_freefunc_type.retTy rv⌝

theorem ossl_check_ACCESS_DESCRIPTION_freefunc_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_ACCESS_DESCRIPTION_freefunc_type" OpenSSL.CryptoX509.V3Info.sourceTU_fn_ossl_check_ACCESS_DESCRIPTION_freefunc_type (ossl_check_ACCESS_DESCRIPTION_freefunc_type_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoX509V3Info
