import OpenSSL.Code.crypto.rsa.«rsa_asn1.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/rsa/rsa_asn1.c`: bodies proved under an inferred footprint

`RSAPrivateKey_it`, `RSAPublicKey_it`, `RSA_OAEP_PARAMS_it`, `RSA_PRIME_INFO_it`,
`RSA_PSS_PARAMS_it`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoRsaRsaAsn1

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RSAPrivateKey_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RSAPrivateKey_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSAPrivateKey_it.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSAPrivateKey_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSAPrivateKey_it.retTy rv⌝

theorem RSAPrivateKey_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "RSAPrivateKey_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "RSAPrivateKey_it" OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSAPrivateKey_it (RSAPrivateKey_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RSAPublicKey_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RSAPublicKey_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSAPublicKey_it.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSAPublicKey_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSAPublicKey_it.retTy rv⌝

theorem RSAPublicKey_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "RSAPublicKey_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "RSAPublicKey_it" OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSAPublicKey_it (RSAPublicKey_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RSA_OAEP_PARAMS_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RSA_OAEP_PARAMS_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSA_OAEP_PARAMS_it.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSA_OAEP_PARAMS_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSA_OAEP_PARAMS_it.retTy rv⌝

theorem RSA_OAEP_PARAMS_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "RSA_OAEP_PARAMS_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "RSA_OAEP_PARAMS_it" OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSA_OAEP_PARAMS_it (RSA_OAEP_PARAMS_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RSA_PRIME_INFO_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RSA_PRIME_INFO_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSA_PRIME_INFO_it.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSA_PRIME_INFO_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSA_PRIME_INFO_it.retTy rv⌝

theorem RSA_PRIME_INFO_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "RSA_PRIME_INFO_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "RSA_PRIME_INFO_it" OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSA_PRIME_INFO_it (RSA_PRIME_INFO_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RSA_PSS_PARAMS_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def RSA_PSS_PARAMS_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSA_PSS_PARAMS_it.params.map (·.ty)
  retTy := OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSA_PSS_PARAMS_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSA_PSS_PARAMS_it.retTy rv⌝

theorem RSA_PSS_PARAMS_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "RSA_PSS_PARAMS_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "RSA_PSS_PARAMS_it" OpenSSL.CryptoRsa.RsaAsn1.sourceTU_fn_RSA_PSS_PARAMS_it (RSA_PSS_PARAMS_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoRsaRsaAsn1
