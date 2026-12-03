import OpenSSL.Code.crypto.pkcs7.«pk7_asn1.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/pkcs7/pk7_asn1.c`: bodies proved under an inferred footprint

`PKCS7_ATTR_SIGN_it`, `PKCS7_ATTR_VERIFY_it`, `PKCS7_DIGEST_it`, `PKCS7_ENCRYPT_it`,
`PKCS7_ENC_CONTENT_it`, `PKCS7_ENVELOPE_it`, `PKCS7_ISSUER_AND_SERIAL_it`, `PKCS7_RECIP_INFO_it`,
`PKCS7_SIGNED_it`, `PKCS7_SIGNER_INFO_it`, `PKCS7_SIGN_ENVELOPE_it`, `PKCS7_adb`, `PKCS7_it`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoPkcs7Pk7Asn1

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS7_ATTR_SIGN_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS7_ATTR_SIGN_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ATTR_SIGN_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ATTR_SIGN_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ATTR_SIGN_it.retTy rv⌝

theorem PKCS7_ATTR_SIGN_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS7_ATTR_SIGN_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS7_ATTR_SIGN_it" OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ATTR_SIGN_it (PKCS7_ATTR_SIGN_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS7_ATTR_VERIFY_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS7_ATTR_VERIFY_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ATTR_VERIFY_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ATTR_VERIFY_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ATTR_VERIFY_it.retTy rv⌝

theorem PKCS7_ATTR_VERIFY_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS7_ATTR_VERIFY_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS7_ATTR_VERIFY_it" OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ATTR_VERIFY_it (PKCS7_ATTR_VERIFY_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS7_DIGEST_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS7_DIGEST_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_DIGEST_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_DIGEST_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_DIGEST_it.retTy rv⌝

theorem PKCS7_DIGEST_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS7_DIGEST_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS7_DIGEST_it" OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_DIGEST_it (PKCS7_DIGEST_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS7_ENCRYPT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS7_ENCRYPT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ENCRYPT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ENCRYPT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ENCRYPT_it.retTy rv⌝

theorem PKCS7_ENCRYPT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS7_ENCRYPT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS7_ENCRYPT_it" OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ENCRYPT_it (PKCS7_ENCRYPT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS7_ENC_CONTENT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS7_ENC_CONTENT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ENC_CONTENT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ENC_CONTENT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ENC_CONTENT_it.retTy rv⌝

theorem PKCS7_ENC_CONTENT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS7_ENC_CONTENT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS7_ENC_CONTENT_it" OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ENC_CONTENT_it (PKCS7_ENC_CONTENT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS7_ENVELOPE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS7_ENVELOPE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ENVELOPE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ENVELOPE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ENVELOPE_it.retTy rv⌝

theorem PKCS7_ENVELOPE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS7_ENVELOPE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS7_ENVELOPE_it" OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ENVELOPE_it (PKCS7_ENVELOPE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS7_ISSUER_AND_SERIAL_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS7_ISSUER_AND_SERIAL_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ISSUER_AND_SERIAL_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ISSUER_AND_SERIAL_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ISSUER_AND_SERIAL_it.retTy rv⌝

theorem PKCS7_ISSUER_AND_SERIAL_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS7_ISSUER_AND_SERIAL_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS7_ISSUER_AND_SERIAL_it" OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_ISSUER_AND_SERIAL_it (PKCS7_ISSUER_AND_SERIAL_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS7_RECIP_INFO_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS7_RECIP_INFO_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_RECIP_INFO_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_RECIP_INFO_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_RECIP_INFO_it.retTy rv⌝

theorem PKCS7_RECIP_INFO_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS7_RECIP_INFO_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS7_RECIP_INFO_it" OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_RECIP_INFO_it (PKCS7_RECIP_INFO_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS7_SIGNED_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS7_SIGNED_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_SIGNED_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_SIGNED_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_SIGNED_it.retTy rv⌝

theorem PKCS7_SIGNED_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS7_SIGNED_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS7_SIGNED_it" OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_SIGNED_it (PKCS7_SIGNED_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS7_SIGNER_INFO_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS7_SIGNER_INFO_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_SIGNER_INFO_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_SIGNER_INFO_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_SIGNER_INFO_it.retTy rv⌝

theorem PKCS7_SIGNER_INFO_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS7_SIGNER_INFO_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS7_SIGNER_INFO_it" OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_SIGNER_INFO_it (PKCS7_SIGNER_INFO_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS7_SIGN_ENVELOPE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS7_SIGN_ENVELOPE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_SIGN_ENVELOPE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_SIGN_ENVELOPE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_SIGN_ENVELOPE_it.retTy rv⌝

theorem PKCS7_SIGN_ENVELOPE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS7_SIGN_ENVELOPE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS7_SIGN_ENVELOPE_it" OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_SIGN_ENVELOPE_it (PKCS7_SIGN_ENVELOPE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS7_adb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS7_adb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_adb.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_adb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_adb.retTy rv⌝

theorem PKCS7_adb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS7_adb" ++ prog.globalEnv).lookup "internal_adb" = some (b0, (.const_ (.typedef "ASN1_ADB" (.structTy "ASN1_ADB_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS7_adb" OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_adb (PKCS7_adb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `PKCS7_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def PKCS7_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_it.params.map (·.ty)
  retTy := OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_it.retTy rv⌝

theorem PKCS7_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "PKCS7_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "PKCS7_it" OpenSSL.CryptoPkcs7.Pk7Asn1.sourceTU_fn_PKCS7_it (PKCS7_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoPkcs7Pk7Asn1
