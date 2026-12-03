import OpenSSL.Code.crypto.cms.«cms_asn1.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/cms/cms_asn1.c`: bodies proved under an inferred footprint

`CMS_Attributes_Sign_it`, `CMS_Attributes_Verify_it`, `CMS_AuthEnvelopedData_it`,
`CMS_AuthenticatedData_it`, `CMS_CMSORIforKEMOtherInfo_it`, `CMS_CertificateChoices_it`,
`CMS_CompressedData_it`, `CMS_ContentInfo_adb`, `CMS_ContentInfo_it`, `CMS_DigestedData_it`,
`CMS_EncapsulatedContentInfo_it`, `CMS_EncryptedContentInfo_it`, `CMS_EncryptedData_it`,
`CMS_EnvelopedData_it`, `CMS_IssuerAndSerialNumber_it`, `CMS_KEKIdentifier_it`,
`CMS_KEKRecipientInfo_it`, `CMS_KEMRecipientInfo_it`, `CMS_KeyAgreeRecipientIdentifier_it`,
`CMS_KeyAgreeRecipientInfo_it`, `CMS_KeyTransRecipientInfo_it`,
`CMS_OriginatorIdentifierOrKey_it`, `CMS_OriginatorInfo_it`, `CMS_OriginatorPublicKey_it`,
`CMS_OtherCertificateFormat_it`, `CMS_OtherKeyAttribute_it`, `CMS_OtherRecipientInfo_adb`,
`CMS_OtherRecipientInfo_it`, `CMS_OtherRevocationInfoFormat_it`, `CMS_PasswordRecipientInfo_it`,
`CMS_ReceiptRequest_it`, `CMS_Receipt_it`, `CMS_ReceiptsFrom_it`, `CMS_RecipientEncryptedKey_it`,
`CMS_RecipientInfo_it`, `CMS_RecipientKeyIdentifier_it`, `CMS_RevocationInfoChoice_it`,
`CMS_SharedInfo_it`, `CMS_SignedData_it`, `CMS_SignerIdentifier_it`, `CMS_SignerInfo_it`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoCmsCmsAsn1

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_Attributes_Sign_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_Attributes_Sign_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_Attributes_Sign_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_Attributes_Sign_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_Attributes_Sign_it.retTy rv⌝

theorem CMS_Attributes_Sign_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_Attributes_Sign_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_Attributes_Sign_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_Attributes_Sign_it (CMS_Attributes_Sign_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_Attributes_Verify_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_Attributes_Verify_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_Attributes_Verify_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_Attributes_Verify_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_Attributes_Verify_it.retTy rv⌝

theorem CMS_Attributes_Verify_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_Attributes_Verify_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_Attributes_Verify_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_Attributes_Verify_it (CMS_Attributes_Verify_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_AuthEnvelopedData_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_AuthEnvelopedData_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_AuthEnvelopedData_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_AuthEnvelopedData_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_AuthEnvelopedData_it.retTy rv⌝

theorem CMS_AuthEnvelopedData_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_AuthEnvelopedData_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_AuthEnvelopedData_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_AuthEnvelopedData_it (CMS_AuthEnvelopedData_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_AuthenticatedData_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_AuthenticatedData_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_AuthenticatedData_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_AuthenticatedData_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_AuthenticatedData_it.retTy rv⌝

theorem CMS_AuthenticatedData_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_AuthenticatedData_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_AuthenticatedData_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_AuthenticatedData_it (CMS_AuthenticatedData_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_CMSORIforKEMOtherInfo_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_CMSORIforKEMOtherInfo_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_CMSORIforKEMOtherInfo_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_CMSORIforKEMOtherInfo_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_CMSORIforKEMOtherInfo_it.retTy rv⌝

theorem CMS_CMSORIforKEMOtherInfo_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_CMSORIforKEMOtherInfo_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_CMSORIforKEMOtherInfo_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_CMSORIforKEMOtherInfo_it (CMS_CMSORIforKEMOtherInfo_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_CertificateChoices_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_CertificateChoices_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_CertificateChoices_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_CertificateChoices_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_CertificateChoices_it.retTy rv⌝

theorem CMS_CertificateChoices_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_CertificateChoices_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_CertificateChoices_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_CertificateChoices_it (CMS_CertificateChoices_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_CompressedData_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_CompressedData_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_CompressedData_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_CompressedData_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_CompressedData_it.retTy rv⌝

theorem CMS_CompressedData_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_CompressedData_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_CompressedData_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_CompressedData_it (CMS_CompressedData_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_ContentInfo_adb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_ContentInfo_adb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_ContentInfo_adb.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_ContentInfo_adb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_ContentInfo_adb.retTy rv⌝

theorem CMS_ContentInfo_adb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_ContentInfo_adb" ++ prog.globalEnv).lookup "internal_adb" = some (b0, (.const_ (.typedef "ASN1_ADB" (.structTy "ASN1_ADB_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_ContentInfo_adb" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_ContentInfo_adb (CMS_ContentInfo_adb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_ContentInfo_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_ContentInfo_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_ContentInfo_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_ContentInfo_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_ContentInfo_it.retTy rv⌝

theorem CMS_ContentInfo_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_ContentInfo_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_ContentInfo_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_ContentInfo_it (CMS_ContentInfo_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_DigestedData_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_DigestedData_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_DigestedData_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_DigestedData_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_DigestedData_it.retTy rv⌝

theorem CMS_DigestedData_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_DigestedData_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_DigestedData_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_DigestedData_it (CMS_DigestedData_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_EncapsulatedContentInfo_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_EncapsulatedContentInfo_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_EncapsulatedContentInfo_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_EncapsulatedContentInfo_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_EncapsulatedContentInfo_it.retTy rv⌝

theorem CMS_EncapsulatedContentInfo_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_EncapsulatedContentInfo_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_EncapsulatedContentInfo_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_EncapsulatedContentInfo_it (CMS_EncapsulatedContentInfo_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_EncryptedContentInfo_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_EncryptedContentInfo_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_EncryptedContentInfo_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_EncryptedContentInfo_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_EncryptedContentInfo_it.retTy rv⌝

theorem CMS_EncryptedContentInfo_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_EncryptedContentInfo_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_EncryptedContentInfo_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_EncryptedContentInfo_it (CMS_EncryptedContentInfo_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_EncryptedData_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_EncryptedData_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_EncryptedData_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_EncryptedData_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_EncryptedData_it.retTy rv⌝

theorem CMS_EncryptedData_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_EncryptedData_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_EncryptedData_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_EncryptedData_it (CMS_EncryptedData_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_EnvelopedData_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_EnvelopedData_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_EnvelopedData_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_EnvelopedData_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_EnvelopedData_it.retTy rv⌝

theorem CMS_EnvelopedData_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_EnvelopedData_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_EnvelopedData_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_EnvelopedData_it (CMS_EnvelopedData_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_IssuerAndSerialNumber_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_IssuerAndSerialNumber_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_IssuerAndSerialNumber_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_IssuerAndSerialNumber_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_IssuerAndSerialNumber_it.retTy rv⌝

theorem CMS_IssuerAndSerialNumber_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_IssuerAndSerialNumber_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_IssuerAndSerialNumber_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_IssuerAndSerialNumber_it (CMS_IssuerAndSerialNumber_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_KEKIdentifier_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_KEKIdentifier_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KEKIdentifier_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KEKIdentifier_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KEKIdentifier_it.retTy rv⌝

theorem CMS_KEKIdentifier_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_KEKIdentifier_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_KEKIdentifier_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KEKIdentifier_it (CMS_KEKIdentifier_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_KEKRecipientInfo_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_KEKRecipientInfo_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KEKRecipientInfo_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KEKRecipientInfo_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KEKRecipientInfo_it.retTy rv⌝

theorem CMS_KEKRecipientInfo_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_KEKRecipientInfo_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_KEKRecipientInfo_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KEKRecipientInfo_it (CMS_KEKRecipientInfo_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_KEMRecipientInfo_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_KEMRecipientInfo_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KEMRecipientInfo_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KEMRecipientInfo_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KEMRecipientInfo_it.retTy rv⌝

theorem CMS_KEMRecipientInfo_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_KEMRecipientInfo_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_KEMRecipientInfo_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KEMRecipientInfo_it (CMS_KEMRecipientInfo_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_KeyAgreeRecipientIdentifier_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_KeyAgreeRecipientIdentifier_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KeyAgreeRecipientIdentifier_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KeyAgreeRecipientIdentifier_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KeyAgreeRecipientIdentifier_it.retTy rv⌝

theorem CMS_KeyAgreeRecipientIdentifier_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_KeyAgreeRecipientIdentifier_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_KeyAgreeRecipientIdentifier_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KeyAgreeRecipientIdentifier_it (CMS_KeyAgreeRecipientIdentifier_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_KeyAgreeRecipientInfo_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_KeyAgreeRecipientInfo_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KeyAgreeRecipientInfo_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KeyAgreeRecipientInfo_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KeyAgreeRecipientInfo_it.retTy rv⌝

theorem CMS_KeyAgreeRecipientInfo_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_KeyAgreeRecipientInfo_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_KeyAgreeRecipientInfo_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KeyAgreeRecipientInfo_it (CMS_KeyAgreeRecipientInfo_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_KeyTransRecipientInfo_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_KeyTransRecipientInfo_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KeyTransRecipientInfo_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KeyTransRecipientInfo_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KeyTransRecipientInfo_it.retTy rv⌝

theorem CMS_KeyTransRecipientInfo_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_KeyTransRecipientInfo_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_KeyTransRecipientInfo_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_KeyTransRecipientInfo_it (CMS_KeyTransRecipientInfo_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_OriginatorIdentifierOrKey_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_OriginatorIdentifierOrKey_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OriginatorIdentifierOrKey_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OriginatorIdentifierOrKey_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OriginatorIdentifierOrKey_it.retTy rv⌝

theorem CMS_OriginatorIdentifierOrKey_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_OriginatorIdentifierOrKey_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_OriginatorIdentifierOrKey_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OriginatorIdentifierOrKey_it (CMS_OriginatorIdentifierOrKey_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_OriginatorInfo_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_OriginatorInfo_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OriginatorInfo_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OriginatorInfo_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OriginatorInfo_it.retTy rv⌝

theorem CMS_OriginatorInfo_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_OriginatorInfo_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_OriginatorInfo_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OriginatorInfo_it (CMS_OriginatorInfo_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_OriginatorPublicKey_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_OriginatorPublicKey_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OriginatorPublicKey_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OriginatorPublicKey_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OriginatorPublicKey_it.retTy rv⌝

theorem CMS_OriginatorPublicKey_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_OriginatorPublicKey_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_OriginatorPublicKey_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OriginatorPublicKey_it (CMS_OriginatorPublicKey_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_OtherCertificateFormat_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_OtherCertificateFormat_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherCertificateFormat_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherCertificateFormat_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherCertificateFormat_it.retTy rv⌝

theorem CMS_OtherCertificateFormat_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_OtherCertificateFormat_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_OtherCertificateFormat_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherCertificateFormat_it (CMS_OtherCertificateFormat_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_OtherKeyAttribute_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_OtherKeyAttribute_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherKeyAttribute_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherKeyAttribute_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherKeyAttribute_it.retTy rv⌝

theorem CMS_OtherKeyAttribute_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_OtherKeyAttribute_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_OtherKeyAttribute_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherKeyAttribute_it (CMS_OtherKeyAttribute_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_OtherRecipientInfo_adb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_OtherRecipientInfo_adb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherRecipientInfo_adb.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherRecipientInfo_adb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherRecipientInfo_adb.retTy rv⌝

theorem CMS_OtherRecipientInfo_adb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_OtherRecipientInfo_adb" ++ prog.globalEnv).lookup "internal_adb" = some (b0, (.const_ (.typedef "ASN1_ADB" (.structTy "ASN1_ADB_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_OtherRecipientInfo_adb" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherRecipientInfo_adb (CMS_OtherRecipientInfo_adb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_OtherRecipientInfo_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_OtherRecipientInfo_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherRecipientInfo_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherRecipientInfo_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherRecipientInfo_it.retTy rv⌝

theorem CMS_OtherRecipientInfo_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_OtherRecipientInfo_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_OtherRecipientInfo_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherRecipientInfo_it (CMS_OtherRecipientInfo_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_OtherRevocationInfoFormat_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_OtherRevocationInfoFormat_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherRevocationInfoFormat_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherRevocationInfoFormat_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherRevocationInfoFormat_it.retTy rv⌝

theorem CMS_OtherRevocationInfoFormat_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_OtherRevocationInfoFormat_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_OtherRevocationInfoFormat_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_OtherRevocationInfoFormat_it (CMS_OtherRevocationInfoFormat_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_PasswordRecipientInfo_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_PasswordRecipientInfo_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_PasswordRecipientInfo_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_PasswordRecipientInfo_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_PasswordRecipientInfo_it.retTy rv⌝

theorem CMS_PasswordRecipientInfo_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_PasswordRecipientInfo_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_PasswordRecipientInfo_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_PasswordRecipientInfo_it (CMS_PasswordRecipientInfo_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_ReceiptRequest_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_ReceiptRequest_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_ReceiptRequest_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_ReceiptRequest_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_ReceiptRequest_it.retTy rv⌝

theorem CMS_ReceiptRequest_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_ReceiptRequest_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_ReceiptRequest_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_ReceiptRequest_it (CMS_ReceiptRequest_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_Receipt_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_Receipt_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_Receipt_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_Receipt_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_Receipt_it.retTy rv⌝

theorem CMS_Receipt_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_Receipt_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_Receipt_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_Receipt_it (CMS_Receipt_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_ReceiptsFrom_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_ReceiptsFrom_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_ReceiptsFrom_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_ReceiptsFrom_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_ReceiptsFrom_it.retTy rv⌝

theorem CMS_ReceiptsFrom_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_ReceiptsFrom_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_ReceiptsFrom_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_ReceiptsFrom_it (CMS_ReceiptsFrom_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_RecipientEncryptedKey_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_RecipientEncryptedKey_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_RecipientEncryptedKey_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_RecipientEncryptedKey_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_RecipientEncryptedKey_it.retTy rv⌝

theorem CMS_RecipientEncryptedKey_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_RecipientEncryptedKey_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_RecipientEncryptedKey_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_RecipientEncryptedKey_it (CMS_RecipientEncryptedKey_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_RecipientInfo_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_RecipientInfo_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_RecipientInfo_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_RecipientInfo_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_RecipientInfo_it.retTy rv⌝

theorem CMS_RecipientInfo_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_RecipientInfo_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_RecipientInfo_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_RecipientInfo_it (CMS_RecipientInfo_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_RecipientKeyIdentifier_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_RecipientKeyIdentifier_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_RecipientKeyIdentifier_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_RecipientKeyIdentifier_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_RecipientKeyIdentifier_it.retTy rv⌝

theorem CMS_RecipientKeyIdentifier_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_RecipientKeyIdentifier_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_RecipientKeyIdentifier_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_RecipientKeyIdentifier_it (CMS_RecipientKeyIdentifier_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_RevocationInfoChoice_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_RevocationInfoChoice_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_RevocationInfoChoice_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_RevocationInfoChoice_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_RevocationInfoChoice_it.retTy rv⌝

theorem CMS_RevocationInfoChoice_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_RevocationInfoChoice_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_RevocationInfoChoice_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_RevocationInfoChoice_it (CMS_RevocationInfoChoice_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_SharedInfo_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_SharedInfo_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_SharedInfo_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_SharedInfo_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_SharedInfo_it.retTy rv⌝

theorem CMS_SharedInfo_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_SharedInfo_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_SharedInfo_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_SharedInfo_it (CMS_SharedInfo_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_SignedData_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_SignedData_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_SignedData_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_SignedData_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_SignedData_it.retTy rv⌝

theorem CMS_SignedData_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_SignedData_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_SignedData_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_SignedData_it (CMS_SignedData_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_SignerIdentifier_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_SignerIdentifier_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_SignerIdentifier_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_SignerIdentifier_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_SignerIdentifier_it.retTy rv⌝

theorem CMS_SignerIdentifier_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_SignerIdentifier_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_SignerIdentifier_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_SignerIdentifier_it (CMS_SignerIdentifier_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CMS_SignerInfo_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CMS_SignerInfo_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_SignerInfo_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_SignerInfo_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_SignerInfo_it.retTy rv⌝

theorem CMS_SignerInfo_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "CMS_SignerInfo_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "CMS_SignerInfo_it" OpenSSL.CryptoCms.CmsAsn1.sourceTU_fn_CMS_SignerInfo_it (CMS_SignerInfo_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoCmsCmsAsn1
