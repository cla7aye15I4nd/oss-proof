import OpenSSL.Code.crypto.crmf.«crmf_asn.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/crmf/crmf_asn.c`: bodies proved under an inferred footprint

`OSSL_CRMF_ATTRIBUTETYPEANDVALUE_adb`, `OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it`,
`OSSL_CRMF_CERTID_it`, `OSSL_CRMF_CERTREQUEST_it`, `OSSL_CRMF_CERTTEMPLATE_it`,
`OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it`, `OSSL_CRMF_ENCKEYWITHID_it`, `OSSL_CRMF_ENCRYPTEDKEY_it`,
`OSSL_CRMF_ENCRYPTEDVALUE_it`, `OSSL_CRMF_MSGS_it`, `OSSL_CRMF_MSG_it`,
`OSSL_CRMF_OPTIONALVALIDITY_it`, `OSSL_CRMF_PBMPARAMETER_it`, `OSSL_CRMF_PKIPUBLICATIONINFO_it`,
`OSSL_CRMF_PKMACVALUE_it`, `OSSL_CRMF_POPOPRIVKEY_it`,
`OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it`, `OSSL_CRMF_POPOSIGNINGKEYINPUT_it`,
`OSSL_CRMF_POPOSIGNINGKEY_it`, `OSSL_CRMF_POPO_it`, `OSSL_CRMF_PRIVATEKEYINFO_it`,
`OSSL_CRMF_SINGLEPUBINFO_it`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoCrmfCrmfAsn

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_ATTRIBUTETYPEANDVALUE_adb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_ATTRIBUTETYPEANDVALUE_adb_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_adb.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_adb.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_adb.retTy rv⌝

theorem OSSL_CRMF_ATTRIBUTETYPEANDVALUE_adb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_ATTRIBUTETYPEANDVALUE_adb" ++ prog.globalEnv).lookup "internal_adb" = some (b0, (.const_ (.typedef "ASN1_ADB" (.structTy "ASN1_ADB_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_ATTRIBUTETYPEANDVALUE_adb" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_adb (OSSL_CRMF_ATTRIBUTETYPEANDVALUE_adb_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it.retTy rv⌝

theorem OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it (OSSL_CRMF_ATTRIBUTETYPEANDVALUE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_CERTID_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_CERTID_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_CERTID_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_CERTID_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_CERTID_it.retTy rv⌝

theorem OSSL_CRMF_CERTID_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_CERTID_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_CERTID_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_CERTID_it (OSSL_CRMF_CERTID_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_CERTREQUEST_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_CERTREQUEST_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_CERTREQUEST_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_CERTREQUEST_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_CERTREQUEST_it.retTy rv⌝

theorem OSSL_CRMF_CERTREQUEST_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_CERTREQUEST_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_CERTREQUEST_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_CERTREQUEST_it (OSSL_CRMF_CERTREQUEST_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_CERTTEMPLATE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_CERTTEMPLATE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_it.retTy rv⌝

theorem OSSL_CRMF_CERTTEMPLATE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_CERTTEMPLATE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_CERTTEMPLATE_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_it (OSSL_CRMF_CERTTEMPLATE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it.retTy rv⌝

theorem OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it (OSSL_CRMF_ENCKEYWITHID_IDENTIFIER_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_ENCKEYWITHID_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_ENCKEYWITHID_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ENCKEYWITHID_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ENCKEYWITHID_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ENCKEYWITHID_it.retTy rv⌝

theorem OSSL_CRMF_ENCKEYWITHID_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_ENCKEYWITHID_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_ENCKEYWITHID_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ENCKEYWITHID_it (OSSL_CRMF_ENCKEYWITHID_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_ENCRYPTEDKEY_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_ENCRYPTEDKEY_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ENCRYPTEDKEY_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ENCRYPTEDKEY_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ENCRYPTEDKEY_it.retTy rv⌝

theorem OSSL_CRMF_ENCRYPTEDKEY_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_ENCRYPTEDKEY_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_ENCRYPTEDKEY_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ENCRYPTEDKEY_it (OSSL_CRMF_ENCRYPTEDKEY_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_ENCRYPTEDVALUE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_ENCRYPTEDVALUE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ENCRYPTEDVALUE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ENCRYPTEDVALUE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ENCRYPTEDVALUE_it.retTy rv⌝

theorem OSSL_CRMF_ENCRYPTEDVALUE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_ENCRYPTEDVALUE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_ENCRYPTEDVALUE_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_ENCRYPTEDVALUE_it (OSSL_CRMF_ENCRYPTEDVALUE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_MSGS_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_MSGS_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_MSGS_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_MSGS_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_MSGS_it.retTy rv⌝

theorem OSSL_CRMF_MSGS_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_MSGS_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_MSGS_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_MSGS_it (OSSL_CRMF_MSGS_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_MSG_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_MSG_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_MSG_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_MSG_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_MSG_it.retTy rv⌝

theorem OSSL_CRMF_MSG_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_MSG_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_MSG_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_MSG_it (OSSL_CRMF_MSG_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_OPTIONALVALIDITY_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_OPTIONALVALIDITY_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_OPTIONALVALIDITY_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_OPTIONALVALIDITY_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_OPTIONALVALIDITY_it.retTy rv⌝

theorem OSSL_CRMF_OPTIONALVALIDITY_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_OPTIONALVALIDITY_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_OPTIONALVALIDITY_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_OPTIONALVALIDITY_it (OSSL_CRMF_OPTIONALVALIDITY_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_PBMPARAMETER_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_PBMPARAMETER_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_PBMPARAMETER_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_PBMPARAMETER_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_PBMPARAMETER_it.retTy rv⌝

theorem OSSL_CRMF_PBMPARAMETER_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_PBMPARAMETER_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_PBMPARAMETER_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_PBMPARAMETER_it (OSSL_CRMF_PBMPARAMETER_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_PKIPUBLICATIONINFO_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_PKIPUBLICATIONINFO_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_PKIPUBLICATIONINFO_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_PKIPUBLICATIONINFO_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_PKIPUBLICATIONINFO_it.retTy rv⌝

theorem OSSL_CRMF_PKIPUBLICATIONINFO_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_PKIPUBLICATIONINFO_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_PKIPUBLICATIONINFO_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_PKIPUBLICATIONINFO_it (OSSL_CRMF_PKIPUBLICATIONINFO_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_PKMACVALUE_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_PKMACVALUE_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_PKMACVALUE_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_PKMACVALUE_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_PKMACVALUE_it.retTy rv⌝

theorem OSSL_CRMF_PKMACVALUE_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_PKMACVALUE_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_PKMACVALUE_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_PKMACVALUE_it (OSSL_CRMF_PKMACVALUE_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_POPOPRIVKEY_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_POPOPRIVKEY_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPOPRIVKEY_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPOPRIVKEY_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPOPRIVKEY_it.retTy rv⌝

theorem OSSL_CRMF_POPOPRIVKEY_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_POPOPRIVKEY_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_POPOPRIVKEY_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPOPRIVKEY_it (OSSL_CRMF_POPOPRIVKEY_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it.retTy rv⌝

theorem OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it (OSSL_CRMF_POPOSIGNINGKEYINPUT_AUTHINFO_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_POPOSIGNINGKEYINPUT_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_POPOSIGNINGKEYINPUT_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPOSIGNINGKEYINPUT_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPOSIGNINGKEYINPUT_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPOSIGNINGKEYINPUT_it.retTy rv⌝

theorem OSSL_CRMF_POPOSIGNINGKEYINPUT_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_POPOSIGNINGKEYINPUT_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_POPOSIGNINGKEYINPUT_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPOSIGNINGKEYINPUT_it (OSSL_CRMF_POPOSIGNINGKEYINPUT_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_POPOSIGNINGKEY_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_POPOSIGNINGKEY_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPOSIGNINGKEY_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPOSIGNINGKEY_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPOSIGNINGKEY_it.retTy rv⌝

theorem OSSL_CRMF_POPOSIGNINGKEY_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_POPOSIGNINGKEY_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_POPOSIGNINGKEY_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPOSIGNINGKEY_it (OSSL_CRMF_POPOSIGNINGKEY_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_POPO_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_POPO_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPO_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPO_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPO_it.retTy rv⌝

theorem OSSL_CRMF_POPO_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_POPO_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_POPO_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_POPO_it (OSSL_CRMF_POPO_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_PRIVATEKEYINFO_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_PRIVATEKEYINFO_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_PRIVATEKEYINFO_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_PRIVATEKEYINFO_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_PRIVATEKEYINFO_it.retTy rv⌝

theorem OSSL_CRMF_PRIVATEKEYINFO_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_PRIVATEKEYINFO_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_PRIVATEKEYINFO_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_PRIVATEKEYINFO_it (OSSL_CRMF_PRIVATEKEYINFO_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_SINGLEPUBINFO_it`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OSSL_CRMF_SINGLEPUBINFO_it_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_SINGLEPUBINFO_it.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_SINGLEPUBINFO_it.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_SINGLEPUBINFO_it.retTy rv⌝

theorem OSSL_CRMF_SINGLEPUBINFO_it_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "OSSL_CRMF_SINGLEPUBINFO_it" ++ prog.globalEnv).lookup "local_it" = some (b0, (.const_ (.typedef "ASN1_ITEM" (.structTy "ASN1_ITEM_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_SINGLEPUBINFO_it" OpenSSL.CryptoCrmf.CrmfAsn.sourceTU_fn_OSSL_CRMF_SINGLEPUBINFO_it (OSSL_CRMF_SINGLEPUBINFO_it_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoCrmfCrmfAsn
