import OpenSSL.Code.crypto.crmf.«crmf_lib.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/crmf/crmf_lib.c`: bodies proved under an inferred footprint

`OSSL_CRMF_CERTID_get0_issuer`, `OSSL_CRMF_CERTID_get0_serialNumber`,
`OSSL_CRMF_CERTTEMPLATE_get0_extensions`, `OSSL_CRMF_CERTTEMPLATE_get0_issuer`,
`OSSL_CRMF_CERTTEMPLATE_get0_publicKey`, `OSSL_CRMF_CERTTEMPLATE_get0_serialNumber`,
`OSSL_CRMF_CERTTEMPLATE_get0_subject`, `ossl_check_X509_EXTENSION_type`,
`ossl_check_const_ASN1_OBJECT_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoCrmfCrmfLib

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_CERTID_get0_issuer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_CRMF_CERTID_get0_issuer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTID_get0_issuer.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTID_get0_issuer.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "GENERAL_NAME" (.structTy "GENERAL_NAME_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st"))) g.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTID_get0_issuer.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.ptr (.typedef "GENERAL_NAME" (.structTy "GENERAL_NAME_st"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st"))) g.2.2.2.2.2.2

theorem OSSL_CRMF_CERTID_get0_issuer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_crmf_certid_st") "issuer" = some (0, (.ptr (.typedef "GENERAL_NAME" (.structTy "GENERAL_NAME_st")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "GENERAL_NAME_st") "type" = some (0, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "GENERAL_NAME_st") "d" = some (8, (.anonUnion [("ptr", (.ptr (.int .i8))), ("otherName", (.ptr (.typedef "OTHERNAME" (.structTy "otherName_st")))), ("rfc822Name", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("dNSName", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("x400Address", (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st")))), ("directoryName", (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st")))), ("ediPartyName", (.ptr (.typedef "EDIPARTYNAME" (.structTy "EDIPartyName_st")))), ("uniformResourceIdentifier", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("iPAddress", (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))), ("registeredID", (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))), ("ip", (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))), ("dirn", (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st")))), ("ia5", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("rid", (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))), ("other", (.ptr (.typedef "ASN1_TYPE" (.structTy "asn1_type_st"))))])))
    (hfl3 : fieldLayout? prog.tags (.anonUnion [("ptr", (.ptr (.int .i8))), ("otherName", (.ptr (.typedef "OTHERNAME" (.structTy "otherName_st")))), ("rfc822Name", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("dNSName", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("x400Address", (.ptr (.typedef "ASN1_STRING" (.structTy "asn1_string_st")))), ("directoryName", (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st")))), ("ediPartyName", (.ptr (.typedef "EDIPARTYNAME" (.structTy "EDIPartyName_st")))), ("uniformResourceIdentifier", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("iPAddress", (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))), ("registeredID", (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))), ("ip", (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st")))), ("dirn", (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st")))), ("ia5", (.ptr (.typedef "ASN1_IA5STRING" (.structTy "asn1_string_st")))), ("rid", (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))), ("other", (.ptr (.typedef "ASN1_TYPE" (.structTy "asn1_type_st"))))]) "directoryName" = some (0, (.ptr (.typedef "X509_NAME" (.structTy "X509_name_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_CERTID_get0_issuer" OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTID_get0_issuer (OSSL_CRMF_CERTID_get0_issuer_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_CERTID_get0_serialNumber`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_CRMF_CERTID_get0_serialNumber_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTID_get0_serialNumber.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTID_get0_serialNumber.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTID_get0_serialNumber.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2

theorem OSSL_CRMF_CERTID_get0_serialNumber_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_crmf_certid_st") "serialNumber" = some (8, (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_CERTID_get0_serialNumber" OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTID_get0_serialNumber (OSSL_CRMF_CERTID_get0_serialNumber_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_CERTTEMPLATE_get0_extensions`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_CRMF_CERTTEMPLATE_get0_extensions_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_extensions.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_extensions.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.structTy "stack_st_X509_EXTENSION")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_extensions.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.structTy "stack_st_X509_EXTENSION")) g.2.2.2

theorem OSSL_CRMF_CERTTEMPLATE_get0_extensions_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_crmf_certtemplate_st") "extensions" = some (72, (.ptr (.structTy "stack_st_X509_EXTENSION")))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_CERTTEMPLATE_get0_extensions" OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_extensions (OSSL_CRMF_CERTTEMPLATE_get0_extensions_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_CERTTEMPLATE_get0_issuer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_CRMF_CERTTEMPLATE_get0_issuer_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_issuer.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_issuer.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_issuer.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))) g.2.2.2

theorem OSSL_CRMF_CERTTEMPLATE_get0_issuer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_crmf_certtemplate_st") "issuer" = some (24, (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_CERTTEMPLATE_get0_issuer" OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_issuer (OSSL_CRMF_CERTTEMPLATE_get0_issuer_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_CERTTEMPLATE_get0_publicKey`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_CRMF_CERTTEMPLATE_get0_publicKey_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_publicKey.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_publicKey.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.typedef "X509_PUBKEY" (.structTy "X509_pubkey_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_publicKey.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.typedef "X509_PUBKEY" (.structTy "X509_pubkey_st"))) g.2.2.2

theorem OSSL_CRMF_CERTTEMPLATE_get0_publicKey_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_crmf_certtemplate_st") "publicKey" = some (48, (.ptr (.typedef "X509_PUBKEY" (.structTy "X509_pubkey_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_CERTTEMPLATE_get0_publicKey" OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_publicKey (OSSL_CRMF_CERTTEMPLATE_get0_publicKey_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_CERTTEMPLATE_get0_serialNumber`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_CRMF_CERTTEMPLATE_get0_serialNumber_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_serialNumber.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_serialNumber.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_serialNumber.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) g.2.2.2

theorem OSSL_CRMF_CERTTEMPLATE_get0_serialNumber_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_crmf_certtemplate_st") "serialNumber" = some (8, (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_CERTTEMPLATE_get0_serialNumber" OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_serialNumber (OSSL_CRMF_CERTTEMPLATE_get0_serialNumber_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OSSL_CRMF_CERTTEMPLATE_get0_subject`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OSSL_CRMF_CERTTEMPLATE_get0_subject_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_subject.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_subject.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_subject.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))) g.2.2.2

theorem OSSL_CRMF_CERTTEMPLATE_get0_subject_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ossl_crmf_certtemplate_st") "subject" = some (40, (.ptr (.const_ (.typedef "X509_NAME" (.structTy "X509_name_st")))))) :
    PCMBodyValid prog cfg ext n "OSSL_CRMF_CERTTEMPLATE_get0_subject" OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_OSSL_CRMF_CERTTEMPLATE_get0_subject (OSSL_CRMF_CERTTEMPLATE_get0_subject_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_X509_EXTENSION_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_X509_EXTENSION_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_ossl_check_X509_EXTENSION_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_ossl_check_X509_EXTENSION_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_ossl_check_X509_EXTENSION_type.retTy rv⌝

theorem ossl_check_X509_EXTENSION_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_X509_EXTENSION_type" OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_ossl_check_X509_EXTENSION_type (ossl_check_X509_EXTENSION_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ossl_check_const_ASN1_OBJECT_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_ASN1_OBJECT_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_ossl_check_const_ASN1_OBJECT_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_ossl_check_const_ASN1_OBJECT_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_ossl_check_const_ASN1_OBJECT_sk_type.retTy rv⌝

theorem ossl_check_const_ASN1_OBJECT_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_ASN1_OBJECT_sk_type" OpenSSL.CryptoCrmf.CrmfLib.sourceTU_fn_ossl_check_const_ASN1_OBJECT_sk_type (ossl_check_const_ASN1_OBJECT_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoCrmfCrmfLib
