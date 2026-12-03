import OpenSSL.Code.crypto.ocsp.«ocsp_srv.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ocsp/ocsp_srv.c`: bodies proved under an inferred footprint

`OCSP_id_get0_info`, `OCSP_onereq_get0_id`, `OCSP_request_is_signed`,
`ossl_check_OCSP_SINGLERESP_sk_type`, `ossl_check_OCSP_SINGLERESP_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoOcspOcspSrv

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_id_get0_info`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OCSP_id_get0_info_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_OCSP_id_get0_info.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_OCSP_id_get0_info.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_OCSP_id_get0_info.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.ptr (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st"))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st"))) g.2.2.2.2.2.2.2.2.2.2.2

theorem OCSP_id_get0_info_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ocsp_cert_id_st") "hashAlgorithm" = some (0, (.typedef "X509_ALGOR" (.structTy "X509_algor_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "X509_algor_st") "algorithm" = some (0, (.ptr (.typedef "ASN1_OBJECT" (.structTy "asn1_object_st")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ocsp_cert_id_st") "issuerNameHash" = some (16, (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ocsp_cert_id_st") "issuerKeyHash" = some (40, (.typedef "ASN1_OCTET_STRING" (.structTy "asn1_string_st"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ocsp_cert_id_st") "serialNumber" = some (64, (.typedef "ASN1_INTEGER" (.structTy "asn1_string_st")))) :
    PCMBodyValid prog cfg ext n "OCSP_id_get0_info" OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_OCSP_id_get0_info (OCSP_id_get0_info_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_onereq_get0_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OCSP_onereq_get0_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_OCSP_onereq_get0_id.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_OCSP_onereq_get0_id.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OCSP_CERTID" (.structTy "ocsp_cert_id_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_OCSP_onereq_get0_id.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OCSP_CERTID" (.structTy "ocsp_cert_id_st"))) g.2.2.2

theorem OCSP_onereq_get0_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ocsp_one_request_st") "reqCert" = some (0, (.ptr (.typedef "OCSP_CERTID" (.structTy "ocsp_cert_id_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_onereq_get0_id" OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_OCSP_onereq_get0_id (OCSP_onereq_get0_id_inferred_spec prog.tags) := by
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

/-- `OCSP_request_is_signed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OCSP_request_is_signed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_OCSP_request_is_signed.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_OCSP_request_is_signed.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "OCSP_SIGNATURE" (.structTy "ocsp_signature_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_OCSP_request_is_signed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "OCSP_SIGNATURE" (.structTy "ocsp_signature_st"))) g.2.2.2

theorem OCSP_request_is_signed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ocsp_request_st") "optionalSignature" = some (32, (.ptr (.typedef "OCSP_SIGNATURE" (.structTy "ocsp_signature_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_request_is_signed" OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_OCSP_request_is_signed (OCSP_request_is_signed_inferred_spec prog.tags) := by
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

/-- `ossl_check_OCSP_SINGLERESP_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OCSP_SINGLERESP_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_ossl_check_OCSP_SINGLERESP_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_ossl_check_OCSP_SINGLERESP_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_ossl_check_OCSP_SINGLERESP_sk_type.retTy rv⌝

theorem ossl_check_OCSP_SINGLERESP_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OCSP_SINGLERESP_sk_type" OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_ossl_check_OCSP_SINGLERESP_sk_type (ossl_check_OCSP_SINGLERESP_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OCSP_SINGLERESP_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OCSP_SINGLERESP_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_ossl_check_OCSP_SINGLERESP_type.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_ossl_check_OCSP_SINGLERESP_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_ossl_check_OCSP_SINGLERESP_type.retTy rv⌝

theorem ossl_check_OCSP_SINGLERESP_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OCSP_SINGLERESP_type" OpenSSL.CryptoOcsp.OcspSrv.sourceTU_fn_ossl_check_OCSP_SINGLERESP_type (ossl_check_OCSP_SINGLERESP_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoOcspOcspSrv
