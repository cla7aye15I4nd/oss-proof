import OpenSSL.Code.crypto.ocsp.«ocsp_cl.c»
import SepLogic.PCM.AutoSegment

/-!
# `crypto/ocsp/ocsp_cl.c`: bodies proved under an inferred footprint

`OCSP_SINGLERESP_get0_id`, `OCSP_resp_get0_certs`, `OCSP_resp_get0_produced_at`,
`OCSP_resp_get0_respdata`, `OCSP_resp_get0_signature`, `OCSP_resp_get0_tbs_sigalg`,
`ossl_check_OCSP_ONEREQ_sk_type`, `ossl_check_OCSP_ONEREQ_type`,
`ossl_check_const_OCSP_SINGLERESP_sk_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenSSL/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenSSL.Proof.Inferred.CryptoOcspOcspCl

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `OCSP_SINGLERESP_get0_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OCSP_SINGLERESP_get0_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_SINGLERESP_get0_id.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_SINGLERESP_get0_id.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OCSP_CERTID" (.structTy "ocsp_cert_id_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_SINGLERESP_get0_id.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr (.typedef "OCSP_CERTID" (.structTy "ocsp_cert_id_st"))) g.2.2.2

theorem OCSP_SINGLERESP_get0_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ocsp_single_response_st") "certId" = some (0, (.ptr (.typedef "OCSP_CERTID" (.structTy "ocsp_cert_id_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_SINGLERESP_get0_id" OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_SINGLERESP_get0_id (OCSP_SINGLERESP_get0_id_inferred_spec prog.tags) := by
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

/-- `OCSP_resp_get0_certs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OCSP_resp_get0_certs_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_certs.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_certs.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.structTy "stack_st_X509")) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_certs.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.structTy "stack_st_X509")) g.2.2.2

theorem OCSP_resp_get0_certs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ocsp_basic_response_st") "certs" = some (72, (.ptr (.structTy "stack_st_X509")))) :
    PCMBodyValid prog cfg ext n "OCSP_resp_get0_certs" OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_certs (OCSP_resp_get0_certs_inferred_spec prog.tags) := by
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

/-- `OCSP_resp_get0_produced_at`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OCSP_resp_get0_produced_at_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_produced_at.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_produced_at.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "ASN1_GENERALIZEDTIME" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_produced_at.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.typedef "ASN1_GENERALIZEDTIME" (.structTy "asn1_string_st"))) g.2.2.2

theorem OCSP_resp_get0_produced_at_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ocsp_basic_response_st") "tbsResponseData" = some (0, (.typedef "OCSP_RESPDATA" (.structTy "ocsp_response_data_st"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ocsp_response_data_st") "producedAt" = some (24, (.ptr (.typedef "ASN1_GENERALIZEDTIME" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_resp_get0_produced_at" OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_produced_at (OCSP_resp_get0_produced_at_inferred_spec prog.tags) := by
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

/-- `OCSP_resp_get0_respdata`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OCSP_resp_get0_respdata_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_respdata.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_respdata.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_respdata.retTy rv⌝

theorem OCSP_resp_get0_respdata_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ocsp_basic_response_st") "tbsResponseData" = some (0, (.typedef "OCSP_RESPDATA" (.structTy "ocsp_response_data_st")))) :
    PCMBodyValid prog cfg ext n "OCSP_resp_get0_respdata" OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_respdata (OCSP_resp_get0_respdata_inferred_spec prog.tags) := by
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

/-- `OCSP_resp_get0_signature`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def OCSP_resp_get0_signature_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_signature.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_signature.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_signature.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))) g.2.2.2

theorem OCSP_resp_get0_signature_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ocsp_basic_response_st") "signature" = some (64, (.ptr (.typedef "ASN1_BIT_STRING" (.structTy "asn1_string_st"))))) :
    PCMBodyValid prog cfg ext n "OCSP_resp_get0_signature" OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_signature (OCSP_resp_get0_signature_inferred_spec prog.tags) := by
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

/-- `OCSP_resp_get0_tbs_sigalg`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def OCSP_resp_get0_tbs_sigalg_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_tbs_sigalg.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_tbs_sigalg.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_tbs_sigalg.retTy rv⌝

theorem OCSP_resp_get0_tbs_sigalg_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ocsp_basic_response_st") "signatureAlgorithm" = some (48, (.typedef "X509_ALGOR" (.structTy "X509_algor_st")))) :
    PCMBodyValid prog cfg ext n "OCSP_resp_get0_tbs_sigalg" OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_OCSP_resp_get0_tbs_sigalg (OCSP_resp_get0_tbs_sigalg_inferred_spec prog.tags) := by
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

/-- `ossl_check_OCSP_ONEREQ_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OCSP_ONEREQ_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_ossl_check_OCSP_ONEREQ_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_ossl_check_OCSP_ONEREQ_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_ossl_check_OCSP_ONEREQ_sk_type.retTy rv⌝

theorem ossl_check_OCSP_ONEREQ_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OCSP_ONEREQ_sk_type" OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_ossl_check_OCSP_ONEREQ_sk_type (ossl_check_OCSP_ONEREQ_sk_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_OCSP_ONEREQ_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_OCSP_ONEREQ_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_ossl_check_OCSP_ONEREQ_type.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_ossl_check_OCSP_ONEREQ_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_ossl_check_OCSP_ONEREQ_type.retTy rv⌝

theorem ossl_check_OCSP_ONEREQ_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_OCSP_ONEREQ_type" OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_ossl_check_OCSP_ONEREQ_type (ossl_check_OCSP_ONEREQ_type_inferred_spec prog.tags) := by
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

/-- `ossl_check_const_OCSP_SINGLERESP_sk_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ossl_check_const_OCSP_SINGLERESP_sk_type_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_ossl_check_const_OCSP_SINGLERESP_sk_type.params.map (·.ty)
  retTy := OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_ossl_check_const_OCSP_SINGLERESP_sk_type.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_ossl_check_const_OCSP_SINGLERESP_sk_type.retTy rv⌝

theorem ossl_check_const_OCSP_SINGLERESP_sk_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ossl_check_const_OCSP_SINGLERESP_sk_type" OpenSSL.CryptoOcsp.OcspCl.sourceTU_fn_ossl_check_const_OCSP_SINGLERESP_sk_type (ossl_check_const_OCSP_SINGLERESP_sk_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenSSL.Proof.Inferred.CryptoOcspOcspCl
