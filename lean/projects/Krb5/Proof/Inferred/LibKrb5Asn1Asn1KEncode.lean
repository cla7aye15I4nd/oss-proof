import Krb5.Code.src.lib.krb5.«asn.1».«asn1_k_encode.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/asn.1/asn1_k_encode.c`: bodies proved under an inferred footprint

`aux_loadptr_address_ptr`, `aux_loadptr_auth_data_ptr`, `aux_loadptr_authdata_elt_ptr`,
`aux_loadptr_checksum_ptr`, `aux_loadptr_cred_info_ptr`, `aux_loadptr_etype_info2_entry_ptr`,
`aux_loadptr_etype_info_entry_ptr`, `aux_loadptr_external_principal_identifier_ptr`,
`aux_loadptr_gstring_data_ptr`, `aux_loadptr_int32_ptr`, `aux_loadptr_last_req_ent_ptr`,
`aux_loadptr_last_req_ptr`, `aux_loadptr_oid_data_ptr`, `aux_loadptr_ostring_data_ptr`,
`aux_loadptr_otp_tokeninfo_ptr`, `aux_loadptr_pa_data_ptr`, `aux_loadptr_pachecksum2_ptr`,
`aux_loadptr_pkinit_krb5_principal_name`, `aux_loadptr_princ_plus_realm`,
`aux_loadptr_principal`, `aux_loadptr_ptr_algorithm_identifier`,
`aux_loadptr_ptr_authdata_elt_type`, `aux_loadptr_ptr_encryption_key`,
`aux_loadptr_ptr_fast_armor`, `aux_loadptr_ptr_fast_finished`, `aux_loadptr_ptr_fast_req_padata`,
`aux_loadptr_ptr_kdc_req_body`, `aux_loadptr_ptr_kdf_alg_id`,
`aux_loadptr_ptr_seqof_algorithm_identifier`, `aux_loadptr_ptr_seqof_checksum`,
`aux_loadptr_ptr_seqof_external_principal_identifier`, `aux_loadptr_ptr_seqof_host_addresses`,
`aux_loadptr_ptr_seqof_otp_tokeninfo`, `aux_loadptr_ptr_seqof_pa_data`,
`aux_loadptr_ptr_seqof_princ_plus_realm`, `aux_loadptr_ptr_seqof_spake_factor`,
`aux_loadptr_ptr_seqof_ticket`, `aux_loadptr_ptr_supported_kdfs`,
`aux_loadptr_ptrseqof_cred_info`, `aux_loadptr_realm_of_principal`,
`aux_loadptr_safe_checksum_only_ptr`, `aux_loadptr_saved_safe_body_ptr`,
`aux_loadptr_spake_factor_ptr`, `aux_loadptr_ticket_ptr`, `aux_loadptr_typed_data_ptr`,
`aux_loadptr_utf8_data_ptr`, `aux_loadptr_vmac_ptr`, `aux_loadptr_vmacs_ptr`,
`aux_present_opt_address_ptr`, `aux_present_opt_auth_data_ptr`, `aux_present_opt_checksum_ptr`,
`aux_present_opt_int32`, `aux_present_opt_kerberos_time`, `aux_present_opt_krb5_flags`,
`aux_present_opt_kvno`, `aux_present_opt_ostring_data_ptr`, `aux_present_opt_pachecksum2_ptr`,
`aux_present_opt_principal`, `aux_present_opt_ptr_algorithm_identifier`,
`aux_present_opt_ptr_encryption_key`, `aux_present_opt_ptr_fast_armor`,
`aux_present_opt_ptr_fast_finished`, `aux_present_opt_ptr_kdf_alg_id`,
`aux_present_opt_ptr_seqof_algorithm_identifier`,
`aux_present_opt_ptr_seqof_external_principal_identifier`,
`aux_present_opt_ptr_seqof_host_addresses`, `aux_present_opt_ptr_seqof_pa_data`,
`aux_present_opt_ptr_seqof_princ_plus_realm`, `aux_present_opt_ptr_seqof_ticket`,
`aux_present_opt_ptr_supported_kdfs`, `aux_present_opt_realm_of_principal`,
`aux_present_opt_seqno`, `aux_present_opt_uint`, `aux_present_opt_vmac_ptr`,
`aux_present_opt_vmacs_ptr`, `aux_storeptr_address_ptr`, `aux_storeptr_auth_data_ptr`,
`aux_storeptr_authdata_elt_ptr`, `aux_storeptr_checksum_ptr`, `aux_storeptr_cred_info_ptr`,
`aux_storeptr_etype_info2_entry_ptr`, `aux_storeptr_etype_info_entry_ptr`,
`aux_storeptr_external_principal_identifier_ptr`, `aux_storeptr_gstring_data_ptr`,
`aux_storeptr_int32_ptr`, `aux_storeptr_last_req_ent_ptr`, `aux_storeptr_last_req_ptr`,
`aux_storeptr_oid_data_ptr`, `aux_storeptr_ostring_data_ptr`, `aux_storeptr_otp_tokeninfo_ptr`,
`aux_storeptr_pa_data_ptr`, `aux_storeptr_pachecksum2_ptr`,
`aux_storeptr_pkinit_krb5_principal_name`, `aux_storeptr_princ_plus_realm`,
`aux_storeptr_principal`, `aux_storeptr_ptr_algorithm_identifier`,
`aux_storeptr_ptr_authdata_elt_type`, `aux_storeptr_ptr_encryption_key`,
`aux_storeptr_ptr_fast_armor`, `aux_storeptr_ptr_fast_finished`,
`aux_storeptr_ptr_fast_req_padata`, `aux_storeptr_ptr_kdc_req_body`,
`aux_storeptr_ptr_kdf_alg_id`, `aux_storeptr_ptr_seqof_algorithm_identifier`,
`aux_storeptr_ptr_seqof_checksum`, `aux_storeptr_ptr_seqof_external_principal_identifier`,
`aux_storeptr_ptr_seqof_host_addresses`, `aux_storeptr_ptr_seqof_otp_tokeninfo`,
`aux_storeptr_ptr_seqof_pa_data`, `aux_storeptr_ptr_seqof_princ_plus_realm`,
`aux_storeptr_ptr_seqof_spake_factor`, `aux_storeptr_ptr_seqof_ticket`,
`aux_storeptr_ptr_supported_kdfs`, `aux_storeptr_ptrseqof_cred_info`,
`aux_storeptr_realm_of_principal`, `aux_storeptr_safe_checksum_only_ptr`,
`aux_storeptr_saved_safe_body_ptr`, `aux_storeptr_spake_factor_ptr`, `aux_storeptr_ticket_ptr`,
`aux_storeptr_typed_data_ptr`, `aux_storeptr_utf8_data_ptr`, `aux_storeptr_vmac_ptr`,
`aux_storeptr_vmacs_ptr`, `check_kdc_req_body`, `check_kerberos_time`, `check_krb5_flags`,
`check_lr_type`, `check_seqno`, `init_enc_kdc_rep_start`, `init_int32_minus1`, `init_no_salt`,
`int32_not_minus1`, `is_cred_timestamp_set`, `is_enc_kdc_rep_start_set`, `is_priv_timestamp_set`,
`is_renewable_flag_set`, `is_s4u_principal_present`, `is_safe_timestamp_set`, `is_salt_present`,
`nonempty_data`, `nonempty_enc_data`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5Asn1Asn1KEncode

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_loadptr_address_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_address_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_address_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_address_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_address_ptr" (.ptr (.typedef "aux_type_address" (.typedef "krb5_address" (.structTy "_krb5_address"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_address_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_address_ptr" (.ptr (.typedef "aux_type_address" (.typedef "krb5_address" (.structTy "_krb5_address"))))) g.2.2.2

theorem aux_loadptr_address_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_address_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_address_ptr (aux_loadptr_address_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_auth_data_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_auth_data_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_auth_data_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_auth_data_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_auth_data_ptr" (.ptr (.typedef "aux_type_auth_data" (.typedef "aux_type_authdata_elt_ptr" (.ptr (.typedef "aux_type_authdata_elt" (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_auth_data_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_auth_data_ptr" (.ptr (.typedef "aux_type_auth_data" (.typedef "aux_type_authdata_elt_ptr" (.ptr (.typedef "aux_type_authdata_elt" (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))))))) g.2.2.2

theorem aux_loadptr_auth_data_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_auth_data_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_auth_data_ptr (aux_loadptr_auth_data_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_authdata_elt_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_authdata_elt_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_authdata_elt_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_authdata_elt_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_authdata_elt_ptr" (.ptr (.typedef "aux_type_authdata_elt" (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_authdata_elt_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_authdata_elt_ptr" (.ptr (.typedef "aux_type_authdata_elt" (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))) g.2.2.2

theorem aux_loadptr_authdata_elt_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_authdata_elt_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_authdata_elt_ptr (aux_loadptr_authdata_elt_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_checksum_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_checksum_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_checksum_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_checksum_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_checksum_ptr" (.ptr (.typedef "aux_type_checksum" (.typedef "krb5_checksum" (.structTy "_krb5_checksum"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_checksum_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_checksum_ptr" (.ptr (.typedef "aux_type_checksum" (.typedef "krb5_checksum" (.structTy "_krb5_checksum"))))) g.2.2.2

theorem aux_loadptr_checksum_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_checksum_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_checksum_ptr (aux_loadptr_checksum_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_cred_info_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_cred_info_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_cred_info_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_cred_info_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_cred_info_ptr" (.ptr (.typedef "aux_type_cred_info" (.typedef "krb5_cred_info" (.structTy "_krb5_cred_info"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_cred_info_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_cred_info_ptr" (.ptr (.typedef "aux_type_cred_info" (.typedef "krb5_cred_info" (.structTy "_krb5_cred_info"))))) g.2.2.2

theorem aux_loadptr_cred_info_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_cred_info_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_cred_info_ptr (aux_loadptr_cred_info_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_etype_info2_entry_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_etype_info2_entry_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_etype_info2_entry_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_etype_info2_entry_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_etype_info2_entry_ptr" (.ptr (.typedef "aux_type_etype_info2_entry" (.typedef "krb5_etype_info_entry" (.structTy "_krb5_etype_info_entry"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_etype_info2_entry_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_etype_info2_entry_ptr" (.ptr (.typedef "aux_type_etype_info2_entry" (.typedef "krb5_etype_info_entry" (.structTy "_krb5_etype_info_entry"))))) g.2.2.2

theorem aux_loadptr_etype_info2_entry_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_etype_info2_entry_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_etype_info2_entry_ptr (aux_loadptr_etype_info2_entry_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_etype_info_entry_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_etype_info_entry_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_etype_info_entry_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_etype_info_entry_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_etype_info_entry_ptr" (.ptr (.typedef "aux_type_etype_info_entry" (.typedef "krb5_etype_info_entry" (.structTy "_krb5_etype_info_entry"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_etype_info_entry_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_etype_info_entry_ptr" (.ptr (.typedef "aux_type_etype_info_entry" (.typedef "krb5_etype_info_entry" (.structTy "_krb5_etype_info_entry"))))) g.2.2.2

theorem aux_loadptr_etype_info_entry_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_etype_info_entry_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_etype_info_entry_ptr (aux_loadptr_etype_info_entry_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_external_principal_identifier_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_external_principal_identifier_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_external_principal_identifier_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_external_principal_identifier_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_external_principal_identifier_ptr" (.ptr (.typedef "aux_type_external_principal_identifier" (.typedef "krb5_external_principal_identifier" (.structTy "_krb5_external_principal_identifier"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_external_principal_identifier_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_external_principal_identifier_ptr" (.ptr (.typedef "aux_type_external_principal_identifier" (.typedef "krb5_external_principal_identifier" (.structTy "_krb5_external_principal_identifier"))))) g.2.2.2

theorem aux_loadptr_external_principal_identifier_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_external_principal_identifier_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_external_principal_identifier_ptr (aux_loadptr_external_principal_identifier_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_gstring_data_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_gstring_data_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_gstring_data_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_gstring_data_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_gstring_data_ptr" (.ptr (.typedef "aux_type_gstring_data" (.typedef "krb5_data" (.structTy "_krb5_data"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_gstring_data_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_gstring_data_ptr" (.ptr (.typedef "aux_type_gstring_data" (.typedef "krb5_data" (.structTy "_krb5_data"))))) g.2.2.2

theorem aux_loadptr_gstring_data_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_gstring_data_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_gstring_data_ptr (aux_loadptr_gstring_data_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_int32_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_int32_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_int32_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_int32_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_int32_ptr" (.ptr (.typedef "aux_type_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_int32_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_int32_ptr" (.ptr (.typedef "aux_type_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) g.2.2.2

theorem aux_loadptr_int32_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_int32_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_int32_ptr (aux_loadptr_int32_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_last_req_ent_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_last_req_ent_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_last_req_ent_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_last_req_ent_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_last_req_ent_ptr" (.ptr (.typedef "aux_type_last_req_ent" (.typedef "krb5_last_req_entry" (.structTy "_krb5_last_req_entry"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_last_req_ent_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_last_req_ent_ptr" (.ptr (.typedef "aux_type_last_req_ent" (.typedef "krb5_last_req_entry" (.structTy "_krb5_last_req_entry"))))) g.2.2.2

theorem aux_loadptr_last_req_ent_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_last_req_ent_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_last_req_ent_ptr (aux_loadptr_last_req_ent_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_last_req_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_last_req_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_last_req_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_last_req_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_last_req_ptr" (.ptr (.typedef "aux_type_last_req" (.typedef "aux_type_last_req_ent_ptr" (.ptr (.typedef "aux_type_last_req_ent" (.typedef "krb5_last_req_entry" (.structTy "_krb5_last_req_entry")))))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_last_req_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_last_req_ptr" (.ptr (.typedef "aux_type_last_req" (.typedef "aux_type_last_req_ent_ptr" (.ptr (.typedef "aux_type_last_req_ent" (.typedef "krb5_last_req_entry" (.structTy "_krb5_last_req_entry")))))))) g.2.2.2

theorem aux_loadptr_last_req_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_last_req_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_last_req_ptr (aux_loadptr_last_req_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_oid_data_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_oid_data_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_oid_data_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_oid_data_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_oid_data_ptr" (.ptr (.typedef "aux_type_oid_data" (.typedef "krb5_data" (.structTy "_krb5_data"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_oid_data_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_oid_data_ptr" (.ptr (.typedef "aux_type_oid_data" (.typedef "krb5_data" (.structTy "_krb5_data"))))) g.2.2.2

theorem aux_loadptr_oid_data_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_oid_data_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_oid_data_ptr (aux_loadptr_oid_data_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ostring_data_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ostring_data_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ostring_data_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ostring_data_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ostring_data_ptr" (.ptr (.typedef "aux_type_ostring_data" (.typedef "krb5_data" (.structTy "_krb5_data"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ostring_data_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ostring_data_ptr" (.ptr (.typedef "aux_type_ostring_data" (.typedef "krb5_data" (.structTy "_krb5_data"))))) g.2.2.2

theorem aux_loadptr_ostring_data_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ostring_data_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ostring_data_ptr (aux_loadptr_ostring_data_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_otp_tokeninfo_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_otp_tokeninfo_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_otp_tokeninfo_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_otp_tokeninfo_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_otp_tokeninfo_ptr" (.ptr (.typedef "aux_type_otp_tokeninfo" (.typedef "krb5_otp_tokeninfo" (.structTy "_krb5_otp_tokeninfo"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_otp_tokeninfo_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_otp_tokeninfo_ptr" (.ptr (.typedef "aux_type_otp_tokeninfo" (.typedef "krb5_otp_tokeninfo" (.structTy "_krb5_otp_tokeninfo"))))) g.2.2.2

theorem aux_loadptr_otp_tokeninfo_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_otp_tokeninfo_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_otp_tokeninfo_ptr (aux_loadptr_otp_tokeninfo_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_pa_data_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_pa_data_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_pa_data_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_pa_data_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_pa_data_ptr" (.ptr (.typedef "aux_type_pa_data" (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_pa_data_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_pa_data_ptr" (.ptr (.typedef "aux_type_pa_data" (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))) g.2.2.2

theorem aux_loadptr_pa_data_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_pa_data_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_pa_data_ptr (aux_loadptr_pa_data_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_pachecksum2_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_pachecksum2_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_pachecksum2_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_pachecksum2_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_pachecksum2_ptr" (.ptr (.typedef "aux_type_pachecksum2" (.typedef "krb5_pachecksum2" (.structTy "_krb5_pachecksum2"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_pachecksum2_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_pachecksum2_ptr" (.ptr (.typedef "aux_type_pachecksum2" (.typedef "krb5_pachecksum2" (.structTy "_krb5_pachecksum2"))))) g.2.2.2

theorem aux_loadptr_pachecksum2_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_pachecksum2_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_pachecksum2_ptr (aux_loadptr_pachecksum2_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_pkinit_krb5_principal_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_pkinit_krb5_principal_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_pkinit_krb5_principal_name.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_pkinit_krb5_principal_name.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_pkinit_krb5_principal_name" (.ptr (.typedef "aux_type_pkinit_krb5_principal_name_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_pkinit_krb5_principal_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_pkinit_krb5_principal_name" (.ptr (.typedef "aux_type_pkinit_krb5_principal_name_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))) g.2.2.2

theorem aux_loadptr_pkinit_krb5_principal_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_pkinit_krb5_principal_name" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_pkinit_krb5_principal_name (aux_loadptr_pkinit_krb5_principal_name_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_princ_plus_realm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_princ_plus_realm_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_princ_plus_realm.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_princ_plus_realm.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_princ_plus_realm" (.ptr (.typedef "aux_type_princ_plus_realm_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_princ_plus_realm.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_princ_plus_realm" (.ptr (.typedef "aux_type_princ_plus_realm_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))) g.2.2.2

theorem aux_loadptr_princ_plus_realm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_princ_plus_realm" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_princ_plus_realm (aux_loadptr_princ_plus_realm_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_principal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_principal_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_principal.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_principal.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_principal" (.ptr (.typedef "aux_type_principal_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_principal.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_principal" (.ptr (.typedef "aux_type_principal_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))) g.2.2.2

theorem aux_loadptr_principal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_principal" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_principal (aux_loadptr_principal_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_algorithm_identifier`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_algorithm_identifier_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_algorithm_identifier.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_algorithm_identifier.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_algorithm_identifier" (.ptr (.typedef "aux_type_algorithm_identifier" (.typedef "krb5_algorithm_identifier" (.structTy "_krb5_algorithm_identifier"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_algorithm_identifier.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_algorithm_identifier" (.ptr (.typedef "aux_type_algorithm_identifier" (.typedef "krb5_algorithm_identifier" (.structTy "_krb5_algorithm_identifier"))))) g.2.2.2

theorem aux_loadptr_ptr_algorithm_identifier_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_algorithm_identifier" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_algorithm_identifier (aux_loadptr_ptr_algorithm_identifier_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_authdata_elt_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_authdata_elt_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_authdata_elt_type.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_authdata_elt_type.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_authdata_elt_type" (.ptr (.typedef "aux_type_authdata_elt_type" (.typedef "krb5_authdatatype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_authdata_elt_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_authdata_elt_type" (.ptr (.typedef "aux_type_authdata_elt_type" (.typedef "krb5_authdatatype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))) g.2.2.2

theorem aux_loadptr_ptr_authdata_elt_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_authdata_elt_type" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_authdata_elt_type (aux_loadptr_ptr_authdata_elt_type_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_encryption_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_encryption_key_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_encryption_key.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_encryption_key.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_encryption_key" (.ptr (.typedef "aux_type_encryption_key" (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_encryption_key.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_encryption_key" (.ptr (.typedef "aux_type_encryption_key" (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))) g.2.2.2

theorem aux_loadptr_ptr_encryption_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_encryption_key" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_encryption_key (aux_loadptr_ptr_encryption_key_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_fast_armor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_fast_armor_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_fast_armor.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_fast_armor.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_fast_armor" (.ptr (.typedef "aux_type_fast_armor" (.typedef "krb5_fast_armor" (.structTy "_krb5_fast_armor"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_fast_armor.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_fast_armor" (.ptr (.typedef "aux_type_fast_armor" (.typedef "krb5_fast_armor" (.structTy "_krb5_fast_armor"))))) g.2.2.2

theorem aux_loadptr_ptr_fast_armor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_fast_armor" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_fast_armor (aux_loadptr_ptr_fast_armor_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_fast_finished`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_fast_finished_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_fast_finished.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_fast_finished.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_fast_finished" (.ptr (.typedef "aux_type_fast_finished" (.typedef "krb5_fast_finished" (.structTy "_krb5_fast_finished"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_fast_finished.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_fast_finished" (.ptr (.typedef "aux_type_fast_finished" (.typedef "krb5_fast_finished" (.structTy "_krb5_fast_finished"))))) g.2.2.2

theorem aux_loadptr_ptr_fast_finished_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_fast_finished" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_fast_finished (aux_loadptr_ptr_fast_finished_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_fast_req_padata`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_fast_req_padata_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_fast_req_padata.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_fast_req_padata.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_fast_req_padata" (.ptr (.typedef "aux_type_fast_req_padata" (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_fast_req_padata.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_fast_req_padata" (.ptr (.typedef "aux_type_fast_req_padata" (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req"))))) g.2.2.2

theorem aux_loadptr_ptr_fast_req_padata_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_fast_req_padata" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_fast_req_padata (aux_loadptr_ptr_fast_req_padata_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_kdc_req_body`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_kdc_req_body_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_kdc_req_body.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_kdc_req_body.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_kdc_req_body" (.ptr (.typedef "aux_type_kdc_req_body" (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_kdc_req_body.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_kdc_req_body" (.ptr (.typedef "aux_type_kdc_req_body" (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req"))))) g.2.2.2

theorem aux_loadptr_ptr_kdc_req_body_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_kdc_req_body" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_kdc_req_body (aux_loadptr_ptr_kdc_req_body_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_kdf_alg_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_kdf_alg_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_kdf_alg_id.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_kdf_alg_id.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_kdf_alg_id" (.ptr (.typedef "aux_type_kdf_alg_id" (.typedef "krb5_data" (.structTy "_krb5_data"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_kdf_alg_id.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_kdf_alg_id" (.ptr (.typedef "aux_type_kdf_alg_id" (.typedef "krb5_data" (.structTy "_krb5_data"))))) g.2.2.2

theorem aux_loadptr_ptr_kdf_alg_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_kdf_alg_id" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_kdf_alg_id (aux_loadptr_ptr_kdf_alg_id_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_seqof_algorithm_identifier`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_seqof_algorithm_identifier_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_algorithm_identifier.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_algorithm_identifier.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_algorithm_identifier" (.ptr (.typedef "aux_type_seqof_algorithm_identifier" (.typedef "aux_type_ptr_algorithm_identifier" (.ptr (.typedef "aux_type_algorithm_identifier" (.typedef "krb5_algorithm_identifier" (.structTy "_krb5_algorithm_identifier")))))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_algorithm_identifier.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_algorithm_identifier" (.ptr (.typedef "aux_type_seqof_algorithm_identifier" (.typedef "aux_type_ptr_algorithm_identifier" (.ptr (.typedef "aux_type_algorithm_identifier" (.typedef "krb5_algorithm_identifier" (.structTy "_krb5_algorithm_identifier")))))))) g.2.2.2

theorem aux_loadptr_ptr_seqof_algorithm_identifier_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_seqof_algorithm_identifier" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_algorithm_identifier (aux_loadptr_ptr_seqof_algorithm_identifier_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_seqof_checksum`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_seqof_checksum_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_checksum.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_checksum.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_checksum" (.ptr (.typedef "aux_type_seqof_checksum" (.typedef "aux_type_checksum_ptr" (.ptr (.typedef "aux_type_checksum" (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_checksum.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_checksum" (.ptr (.typedef "aux_type_seqof_checksum" (.typedef "aux_type_checksum_ptr" (.ptr (.typedef "aux_type_checksum" (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))))))) g.2.2.2

theorem aux_loadptr_ptr_seqof_checksum_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_seqof_checksum" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_checksum (aux_loadptr_ptr_seqof_checksum_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_seqof_external_principal_identifier`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_seqof_external_principal_identifier_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_external_principal_identifier.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_external_principal_identifier.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_external_principal_identifier" (.ptr (.typedef "aux_type_seqof_external_principal_identifier" (.typedef "aux_type_external_principal_identifier_ptr" (.ptr (.typedef "aux_type_external_principal_identifier" (.typedef "krb5_external_principal_identifier" (.structTy "_krb5_external_principal_identifier")))))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_external_principal_identifier.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_external_principal_identifier" (.ptr (.typedef "aux_type_seqof_external_principal_identifier" (.typedef "aux_type_external_principal_identifier_ptr" (.ptr (.typedef "aux_type_external_principal_identifier" (.typedef "krb5_external_principal_identifier" (.structTy "_krb5_external_principal_identifier")))))))) g.2.2.2

theorem aux_loadptr_ptr_seqof_external_principal_identifier_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_seqof_external_principal_identifier" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_external_principal_identifier (aux_loadptr_ptr_seqof_external_principal_identifier_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_seqof_host_addresses`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_seqof_host_addresses_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_host_addresses.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_host_addresses.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_host_addresses" (.ptr (.typedef "aux_type_seqof_host_addresses" (.typedef "aux_type_address_ptr" (.ptr (.typedef "aux_type_address" (.typedef "krb5_address" (.structTy "_krb5_address")))))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_host_addresses.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_host_addresses" (.ptr (.typedef "aux_type_seqof_host_addresses" (.typedef "aux_type_address_ptr" (.ptr (.typedef "aux_type_address" (.typedef "krb5_address" (.structTy "_krb5_address")))))))) g.2.2.2

theorem aux_loadptr_ptr_seqof_host_addresses_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_seqof_host_addresses" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_host_addresses (aux_loadptr_ptr_seqof_host_addresses_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_seqof_otp_tokeninfo`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_seqof_otp_tokeninfo_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_otp_tokeninfo.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_otp_tokeninfo.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_otp_tokeninfo" (.ptr (.typedef "aux_type_seqof_otp_tokeninfo" (.typedef "aux_type_otp_tokeninfo_ptr" (.ptr (.typedef "aux_type_otp_tokeninfo" (.typedef "krb5_otp_tokeninfo" (.structTy "_krb5_otp_tokeninfo")))))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_otp_tokeninfo.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_otp_tokeninfo" (.ptr (.typedef "aux_type_seqof_otp_tokeninfo" (.typedef "aux_type_otp_tokeninfo_ptr" (.ptr (.typedef "aux_type_otp_tokeninfo" (.typedef "krb5_otp_tokeninfo" (.structTy "_krb5_otp_tokeninfo")))))))) g.2.2.2

theorem aux_loadptr_ptr_seqof_otp_tokeninfo_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_seqof_otp_tokeninfo" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_otp_tokeninfo (aux_loadptr_ptr_seqof_otp_tokeninfo_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_seqof_pa_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_seqof_pa_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_pa_data.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_pa_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_pa_data" (.ptr (.typedef "aux_type_seqof_pa_data" (.typedef "aux_type_pa_data_ptr" (.ptr (.typedef "aux_type_pa_data" (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_pa_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_pa_data" (.ptr (.typedef "aux_type_seqof_pa_data" (.typedef "aux_type_pa_data_ptr" (.ptr (.typedef "aux_type_pa_data" (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))))))) g.2.2.2

theorem aux_loadptr_ptr_seqof_pa_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_seqof_pa_data" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_pa_data (aux_loadptr_ptr_seqof_pa_data_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_seqof_princ_plus_realm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_seqof_princ_plus_realm_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_princ_plus_realm.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_princ_plus_realm.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_princ_plus_realm" (.ptr (.typedef "aux_type_seqof_princ_plus_realm" (.typedef "aux_type_princ_plus_realm" (.ptr (.typedef "aux_type_princ_plus_realm_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_princ_plus_realm.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_princ_plus_realm" (.ptr (.typedef "aux_type_seqof_princ_plus_realm" (.typedef "aux_type_princ_plus_realm" (.ptr (.typedef "aux_type_princ_plus_realm_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))))) g.2.2.2

theorem aux_loadptr_ptr_seqof_princ_plus_realm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_seqof_princ_plus_realm" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_princ_plus_realm (aux_loadptr_ptr_seqof_princ_plus_realm_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_seqof_spake_factor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_seqof_spake_factor_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_spake_factor.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_spake_factor.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_spake_factor" (.ptr (.typedef "aux_type_seqof_spake_factor" (.typedef "aux_type_spake_factor_ptr" (.ptr (.typedef "aux_type_spake_factor" (.typedef "krb5_spake_factor" (.structTy "krb5_spake_factor_st")))))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_spake_factor.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_spake_factor" (.ptr (.typedef "aux_type_seqof_spake_factor" (.typedef "aux_type_spake_factor_ptr" (.ptr (.typedef "aux_type_spake_factor" (.typedef "krb5_spake_factor" (.structTy "krb5_spake_factor_st")))))))) g.2.2.2

theorem aux_loadptr_ptr_seqof_spake_factor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_seqof_spake_factor" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_spake_factor (aux_loadptr_ptr_seqof_spake_factor_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_seqof_ticket`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_seqof_ticket_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_ticket.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_ticket.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_ticket" (.ptr (.typedef "aux_type_seqof_ticket" (.typedef "aux_type_ticket_ptr" (.ptr (.typedef "aux_type_ticket" (.typedef "aux_type_untagged_ticket" (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_ticket.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_ticket" (.ptr (.typedef "aux_type_seqof_ticket" (.typedef "aux_type_ticket_ptr" (.ptr (.typedef "aux_type_ticket" (.typedef "aux_type_untagged_ticket" (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))))))) g.2.2.2

theorem aux_loadptr_ptr_seqof_ticket_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_seqof_ticket" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_seqof_ticket (aux_loadptr_ptr_seqof_ticket_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptr_supported_kdfs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptr_supported_kdfs_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_supported_kdfs.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_supported_kdfs.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_supported_kdfs" (.ptr (.typedef "aux_type_supported_kdfs" (.typedef "aux_type_ptr_kdf_alg_id" (.ptr (.typedef "aux_type_kdf_alg_id" (.typedef "krb5_data" (.structTy "_krb5_data")))))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_supported_kdfs.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_supported_kdfs" (.ptr (.typedef "aux_type_supported_kdfs" (.typedef "aux_type_ptr_kdf_alg_id" (.ptr (.typedef "aux_type_kdf_alg_id" (.typedef "krb5_data" (.structTy "_krb5_data")))))))) g.2.2.2

theorem aux_loadptr_ptr_supported_kdfs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptr_supported_kdfs" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptr_supported_kdfs (aux_loadptr_ptr_supported_kdfs_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ptrseqof_cred_info`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ptrseqof_cred_info_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptrseqof_cred_info.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptrseqof_cred_info.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptrseqof_cred_info" (.ptr (.typedef "aux_type_seqof_cred_info" (.typedef "aux_type_cred_info_ptr" (.ptr (.typedef "aux_type_cred_info" (.typedef "krb5_cred_info" (.structTy "_krb5_cred_info")))))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptrseqof_cred_info.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptrseqof_cred_info" (.ptr (.typedef "aux_type_seqof_cred_info" (.typedef "aux_type_cred_info_ptr" (.ptr (.typedef "aux_type_cred_info" (.typedef "krb5_cred_info" (.structTy "_krb5_cred_info")))))))) g.2.2.2

theorem aux_loadptr_ptrseqof_cred_info_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ptrseqof_cred_info" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ptrseqof_cred_info (aux_loadptr_ptrseqof_cred_info_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_realm_of_principal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_realm_of_principal_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_realm_of_principal.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_realm_of_principal.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_realm_of_principal" (.ptr (.typedef "aux_type_realm_of_principal_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_realm_of_principal.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_realm_of_principal" (.ptr (.typedef "aux_type_realm_of_principal_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))) g.2.2.2

theorem aux_loadptr_realm_of_principal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_realm_of_principal" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_realm_of_principal (aux_loadptr_realm_of_principal_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_safe_checksum_only_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_safe_checksum_only_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_safe_checksum_only_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_safe_checksum_only_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_safe_checksum_only_ptr" (.ptr (.typedef "aux_type_safe_checksum_only" (.typedef "krb5_safe" (.structTy "_krb5_safe"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_safe_checksum_only_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_safe_checksum_only_ptr" (.ptr (.typedef "aux_type_safe_checksum_only" (.typedef "krb5_safe" (.structTy "_krb5_safe"))))) g.2.2.2

theorem aux_loadptr_safe_checksum_only_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_safe_checksum_only_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_safe_checksum_only_ptr (aux_loadptr_safe_checksum_only_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_saved_safe_body_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_saved_safe_body_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_saved_safe_body_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_saved_safe_body_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_saved_safe_body_ptr" (.ptr (.typedef "aux_type_der_data" (.typedef "krb5_data" (.structTy "_krb5_data"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_saved_safe_body_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_saved_safe_body_ptr" (.ptr (.typedef "aux_type_der_data" (.typedef "krb5_data" (.structTy "_krb5_data"))))) g.2.2.2

theorem aux_loadptr_saved_safe_body_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_saved_safe_body_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_saved_safe_body_ptr (aux_loadptr_saved_safe_body_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_spake_factor_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_spake_factor_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_spake_factor_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_spake_factor_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_spake_factor_ptr" (.ptr (.typedef "aux_type_spake_factor" (.typedef "krb5_spake_factor" (.structTy "krb5_spake_factor_st"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_spake_factor_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_spake_factor_ptr" (.ptr (.typedef "aux_type_spake_factor" (.typedef "krb5_spake_factor" (.structTy "krb5_spake_factor_st"))))) g.2.2.2

theorem aux_loadptr_spake_factor_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_spake_factor_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_spake_factor_ptr (aux_loadptr_spake_factor_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_ticket_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_ticket_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ticket_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ticket_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ticket_ptr" (.ptr (.typedef "aux_type_ticket" (.typedef "aux_type_untagged_ticket" (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ticket_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ticket_ptr" (.ptr (.typedef "aux_type_ticket" (.typedef "aux_type_untagged_ticket" (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))))) g.2.2.2

theorem aux_loadptr_ticket_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_ticket_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_ticket_ptr (aux_loadptr_ticket_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_typed_data_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_typed_data_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_typed_data_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_typed_data_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_typed_data_ptr" (.ptr (.typedef "aux_type_typed_data" (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_typed_data_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_typed_data_ptr" (.ptr (.typedef "aux_type_typed_data" (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))) g.2.2.2

theorem aux_loadptr_typed_data_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_typed_data_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_typed_data_ptr (aux_loadptr_typed_data_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_utf8_data_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_utf8_data_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_utf8_data_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_utf8_data_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_utf8_data_ptr" (.ptr (.typedef "aux_type_utf8_data" (.typedef "krb5_data" (.structTy "_krb5_data"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_utf8_data_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_utf8_data_ptr" (.ptr (.typedef "aux_type_utf8_data" (.typedef "krb5_data" (.structTy "_krb5_data"))))) g.2.2.2

theorem aux_loadptr_utf8_data_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_utf8_data_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_utf8_data_ptr (aux_loadptr_utf8_data_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_vmac_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_vmac_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_vmac_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_vmac_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_vmac_ptr" (.ptr (.typedef "aux_type_vmac" (.typedef "krb5_verifier_mac" (.structTy "_krb5_verifier_mac"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_vmac_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_vmac_ptr" (.ptr (.typedef "aux_type_vmac" (.typedef "krb5_verifier_mac" (.structTy "_krb5_verifier_mac"))))) g.2.2.2

theorem aux_loadptr_vmac_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_vmac_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_vmac_ptr (aux_loadptr_vmac_ptr_inferred_spec prog.tags) := by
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

/-- `aux_loadptr_vmacs_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_loadptr_vmacs_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_vmacs_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_vmacs_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_vmacs_ptr" (.ptr (.typedef "aux_type_vmacs" (.typedef "aux_type_vmac_ptr" (.ptr (.typedef "aux_type_vmac" (.typedef "krb5_verifier_mac" (.structTy "_krb5_verifier_mac")))))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_vmacs_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_vmacs_ptr" (.ptr (.typedef "aux_type_vmacs" (.typedef "aux_type_vmac_ptr" (.ptr (.typedef "aux_type_vmac" (.typedef "krb5_verifier_mac" (.structTy "_krb5_verifier_mac")))))))) g.2.2.2

theorem aux_loadptr_vmacs_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_loadptr_vmacs_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_loadptr_vmacs_ptr (aux_loadptr_vmacs_ptr_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_address_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_address_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_address_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_address_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_address_ptr" (.ptr (.typedef "aux_type_address" (.typedef "krb5_address" (.structTy "_krb5_address"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_address_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_address_ptr" (.ptr (.typedef "aux_type_address" (.typedef "krb5_address" (.structTy "_krb5_address"))))) g.2.2.2

theorem aux_present_opt_address_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_address_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_address_ptr (aux_present_opt_address_ptr_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_auth_data_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_auth_data_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_auth_data_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_auth_data_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "aux_type_auth_data_ptr" (.ptr (.typedef "aux_type_auth_data" (.typedef "aux_type_authdata_elt_ptr" (.ptr (.typedef "aux_type_authdata_elt" (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))))))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "aux_type_auth_data" (.typedef "aux_type_authdata_elt_ptr" (.ptr (.typedef "aux_type_authdata_elt" (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_auth_data_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "aux_type_auth_data_ptr" (.ptr (.typedef "aux_type_auth_data" (.typedef "aux_type_authdata_elt_ptr" (.ptr (.typedef "aux_type_authdata_elt" (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))))))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "aux_type_auth_data" (.typedef "aux_type_authdata_elt_ptr" (.ptr (.typedef "aux_type_authdata_elt" (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))))) g.2.2.2.2.2

theorem aux_present_opt_auth_data_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_auth_data_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_auth_data_ptr (aux_present_opt_auth_data_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_present_opt_checksum_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_checksum_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_checksum_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_checksum_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_checksum_ptr" (.ptr (.typedef "aux_type_checksum" (.typedef "krb5_checksum" (.structTy "_krb5_checksum"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_checksum_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_checksum_ptr" (.ptr (.typedef "aux_type_checksum" (.typedef "krb5_checksum" (.structTy "_krb5_checksum"))))) g.2.2.2

theorem aux_present_opt_checksum_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_checksum_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_checksum_ptr (aux_present_opt_checksum_ptr_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_int32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_int32_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_int32.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_int32.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_int32.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2)

theorem aux_present_opt_int32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_int32" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_int32 (aux_present_opt_int32_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_kerberos_time`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_kerberos_time_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_kerberos_time.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_kerberos_time.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_kerberos_time" (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_kerberos_time.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_kerberos_time" (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) (.int .i32 g.2.2.2)

theorem aux_present_opt_kerberos_time_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_kerberos_time" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_kerberos_time (aux_present_opt_kerberos_time_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_krb5_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_krb5_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_krb5_flags.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_krb5_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_krb5_flags" (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_krb5_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_krb5_flags" (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) (.int .i32 g.2.2.2)

theorem aux_present_opt_krb5_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_krb5_flags" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_krb5_flags (aux_present_opt_krb5_flags_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_kvno`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_kvno_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_kvno.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_kvno.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_kvno" (.typedef "krb5_kvno" (.int .u32))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_kvno.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_kvno" (.typedef "krb5_kvno" (.int .u32))) (.int .u32 g.2.2.2)

theorem aux_present_opt_kvno_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_kvno" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_kvno (aux_present_opt_kvno_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_ostring_data_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_ostring_data_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ostring_data_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ostring_data_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ostring_data_ptr" (.ptr (.typedef "aux_type_ostring_data" (.typedef "krb5_data" (.structTy "_krb5_data"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ostring_data_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ostring_data_ptr" (.ptr (.typedef "aux_type_ostring_data" (.typedef "krb5_data" (.structTy "_krb5_data"))))) g.2.2.2

theorem aux_present_opt_ostring_data_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_ostring_data_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ostring_data_ptr (aux_present_opt_ostring_data_ptr_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_pachecksum2_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_pachecksum2_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_pachecksum2_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_pachecksum2_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_pachecksum2_ptr" (.ptr (.typedef "aux_type_pachecksum2" (.typedef "krb5_pachecksum2" (.structTy "_krb5_pachecksum2"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_pachecksum2_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_pachecksum2_ptr" (.ptr (.typedef "aux_type_pachecksum2" (.typedef "krb5_pachecksum2" (.structTy "_krb5_pachecksum2"))))) g.2.2.2

theorem aux_present_opt_pachecksum2_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_pachecksum2_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_pachecksum2_ptr (aux_present_opt_pachecksum2_ptr_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_principal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_principal_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_principal.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_principal.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_principal" (.ptr (.typedef "aux_type_principal_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_principal.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_principal" (.ptr (.typedef "aux_type_principal_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))) g.2.2.2

theorem aux_present_opt_principal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_principal" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_principal (aux_present_opt_principal_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_ptr_algorithm_identifier`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_ptr_algorithm_identifier_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_algorithm_identifier.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_algorithm_identifier.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_algorithm_identifier" (.ptr (.typedef "aux_type_algorithm_identifier" (.typedef "krb5_algorithm_identifier" (.structTy "_krb5_algorithm_identifier"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_algorithm_identifier.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_algorithm_identifier" (.ptr (.typedef "aux_type_algorithm_identifier" (.typedef "krb5_algorithm_identifier" (.structTy "_krb5_algorithm_identifier"))))) g.2.2.2

theorem aux_present_opt_ptr_algorithm_identifier_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_ptr_algorithm_identifier" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_algorithm_identifier (aux_present_opt_ptr_algorithm_identifier_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_ptr_encryption_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_ptr_encryption_key_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_encryption_key.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_encryption_key.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_encryption_key" (.ptr (.typedef "aux_type_encryption_key" (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_encryption_key.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_encryption_key" (.ptr (.typedef "aux_type_encryption_key" (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))) g.2.2.2

theorem aux_present_opt_ptr_encryption_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_ptr_encryption_key" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_encryption_key (aux_present_opt_ptr_encryption_key_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_ptr_fast_armor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_ptr_fast_armor_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_fast_armor.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_fast_armor.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_fast_armor" (.ptr (.typedef "aux_type_fast_armor" (.typedef "krb5_fast_armor" (.structTy "_krb5_fast_armor"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_fast_armor.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_fast_armor" (.ptr (.typedef "aux_type_fast_armor" (.typedef "krb5_fast_armor" (.structTy "_krb5_fast_armor"))))) g.2.2.2

theorem aux_present_opt_ptr_fast_armor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_ptr_fast_armor" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_fast_armor (aux_present_opt_ptr_fast_armor_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_ptr_fast_finished`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_ptr_fast_finished_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_fast_finished.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_fast_finished.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_fast_finished" (.ptr (.typedef "aux_type_fast_finished" (.typedef "krb5_fast_finished" (.structTy "_krb5_fast_finished"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_fast_finished.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_fast_finished" (.ptr (.typedef "aux_type_fast_finished" (.typedef "krb5_fast_finished" (.structTy "_krb5_fast_finished"))))) g.2.2.2

theorem aux_present_opt_ptr_fast_finished_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_ptr_fast_finished" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_fast_finished (aux_present_opt_ptr_fast_finished_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_ptr_kdf_alg_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_ptr_kdf_alg_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_kdf_alg_id.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_kdf_alg_id.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_kdf_alg_id" (.ptr (.typedef "aux_type_kdf_alg_id" (.typedef "krb5_data" (.structTy "_krb5_data"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_kdf_alg_id.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_kdf_alg_id" (.ptr (.typedef "aux_type_kdf_alg_id" (.typedef "krb5_data" (.structTy "_krb5_data"))))) g.2.2.2

theorem aux_present_opt_ptr_kdf_alg_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_ptr_kdf_alg_id" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_kdf_alg_id (aux_present_opt_ptr_kdf_alg_id_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_ptr_seqof_algorithm_identifier`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_ptr_seqof_algorithm_identifier_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_algorithm_identifier.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_algorithm_identifier.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "aux_type_ptr_seqof_algorithm_identifier" (.ptr (.typedef "aux_type_seqof_algorithm_identifier" (.typedef "aux_type_ptr_algorithm_identifier" (.ptr (.typedef "aux_type_algorithm_identifier" (.typedef "krb5_algorithm_identifier" (.structTy "_krb5_algorithm_identifier"))))))))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "aux_type_seqof_algorithm_identifier" (.typedef "aux_type_ptr_algorithm_identifier" (.ptr (.typedef "aux_type_algorithm_identifier" (.typedef "krb5_algorithm_identifier" (.structTy "_krb5_algorithm_identifier")))))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_algorithm_identifier.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "aux_type_ptr_seqof_algorithm_identifier" (.ptr (.typedef "aux_type_seqof_algorithm_identifier" (.typedef "aux_type_ptr_algorithm_identifier" (.ptr (.typedef "aux_type_algorithm_identifier" (.typedef "krb5_algorithm_identifier" (.structTy "_krb5_algorithm_identifier"))))))))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "aux_type_seqof_algorithm_identifier" (.typedef "aux_type_ptr_algorithm_identifier" (.ptr (.typedef "aux_type_algorithm_identifier" (.typedef "krb5_algorithm_identifier" (.structTy "_krb5_algorithm_identifier")))))) g.2.2.2.2.2

theorem aux_present_opt_ptr_seqof_algorithm_identifier_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_ptr_seqof_algorithm_identifier" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_algorithm_identifier (aux_present_opt_ptr_seqof_algorithm_identifier_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_present_opt_ptr_seqof_external_principal_identifier`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_ptr_seqof_external_principal_identifier_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_external_principal_identifier.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_external_principal_identifier.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_external_principal_identifier" (.ptr (.typedef "aux_type_seqof_external_principal_identifier" (.typedef "aux_type_external_principal_identifier_ptr" (.ptr (.typedef "aux_type_external_principal_identifier" (.typedef "krb5_external_principal_identifier" (.structTy "_krb5_external_principal_identifier")))))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_external_principal_identifier.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_seqof_external_principal_identifier" (.ptr (.typedef "aux_type_seqof_external_principal_identifier" (.typedef "aux_type_external_principal_identifier_ptr" (.ptr (.typedef "aux_type_external_principal_identifier" (.typedef "krb5_external_principal_identifier" (.structTy "_krb5_external_principal_identifier")))))))) g.2.2.2

theorem aux_present_opt_ptr_seqof_external_principal_identifier_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_ptr_seqof_external_principal_identifier" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_external_principal_identifier (aux_present_opt_ptr_seqof_external_principal_identifier_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_ptr_seqof_host_addresses`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_ptr_seqof_host_addresses_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_host_addresses.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_host_addresses.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "aux_type_ptr_seqof_host_addresses" (.ptr (.typedef "aux_type_seqof_host_addresses" (.typedef "aux_type_address_ptr" (.ptr (.typedef "aux_type_address" (.typedef "krb5_address" (.structTy "_krb5_address"))))))))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "aux_type_seqof_host_addresses" (.typedef "aux_type_address_ptr" (.ptr (.typedef "aux_type_address" (.typedef "krb5_address" (.structTy "_krb5_address")))))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_host_addresses.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "aux_type_ptr_seqof_host_addresses" (.ptr (.typedef "aux_type_seqof_host_addresses" (.typedef "aux_type_address_ptr" (.ptr (.typedef "aux_type_address" (.typedef "krb5_address" (.structTy "_krb5_address"))))))))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "aux_type_seqof_host_addresses" (.typedef "aux_type_address_ptr" (.ptr (.typedef "aux_type_address" (.typedef "krb5_address" (.structTy "_krb5_address")))))) g.2.2.2.2.2

theorem aux_present_opt_ptr_seqof_host_addresses_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_ptr_seqof_host_addresses" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_host_addresses (aux_present_opt_ptr_seqof_host_addresses_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_present_opt_ptr_seqof_pa_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_ptr_seqof_pa_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_pa_data.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_pa_data.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "aux_type_ptr_seqof_pa_data" (.ptr (.typedef "aux_type_seqof_pa_data" (.typedef "aux_type_pa_data_ptr" (.ptr (.typedef "aux_type_pa_data" (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))))))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "aux_type_seqof_pa_data" (.typedef "aux_type_pa_data_ptr" (.ptr (.typedef "aux_type_pa_data" (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_pa_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "aux_type_ptr_seqof_pa_data" (.ptr (.typedef "aux_type_seqof_pa_data" (.typedef "aux_type_pa_data_ptr" (.ptr (.typedef "aux_type_pa_data" (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))))))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "aux_type_seqof_pa_data" (.typedef "aux_type_pa_data_ptr" (.ptr (.typedef "aux_type_pa_data" (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))))) g.2.2.2.2.2

theorem aux_present_opt_ptr_seqof_pa_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_ptr_seqof_pa_data" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_pa_data (aux_present_opt_ptr_seqof_pa_data_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_present_opt_ptr_seqof_princ_plus_realm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_ptr_seqof_princ_plus_realm_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_princ_plus_realm.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_princ_plus_realm.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "aux_type_ptr_seqof_princ_plus_realm" (.ptr (.typedef "aux_type_seqof_princ_plus_realm" (.typedef "aux_type_princ_plus_realm" (.ptr (.typedef "aux_type_princ_plus_realm_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "aux_type_seqof_princ_plus_realm" (.typedef "aux_type_princ_plus_realm" (.ptr (.typedef "aux_type_princ_plus_realm_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_princ_plus_realm.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "aux_type_ptr_seqof_princ_plus_realm" (.ptr (.typedef "aux_type_seqof_princ_plus_realm" (.typedef "aux_type_princ_plus_realm" (.ptr (.typedef "aux_type_princ_plus_realm_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "aux_type_seqof_princ_plus_realm" (.typedef "aux_type_princ_plus_realm" (.ptr (.typedef "aux_type_princ_plus_realm_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))) g.2.2.2.2.2

theorem aux_present_opt_ptr_seqof_princ_plus_realm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_ptr_seqof_princ_plus_realm" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_princ_plus_realm (aux_present_opt_ptr_seqof_princ_plus_realm_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_present_opt_ptr_seqof_ticket`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_ptr_seqof_ticket_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_ticket.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_ticket.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "aux_type_ptr_seqof_ticket" (.ptr (.typedef "aux_type_seqof_ticket" (.typedef "aux_type_ticket_ptr" (.ptr (.typedef "aux_type_ticket" (.typedef "aux_type_untagged_ticket" (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))))))))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "aux_type_seqof_ticket" (.typedef "aux_type_ticket_ptr" (.ptr (.typedef "aux_type_ticket" (.typedef "aux_type_untagged_ticket" (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_ticket.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "aux_type_ptr_seqof_ticket" (.ptr (.typedef "aux_type_seqof_ticket" (.typedef "aux_type_ticket_ptr" (.ptr (.typedef "aux_type_ticket" (.typedef "aux_type_untagged_ticket" (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))))))))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "aux_type_seqof_ticket" (.typedef "aux_type_ticket_ptr" (.ptr (.typedef "aux_type_ticket" (.typedef "aux_type_untagged_ticket" (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))))) g.2.2.2.2.2

theorem aux_present_opt_ptr_seqof_ticket_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_ptr_seqof_ticket" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_seqof_ticket (aux_present_opt_ptr_seqof_ticket_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_present_opt_ptr_supported_kdfs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_ptr_supported_kdfs_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_supported_kdfs.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_supported_kdfs.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_supported_kdfs" (.ptr (.typedef "aux_type_supported_kdfs" (.typedef "aux_type_ptr_kdf_alg_id" (.ptr (.typedef "aux_type_kdf_alg_id" (.typedef "krb5_data" (.structTy "_krb5_data")))))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_supported_kdfs.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_ptr_supported_kdfs" (.ptr (.typedef "aux_type_supported_kdfs" (.typedef "aux_type_ptr_kdf_alg_id" (.ptr (.typedef "aux_type_kdf_alg_id" (.typedef "krb5_data" (.structTy "_krb5_data")))))))) g.2.2.2

theorem aux_present_opt_ptr_supported_kdfs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_ptr_supported_kdfs" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_ptr_supported_kdfs (aux_present_opt_ptr_supported_kdfs_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_realm_of_principal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_realm_of_principal_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_realm_of_principal.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_realm_of_principal.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_realm_of_principal" (.ptr (.typedef "aux_type_realm_of_principal_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_realm_of_principal.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_realm_of_principal" (.ptr (.typedef "aux_type_realm_of_principal_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))) g.2.2.2

theorem aux_present_opt_realm_of_principal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_realm_of_principal" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_realm_of_principal (aux_present_opt_realm_of_principal_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_seqno`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_seqno_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_seqno.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_seqno.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_seqno" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_seqno.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_seqno" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2)

theorem aux_present_opt_seqno_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_seqno" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_seqno (aux_present_opt_seqno_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_uint`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_uint_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_uint.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_uint.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_uint" (.int .u32)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_uint.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_uint" (.int .u32)) (.int .u32 g.2.2.2)

theorem aux_present_opt_uint_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_uint" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_uint (aux_present_opt_uint_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_vmac_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_vmac_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_vmac_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_vmac_ptr.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_vmac_ptr" (.ptr (.typedef "aux_type_vmac" (.typedef "krb5_verifier_mac" (.structTy "_krb5_verifier_mac"))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_vmac_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "aux_type_vmac_ptr" (.ptr (.typedef "aux_type_vmac" (.typedef "krb5_verifier_mac" (.structTy "_krb5_verifier_mac"))))) g.2.2.2

theorem aux_present_opt_vmac_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_vmac_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_vmac_ptr (aux_present_opt_vmac_ptr_inferred_spec prog.tags) := by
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

/-- `aux_present_opt_vmacs_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_present_opt_vmacs_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_vmacs_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_vmacs_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "aux_type_vmacs_ptr" (.ptr (.typedef "aux_type_vmacs" (.typedef "aux_type_vmac_ptr" (.ptr (.typedef "aux_type_vmac" (.typedef "krb5_verifier_mac" (.structTy "_krb5_verifier_mac"))))))))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "aux_type_vmacs" (.typedef "aux_type_vmac_ptr" (.ptr (.typedef "aux_type_vmac" (.typedef "krb5_verifier_mac" (.structTy "_krb5_verifier_mac")))))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_vmacs_ptr.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.const_ (.typedef "aux_type_vmacs_ptr" (.ptr (.typedef "aux_type_vmacs" (.typedef "aux_type_vmac_ptr" (.ptr (.typedef "aux_type_vmac" (.typedef "krb5_verifier_mac" (.structTy "_krb5_verifier_mac"))))))))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "aux_type_vmacs" (.typedef "aux_type_vmac_ptr" (.ptr (.typedef "aux_type_vmac" (.typedef "krb5_verifier_mac" (.structTy "_krb5_verifier_mac")))))) g.2.2.2.2.2

theorem aux_present_opt_vmacs_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_present_opt_vmacs_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_present_opt_vmacs_ptr (aux_present_opt_vmacs_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_address_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_address_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_address_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_address_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_address_ptr" (.ptr (.typedef "aux_type_address" (.typedef "krb5_address" (.structTy "_krb5_address")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_address_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_address_ptr" (.ptr (.typedef "aux_type_address" (.typedef "krb5_address" (.structTy "_krb5_address")))))

theorem aux_storeptr_address_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_address_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_address_ptr (aux_storeptr_address_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_auth_data_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_auth_data_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_auth_data_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_auth_data_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_auth_data_ptr" (.ptr (.typedef "aux_type_auth_data" (.typedef "aux_type_authdata_elt_ptr" (.ptr (.typedef "aux_type_authdata_elt" (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_auth_data_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_auth_data_ptr" (.ptr (.typedef "aux_type_auth_data" (.typedef "aux_type_authdata_elt_ptr" (.ptr (.typedef "aux_type_authdata_elt" (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))))))

theorem aux_storeptr_auth_data_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_auth_data_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_auth_data_ptr (aux_storeptr_auth_data_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_authdata_elt_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_authdata_elt_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_authdata_elt_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_authdata_elt_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_authdata_elt_ptr" (.ptr (.typedef "aux_type_authdata_elt" (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_authdata_elt_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_authdata_elt_ptr" (.ptr (.typedef "aux_type_authdata_elt" (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))))

theorem aux_storeptr_authdata_elt_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_authdata_elt_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_authdata_elt_ptr (aux_storeptr_authdata_elt_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_checksum_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_checksum_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_checksum_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_checksum_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_checksum_ptr" (.ptr (.typedef "aux_type_checksum" (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_checksum_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_checksum_ptr" (.ptr (.typedef "aux_type_checksum" (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))))

theorem aux_storeptr_checksum_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_checksum_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_checksum_ptr (aux_storeptr_checksum_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_cred_info_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_cred_info_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_cred_info_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_cred_info_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_cred_info_ptr" (.ptr (.typedef "aux_type_cred_info" (.typedef "krb5_cred_info" (.structTy "_krb5_cred_info")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_cred_info_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_cred_info_ptr" (.ptr (.typedef "aux_type_cred_info" (.typedef "krb5_cred_info" (.structTy "_krb5_cred_info")))))

theorem aux_storeptr_cred_info_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_cred_info_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_cred_info_ptr (aux_storeptr_cred_info_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_etype_info2_entry_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_etype_info2_entry_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_etype_info2_entry_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_etype_info2_entry_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_etype_info2_entry_ptr" (.ptr (.typedef "aux_type_etype_info2_entry" (.typedef "krb5_etype_info_entry" (.structTy "_krb5_etype_info_entry")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_etype_info2_entry_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_etype_info2_entry_ptr" (.ptr (.typedef "aux_type_etype_info2_entry" (.typedef "krb5_etype_info_entry" (.structTy "_krb5_etype_info_entry")))))

theorem aux_storeptr_etype_info2_entry_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_etype_info2_entry_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_etype_info2_entry_ptr (aux_storeptr_etype_info2_entry_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_etype_info_entry_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_etype_info_entry_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_etype_info_entry_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_etype_info_entry_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_etype_info_entry_ptr" (.ptr (.typedef "aux_type_etype_info_entry" (.typedef "krb5_etype_info_entry" (.structTy "_krb5_etype_info_entry")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_etype_info_entry_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_etype_info_entry_ptr" (.ptr (.typedef "aux_type_etype_info_entry" (.typedef "krb5_etype_info_entry" (.structTy "_krb5_etype_info_entry")))))

theorem aux_storeptr_etype_info_entry_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_etype_info_entry_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_etype_info_entry_ptr (aux_storeptr_etype_info_entry_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_external_principal_identifier_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_external_principal_identifier_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_external_principal_identifier_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_external_principal_identifier_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_external_principal_identifier_ptr" (.ptr (.typedef "aux_type_external_principal_identifier" (.typedef "krb5_external_principal_identifier" (.structTy "_krb5_external_principal_identifier")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_external_principal_identifier_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_external_principal_identifier_ptr" (.ptr (.typedef "aux_type_external_principal_identifier" (.typedef "krb5_external_principal_identifier" (.structTy "_krb5_external_principal_identifier")))))

theorem aux_storeptr_external_principal_identifier_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_external_principal_identifier_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_external_principal_identifier_ptr (aux_storeptr_external_principal_identifier_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_gstring_data_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_gstring_data_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_gstring_data_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_gstring_data_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_gstring_data_ptr" (.ptr (.typedef "aux_type_gstring_data" (.typedef "krb5_data" (.structTy "_krb5_data")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_gstring_data_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_gstring_data_ptr" (.ptr (.typedef "aux_type_gstring_data" (.typedef "krb5_data" (.structTy "_krb5_data")))))

theorem aux_storeptr_gstring_data_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_gstring_data_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_gstring_data_ptr (aux_storeptr_gstring_data_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_int32_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_int32_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_int32_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_int32_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_int32_ptr" (.ptr (.typedef "aux_type_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_int32_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_int32_ptr" (.ptr (.typedef "aux_type_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))

theorem aux_storeptr_int32_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_int32_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_int32_ptr (aux_storeptr_int32_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_last_req_ent_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_last_req_ent_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_last_req_ent_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_last_req_ent_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_last_req_ent_ptr" (.ptr (.typedef "aux_type_last_req_ent" (.typedef "krb5_last_req_entry" (.structTy "_krb5_last_req_entry")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_last_req_ent_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_last_req_ent_ptr" (.ptr (.typedef "aux_type_last_req_ent" (.typedef "krb5_last_req_entry" (.structTy "_krb5_last_req_entry")))))

theorem aux_storeptr_last_req_ent_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_last_req_ent_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_last_req_ent_ptr (aux_storeptr_last_req_ent_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_last_req_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_last_req_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_last_req_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_last_req_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_last_req_ptr" (.ptr (.typedef "aux_type_last_req" (.typedef "aux_type_last_req_ent_ptr" (.ptr (.typedef "aux_type_last_req_ent" (.typedef "krb5_last_req_entry" (.structTy "_krb5_last_req_entry"))))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_last_req_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_last_req_ptr" (.ptr (.typedef "aux_type_last_req" (.typedef "aux_type_last_req_ent_ptr" (.ptr (.typedef "aux_type_last_req_ent" (.typedef "krb5_last_req_entry" (.structTy "_krb5_last_req_entry"))))))))

theorem aux_storeptr_last_req_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_last_req_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_last_req_ptr (aux_storeptr_last_req_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_oid_data_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_oid_data_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_oid_data_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_oid_data_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_oid_data_ptr" (.ptr (.typedef "aux_type_oid_data" (.typedef "krb5_data" (.structTy "_krb5_data")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_oid_data_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_oid_data_ptr" (.ptr (.typedef "aux_type_oid_data" (.typedef "krb5_data" (.structTy "_krb5_data")))))

theorem aux_storeptr_oid_data_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_oid_data_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_oid_data_ptr (aux_storeptr_oid_data_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ostring_data_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ostring_data_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ostring_data_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ostring_data_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ostring_data_ptr" (.ptr (.typedef "aux_type_ostring_data" (.typedef "krb5_data" (.structTy "_krb5_data")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ostring_data_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ostring_data_ptr" (.ptr (.typedef "aux_type_ostring_data" (.typedef "krb5_data" (.structTy "_krb5_data")))))

theorem aux_storeptr_ostring_data_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ostring_data_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ostring_data_ptr (aux_storeptr_ostring_data_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_otp_tokeninfo_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_otp_tokeninfo_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_otp_tokeninfo_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_otp_tokeninfo_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_otp_tokeninfo_ptr" (.ptr (.typedef "aux_type_otp_tokeninfo" (.typedef "krb5_otp_tokeninfo" (.structTy "_krb5_otp_tokeninfo")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_otp_tokeninfo_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_otp_tokeninfo_ptr" (.ptr (.typedef "aux_type_otp_tokeninfo" (.typedef "krb5_otp_tokeninfo" (.structTy "_krb5_otp_tokeninfo")))))

theorem aux_storeptr_otp_tokeninfo_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_otp_tokeninfo_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_otp_tokeninfo_ptr (aux_storeptr_otp_tokeninfo_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_pa_data_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_pa_data_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_pa_data_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_pa_data_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_pa_data_ptr" (.ptr (.typedef "aux_type_pa_data" (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_pa_data_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_pa_data_ptr" (.ptr (.typedef "aux_type_pa_data" (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))))

theorem aux_storeptr_pa_data_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_pa_data_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_pa_data_ptr (aux_storeptr_pa_data_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_pachecksum2_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_pachecksum2_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_pachecksum2_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_pachecksum2_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_pachecksum2_ptr" (.ptr (.typedef "aux_type_pachecksum2" (.typedef "krb5_pachecksum2" (.structTy "_krb5_pachecksum2")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_pachecksum2_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_pachecksum2_ptr" (.ptr (.typedef "aux_type_pachecksum2" (.typedef "krb5_pachecksum2" (.structTy "_krb5_pachecksum2")))))

theorem aux_storeptr_pachecksum2_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_pachecksum2_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_pachecksum2_ptr (aux_storeptr_pachecksum2_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_pkinit_krb5_principal_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_pkinit_krb5_principal_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_pkinit_krb5_principal_name.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_pkinit_krb5_principal_name.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_pkinit_krb5_principal_name" (.ptr (.typedef "aux_type_pkinit_krb5_principal_name_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_pkinit_krb5_principal_name.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_pkinit_krb5_principal_name" (.ptr (.typedef "aux_type_pkinit_krb5_principal_name_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))

theorem aux_storeptr_pkinit_krb5_principal_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_pkinit_krb5_principal_name" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_pkinit_krb5_principal_name (aux_storeptr_pkinit_krb5_principal_name_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_princ_plus_realm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_princ_plus_realm_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_princ_plus_realm.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_princ_plus_realm.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_princ_plus_realm" (.ptr (.typedef "aux_type_princ_plus_realm_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_princ_plus_realm.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_princ_plus_realm" (.ptr (.typedef "aux_type_princ_plus_realm_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))

theorem aux_storeptr_princ_plus_realm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_princ_plus_realm" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_princ_plus_realm (aux_storeptr_princ_plus_realm_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_principal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_principal_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_principal.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_principal.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_principal" (.ptr (.typedef "aux_type_principal_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_principal.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_principal" (.ptr (.typedef "aux_type_principal_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))

theorem aux_storeptr_principal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_principal" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_principal (aux_storeptr_principal_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_algorithm_identifier`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_algorithm_identifier_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_algorithm_identifier.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_algorithm_identifier.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_algorithm_identifier" (.ptr (.typedef "aux_type_algorithm_identifier" (.typedef "krb5_algorithm_identifier" (.structTy "_krb5_algorithm_identifier")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_algorithm_identifier.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_algorithm_identifier" (.ptr (.typedef "aux_type_algorithm_identifier" (.typedef "krb5_algorithm_identifier" (.structTy "_krb5_algorithm_identifier")))))

theorem aux_storeptr_ptr_algorithm_identifier_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_algorithm_identifier" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_algorithm_identifier (aux_storeptr_ptr_algorithm_identifier_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_authdata_elt_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_authdata_elt_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_authdata_elt_type.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_authdata_elt_type.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_authdata_elt_type" (.ptr (.typedef "aux_type_authdata_elt_type" (.typedef "krb5_authdatatype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_authdata_elt_type.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_authdata_elt_type" (.ptr (.typedef "aux_type_authdata_elt_type" (.typedef "krb5_authdatatype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))))

theorem aux_storeptr_ptr_authdata_elt_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_authdata_elt_type" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_authdata_elt_type (aux_storeptr_ptr_authdata_elt_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_encryption_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_encryption_key_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_encryption_key.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_encryption_key.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_encryption_key" (.ptr (.typedef "aux_type_encryption_key" (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_encryption_key.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_encryption_key" (.ptr (.typedef "aux_type_encryption_key" (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))))

theorem aux_storeptr_ptr_encryption_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_encryption_key" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_encryption_key (aux_storeptr_ptr_encryption_key_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_fast_armor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_fast_armor_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_fast_armor.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_fast_armor.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_fast_armor" (.ptr (.typedef "aux_type_fast_armor" (.typedef "krb5_fast_armor" (.structTy "_krb5_fast_armor")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_fast_armor.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_fast_armor" (.ptr (.typedef "aux_type_fast_armor" (.typedef "krb5_fast_armor" (.structTy "_krb5_fast_armor")))))

theorem aux_storeptr_ptr_fast_armor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_fast_armor" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_fast_armor (aux_storeptr_ptr_fast_armor_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_fast_finished`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_fast_finished_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_fast_finished.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_fast_finished.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_fast_finished" (.ptr (.typedef "aux_type_fast_finished" (.typedef "krb5_fast_finished" (.structTy "_krb5_fast_finished")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_fast_finished.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_fast_finished" (.ptr (.typedef "aux_type_fast_finished" (.typedef "krb5_fast_finished" (.structTy "_krb5_fast_finished")))))

theorem aux_storeptr_ptr_fast_finished_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_fast_finished" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_fast_finished (aux_storeptr_ptr_fast_finished_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_fast_req_padata`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_fast_req_padata_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_fast_req_padata.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_fast_req_padata.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_fast_req_padata" (.ptr (.typedef "aux_type_fast_req_padata" (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_fast_req_padata.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_fast_req_padata" (.ptr (.typedef "aux_type_fast_req_padata" (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req")))))

theorem aux_storeptr_ptr_fast_req_padata_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_fast_req_padata" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_fast_req_padata (aux_storeptr_ptr_fast_req_padata_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_kdc_req_body`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_kdc_req_body_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_kdc_req_body.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_kdc_req_body.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_kdc_req_body" (.ptr (.typedef "aux_type_kdc_req_body" (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_kdc_req_body.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_kdc_req_body" (.ptr (.typedef "aux_type_kdc_req_body" (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req")))))

theorem aux_storeptr_ptr_kdc_req_body_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_kdc_req_body" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_kdc_req_body (aux_storeptr_ptr_kdc_req_body_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_kdf_alg_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_kdf_alg_id_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_kdf_alg_id.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_kdf_alg_id.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_kdf_alg_id" (.ptr (.typedef "aux_type_kdf_alg_id" (.typedef "krb5_data" (.structTy "_krb5_data")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_kdf_alg_id.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_kdf_alg_id" (.ptr (.typedef "aux_type_kdf_alg_id" (.typedef "krb5_data" (.structTy "_krb5_data")))))

theorem aux_storeptr_ptr_kdf_alg_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_kdf_alg_id" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_kdf_alg_id (aux_storeptr_ptr_kdf_alg_id_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_seqof_algorithm_identifier`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_seqof_algorithm_identifier_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_algorithm_identifier.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_algorithm_identifier.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_algorithm_identifier" (.ptr (.typedef "aux_type_seqof_algorithm_identifier" (.typedef "aux_type_ptr_algorithm_identifier" (.ptr (.typedef "aux_type_algorithm_identifier" (.typedef "krb5_algorithm_identifier" (.structTy "_krb5_algorithm_identifier"))))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_algorithm_identifier.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_algorithm_identifier" (.ptr (.typedef "aux_type_seqof_algorithm_identifier" (.typedef "aux_type_ptr_algorithm_identifier" (.ptr (.typedef "aux_type_algorithm_identifier" (.typedef "krb5_algorithm_identifier" (.structTy "_krb5_algorithm_identifier"))))))))

theorem aux_storeptr_ptr_seqof_algorithm_identifier_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_seqof_algorithm_identifier" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_algorithm_identifier (aux_storeptr_ptr_seqof_algorithm_identifier_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_seqof_checksum`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_seqof_checksum_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_checksum.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_checksum.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_checksum" (.ptr (.typedef "aux_type_seqof_checksum" (.typedef "aux_type_checksum_ptr" (.ptr (.typedef "aux_type_checksum" (.typedef "krb5_checksum" (.structTy "_krb5_checksum"))))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_checksum.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_checksum" (.ptr (.typedef "aux_type_seqof_checksum" (.typedef "aux_type_checksum_ptr" (.ptr (.typedef "aux_type_checksum" (.typedef "krb5_checksum" (.structTy "_krb5_checksum"))))))))

theorem aux_storeptr_ptr_seqof_checksum_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_seqof_checksum" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_checksum (aux_storeptr_ptr_seqof_checksum_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_seqof_external_principal_identifier`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_seqof_external_principal_identifier_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_external_principal_identifier.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_external_principal_identifier.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_external_principal_identifier" (.ptr (.typedef "aux_type_seqof_external_principal_identifier" (.typedef "aux_type_external_principal_identifier_ptr" (.ptr (.typedef "aux_type_external_principal_identifier" (.typedef "krb5_external_principal_identifier" (.structTy "_krb5_external_principal_identifier"))))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_external_principal_identifier.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_external_principal_identifier" (.ptr (.typedef "aux_type_seqof_external_principal_identifier" (.typedef "aux_type_external_principal_identifier_ptr" (.ptr (.typedef "aux_type_external_principal_identifier" (.typedef "krb5_external_principal_identifier" (.structTy "_krb5_external_principal_identifier"))))))))

theorem aux_storeptr_ptr_seqof_external_principal_identifier_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_seqof_external_principal_identifier" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_external_principal_identifier (aux_storeptr_ptr_seqof_external_principal_identifier_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_seqof_host_addresses`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_seqof_host_addresses_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_host_addresses.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_host_addresses.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_host_addresses" (.ptr (.typedef "aux_type_seqof_host_addresses" (.typedef "aux_type_address_ptr" (.ptr (.typedef "aux_type_address" (.typedef "krb5_address" (.structTy "_krb5_address"))))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_host_addresses.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_host_addresses" (.ptr (.typedef "aux_type_seqof_host_addresses" (.typedef "aux_type_address_ptr" (.ptr (.typedef "aux_type_address" (.typedef "krb5_address" (.structTy "_krb5_address"))))))))

theorem aux_storeptr_ptr_seqof_host_addresses_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_seqof_host_addresses" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_host_addresses (aux_storeptr_ptr_seqof_host_addresses_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_seqof_otp_tokeninfo`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_seqof_otp_tokeninfo_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_otp_tokeninfo.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_otp_tokeninfo.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_otp_tokeninfo" (.ptr (.typedef "aux_type_seqof_otp_tokeninfo" (.typedef "aux_type_otp_tokeninfo_ptr" (.ptr (.typedef "aux_type_otp_tokeninfo" (.typedef "krb5_otp_tokeninfo" (.structTy "_krb5_otp_tokeninfo"))))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_otp_tokeninfo.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_otp_tokeninfo" (.ptr (.typedef "aux_type_seqof_otp_tokeninfo" (.typedef "aux_type_otp_tokeninfo_ptr" (.ptr (.typedef "aux_type_otp_tokeninfo" (.typedef "krb5_otp_tokeninfo" (.structTy "_krb5_otp_tokeninfo"))))))))

theorem aux_storeptr_ptr_seqof_otp_tokeninfo_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_seqof_otp_tokeninfo" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_otp_tokeninfo (aux_storeptr_ptr_seqof_otp_tokeninfo_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_seqof_pa_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_seqof_pa_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_pa_data.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_pa_data.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_pa_data" (.ptr (.typedef "aux_type_seqof_pa_data" (.typedef "aux_type_pa_data_ptr" (.ptr (.typedef "aux_type_pa_data" (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_pa_data.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_pa_data" (.ptr (.typedef "aux_type_seqof_pa_data" (.typedef "aux_type_pa_data_ptr" (.ptr (.typedef "aux_type_pa_data" (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))))))

theorem aux_storeptr_ptr_seqof_pa_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_seqof_pa_data" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_pa_data (aux_storeptr_ptr_seqof_pa_data_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_seqof_princ_plus_realm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_seqof_princ_plus_realm_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_princ_plus_realm.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_princ_plus_realm.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_princ_plus_realm" (.ptr (.typedef "aux_type_seqof_princ_plus_realm" (.typedef "aux_type_princ_plus_realm" (.ptr (.typedef "aux_type_princ_plus_realm_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_princ_plus_realm.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_princ_plus_realm" (.ptr (.typedef "aux_type_seqof_princ_plus_realm" (.typedef "aux_type_princ_plus_realm" (.ptr (.typedef "aux_type_princ_plus_realm_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))))

theorem aux_storeptr_ptr_seqof_princ_plus_realm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_seqof_princ_plus_realm" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_princ_plus_realm (aux_storeptr_ptr_seqof_princ_plus_realm_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_seqof_spake_factor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_seqof_spake_factor_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_spake_factor.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_spake_factor.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_spake_factor" (.ptr (.typedef "aux_type_seqof_spake_factor" (.typedef "aux_type_spake_factor_ptr" (.ptr (.typedef "aux_type_spake_factor" (.typedef "krb5_spake_factor" (.structTy "krb5_spake_factor_st"))))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_spake_factor.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_spake_factor" (.ptr (.typedef "aux_type_seqof_spake_factor" (.typedef "aux_type_spake_factor_ptr" (.ptr (.typedef "aux_type_spake_factor" (.typedef "krb5_spake_factor" (.structTy "krb5_spake_factor_st"))))))))

theorem aux_storeptr_ptr_seqof_spake_factor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_seqof_spake_factor" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_spake_factor (aux_storeptr_ptr_seqof_spake_factor_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_seqof_ticket`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_seqof_ticket_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_ticket.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_ticket.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_ticket" (.ptr (.typedef "aux_type_seqof_ticket" (.typedef "aux_type_ticket_ptr" (.ptr (.typedef "aux_type_ticket" (.typedef "aux_type_untagged_ticket" (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_ticket.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_seqof_ticket" (.ptr (.typedef "aux_type_seqof_ticket" (.typedef "aux_type_ticket_ptr" (.ptr (.typedef "aux_type_ticket" (.typedef "aux_type_untagged_ticket" (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))))))))

theorem aux_storeptr_ptr_seqof_ticket_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_seqof_ticket" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_seqof_ticket (aux_storeptr_ptr_seqof_ticket_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptr_supported_kdfs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptr_supported_kdfs_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_supported_kdfs.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_supported_kdfs.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_supported_kdfs" (.ptr (.typedef "aux_type_supported_kdfs" (.typedef "aux_type_ptr_kdf_alg_id" (.ptr (.typedef "aux_type_kdf_alg_id" (.typedef "krb5_data" (.structTy "_krb5_data"))))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_supported_kdfs.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptr_supported_kdfs" (.ptr (.typedef "aux_type_supported_kdfs" (.typedef "aux_type_ptr_kdf_alg_id" (.ptr (.typedef "aux_type_kdf_alg_id" (.typedef "krb5_data" (.structTy "_krb5_data"))))))))

theorem aux_storeptr_ptr_supported_kdfs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptr_supported_kdfs" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptr_supported_kdfs (aux_storeptr_ptr_supported_kdfs_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ptrseqof_cred_info`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ptrseqof_cred_info_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptrseqof_cred_info.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptrseqof_cred_info.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptrseqof_cred_info" (.ptr (.typedef "aux_type_seqof_cred_info" (.typedef "aux_type_cred_info_ptr" (.ptr (.typedef "aux_type_cred_info" (.typedef "krb5_cred_info" (.structTy "_krb5_cred_info"))))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptrseqof_cred_info.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ptrseqof_cred_info" (.ptr (.typedef "aux_type_seqof_cred_info" (.typedef "aux_type_cred_info_ptr" (.ptr (.typedef "aux_type_cred_info" (.typedef "krb5_cred_info" (.structTy "_krb5_cred_info"))))))))

theorem aux_storeptr_ptrseqof_cred_info_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ptrseqof_cred_info" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ptrseqof_cred_info (aux_storeptr_ptrseqof_cred_info_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_realm_of_principal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_realm_of_principal_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_realm_of_principal.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_realm_of_principal.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_realm_of_principal" (.ptr (.typedef "aux_type_realm_of_principal_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_realm_of_principal.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_realm_of_principal" (.ptr (.typedef "aux_type_realm_of_principal_data" (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))

theorem aux_storeptr_realm_of_principal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_realm_of_principal" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_realm_of_principal (aux_storeptr_realm_of_principal_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_safe_checksum_only_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_safe_checksum_only_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_safe_checksum_only_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_safe_checksum_only_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_safe_checksum_only_ptr" (.ptr (.typedef "aux_type_safe_checksum_only" (.typedef "krb5_safe" (.structTy "_krb5_safe")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_safe_checksum_only_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_safe_checksum_only_ptr" (.ptr (.typedef "aux_type_safe_checksum_only" (.typedef "krb5_safe" (.structTy "_krb5_safe")))))

theorem aux_storeptr_safe_checksum_only_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_safe_checksum_only_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_safe_checksum_only_ptr (aux_storeptr_safe_checksum_only_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_saved_safe_body_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_saved_safe_body_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_saved_safe_body_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_saved_safe_body_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_saved_safe_body_ptr" (.ptr (.typedef "aux_type_der_data" (.typedef "krb5_data" (.structTy "_krb5_data")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_saved_safe_body_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_saved_safe_body_ptr" (.ptr (.typedef "aux_type_der_data" (.typedef "krb5_data" (.structTy "_krb5_data")))))

theorem aux_storeptr_saved_safe_body_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_saved_safe_body_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_saved_safe_body_ptr (aux_storeptr_saved_safe_body_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_spake_factor_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_spake_factor_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_spake_factor_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_spake_factor_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_spake_factor_ptr" (.ptr (.typedef "aux_type_spake_factor" (.typedef "krb5_spake_factor" (.structTy "krb5_spake_factor_st")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_spake_factor_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_spake_factor_ptr" (.ptr (.typedef "aux_type_spake_factor" (.typedef "krb5_spake_factor" (.structTy "krb5_spake_factor_st")))))

theorem aux_storeptr_spake_factor_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_spake_factor_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_spake_factor_ptr (aux_storeptr_spake_factor_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_ticket_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_ticket_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ticket_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ticket_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ticket_ptr" (.ptr (.typedef "aux_type_ticket" (.typedef "aux_type_untagged_ticket" (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ticket_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_ticket_ptr" (.ptr (.typedef "aux_type_ticket" (.typedef "aux_type_untagged_ticket" (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))))

theorem aux_storeptr_ticket_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_ticket_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_ticket_ptr (aux_storeptr_ticket_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_typed_data_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_typed_data_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_typed_data_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_typed_data_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_typed_data_ptr" (.ptr (.typedef "aux_type_typed_data" (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_typed_data_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_typed_data_ptr" (.ptr (.typedef "aux_type_typed_data" (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))))

theorem aux_storeptr_typed_data_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_typed_data_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_typed_data_ptr (aux_storeptr_typed_data_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_utf8_data_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_utf8_data_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_utf8_data_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_utf8_data_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_utf8_data_ptr" (.ptr (.typedef "aux_type_utf8_data" (.typedef "krb5_data" (.structTy "_krb5_data")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_utf8_data_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_utf8_data_ptr" (.ptr (.typedef "aux_type_utf8_data" (.typedef "krb5_data" (.structTy "_krb5_data")))))

theorem aux_storeptr_utf8_data_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_utf8_data_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_utf8_data_ptr (aux_storeptr_utf8_data_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_vmac_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_vmac_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_vmac_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_vmac_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_vmac_ptr" (.ptr (.typedef "aux_type_vmac" (.typedef "krb5_verifier_mac" (.structTy "_krb5_verifier_mac")))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_vmac_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_vmac_ptr" (.ptr (.typedef "aux_type_vmac" (.typedef "krb5_verifier_mac" (.structTy "_krb5_verifier_mac")))))

theorem aux_storeptr_vmac_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_vmac_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_vmac_ptr (aux_storeptr_vmac_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `aux_storeptr_vmacs_ptr`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def aux_storeptr_vmacs_ptr_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_vmacs_ptr.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_vmacs_ptr.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_vmacs_ptr" (.ptr (.typedef "aux_type_vmacs" (.typedef "aux_type_vmac_ptr" (.ptr (.typedef "aux_type_vmac" (.typedef "krb5_verifier_mac" (.structTy "_krb5_verifier_mac"))))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_vmacs_ptr.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2 + 0) (.typedef "aux_type_vmacs_ptr" (.ptr (.typedef "aux_type_vmacs" (.typedef "aux_type_vmac_ptr" (.ptr (.typedef "aux_type_vmac" (.typedef "krb5_verifier_mac" (.structTy "_krb5_verifier_mac"))))))))

theorem aux_storeptr_vmacs_ptr_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "aux_storeptr_vmacs_ptr" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_aux_storeptr_vmacs_ptr (aux_storeptr_vmacs_ptr_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `check_kdc_req_body`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def check_kdc_req_body_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_kdc_req_body.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_kdc_req_body.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "asn1_class" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "asn1_construction" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "asn1_tagnum" (.int .i32)) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_kdc_req_body.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "asn1_class" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "asn1_construction" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "asn1_tagnum" (.int .i32)) (.int .i32 g.2.2.2.2.2)

theorem check_kdc_req_body_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))]) "asn1class" = some (0, (.typedef "asn1_class" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))]) "construction" = some (4, (.typedef "asn1_construction" (.int .u32))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))]) "tagnum" = some (8, (.typedef "asn1_tagnum" (.int .i32))))
    (hen0 : enumConst? prog.tags "UNIVERSAL" = some 0)
    (hgl0 : (prog.fnStatics "check_kdc_req_body" ++ prog.globalEnv).lookup "UNIVERSAL" = none)
    (hen1 : enumConst? prog.tags "CONSTRUCTED" = some 32)
    (hgl1 : (prog.fnStatics "check_kdc_req_body" ++ prog.globalEnv).lookup "CONSTRUCTED" = none) :
    PCMBodyValid prog cfg ext n "check_kdc_req_body" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_kdc_req_body (check_kdc_req_body_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `check_kerberos_time`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def check_kerberos_time_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_kerberos_time.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_kerberos_time.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "asn1_class" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "asn1_construction" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "asn1_tagnum" (.int .i32)) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_kerberos_time.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "asn1_class" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "asn1_construction" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "asn1_tagnum" (.int .i32)) (.int .i32 g.2.2.2.2.2)

theorem check_kerberos_time_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))]) "asn1class" = some (0, (.typedef "asn1_class" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))]) "construction" = some (4, (.typedef "asn1_construction" (.int .u32))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))]) "tagnum" = some (8, (.typedef "asn1_tagnum" (.int .i32))))
    (hen0 : enumConst? prog.tags "UNIVERSAL" = some 0)
    (hgl0 : (prog.fnStatics "check_kerberos_time" ++ prog.globalEnv).lookup "UNIVERSAL" = none)
    (hen1 : enumConst? prog.tags "PRIMITIVE" = some 0)
    (hgl1 : (prog.fnStatics "check_kerberos_time" ++ prog.globalEnv).lookup "PRIMITIVE" = none) :
    PCMBodyValid prog cfg ext n "check_kerberos_time" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_kerberos_time (check_kerberos_time_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `check_krb5_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def check_krb5_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_krb5_flags.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_krb5_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "asn1_class" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "asn1_construction" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "asn1_tagnum" (.int .i32)) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_krb5_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "asn1_class" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "asn1_construction" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "asn1_tagnum" (.int .i32)) (.int .i32 g.2.2.2.2.2)

theorem check_krb5_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))]) "asn1class" = some (0, (.typedef "asn1_class" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))]) "construction" = some (4, (.typedef "asn1_construction" (.int .u32))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))]) "tagnum" = some (8, (.typedef "asn1_tagnum" (.int .i32))))
    (hen0 : enumConst? prog.tags "UNIVERSAL" = some 0)
    (hgl0 : (prog.fnStatics "check_krb5_flags" ++ prog.globalEnv).lookup "UNIVERSAL" = none)
    (hen1 : enumConst? prog.tags "PRIMITIVE" = some 0)
    (hgl1 : (prog.fnStatics "check_krb5_flags" ++ prog.globalEnv).lookup "PRIMITIVE" = none) :
    PCMBodyValid prog cfg ext n "check_krb5_flags" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_krb5_flags (check_krb5_flags_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `check_lr_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def check_lr_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_lr_type.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_lr_type.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "asn1_class" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "asn1_construction" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "asn1_tagnum" (.int .i32)) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_lr_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "asn1_class" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "asn1_construction" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "asn1_tagnum" (.int .i32)) (.int .i32 g.2.2.2.2.2)

theorem check_lr_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))]) "asn1class" = some (0, (.typedef "asn1_class" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))]) "construction" = some (4, (.typedef "asn1_construction" (.int .u32))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))]) "tagnum" = some (8, (.typedef "asn1_tagnum" (.int .i32))))
    (hen0 : enumConst? prog.tags "UNIVERSAL" = some 0)
    (hgl0 : (prog.fnStatics "check_lr_type" ++ prog.globalEnv).lookup "UNIVERSAL" = none)
    (hen1 : enumConst? prog.tags "PRIMITIVE" = some 0)
    (hgl1 : (prog.fnStatics "check_lr_type" ++ prog.globalEnv).lookup "PRIMITIVE" = none) :
    PCMBodyValid prog cfg ext n "check_lr_type" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_lr_type (check_lr_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `check_seqno`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def check_seqno_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_seqno.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_seqno.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "asn1_class" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "asn1_construction" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "asn1_tagnum" (.int .i32)) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_seqno.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "asn1_class" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "asn1_construction" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "asn1_tagnum" (.int .i32)) (.int .i32 g.2.2.2.2.2)

theorem check_seqno_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))]) "asn1class" = some (0, (.typedef "asn1_class" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))]) "construction" = some (4, (.typedef "asn1_construction" (.int .u32))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("asn1class", (.typedef "asn1_class" (.int .u32))), ("construction", (.typedef "asn1_construction" (.int .u32))), ("tagnum", (.typedef "asn1_tagnum" (.int .i32))), ("tag_len", (.typedef "size_t" (.int .u64)))]) "tagnum" = some (8, (.typedef "asn1_tagnum" (.int .i32))))
    (hen0 : enumConst? prog.tags "UNIVERSAL" = some 0)
    (hgl0 : (prog.fnStatics "check_seqno" ++ prog.globalEnv).lookup "UNIVERSAL" = none)
    (hen1 : enumConst? prog.tags "PRIMITIVE" = some 0)
    (hgl1 : (prog.fnStatics "check_seqno" ++ prog.globalEnv).lookup "PRIMITIVE" = none) :
    PCMBodyValid prog cfg ext n "check_seqno" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_check_seqno (check_seqno_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `init_enc_kdc_rep_start`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def init_enc_kdc_rep_start_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_init_enc_kdc_rep_start.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_init_enc_kdc_rep_start.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 36) g.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_init_enc_kdc_rep_start.retTy rv⌝

theorem init_enc_kdc_rep_start_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_enc_kdc_rep_part") "times" = some (36, (.typedef "krb5_ticket_times" (.structTy "_krb5_ticket_times"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_ticket_times") "starttime" = some (4, (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_ticket_times") "authtime" = some (0, (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "init_enc_kdc_rep_start" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_init_enc_kdc_rep_start (init_enc_kdc_rep_start_inferred_spec prog.tags) := by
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

/-- `init_int32_minus1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def init_int32_minus1_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_init_int32_minus1.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_init_int32_minus1.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_init_int32_minus1.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))

theorem init_int32_minus1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "init_int32_minus1" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_init_int32_minus1 (init_int32_minus1_inferred_spec prog.tags) := by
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

/-- `init_no_salt`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def init_no_salt_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_init_no_salt.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_init_no_salt.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 8) (.int .u32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_init_no_salt.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 8) (.int .u32)

theorem init_no_salt_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_etype_info_entry") "length" = some (8, (.int .u32))) :
    PCMBodyValid prog cfg ext n "init_no_salt" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_init_no_salt (init_no_salt_inferred_spec prog.tags) := by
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

/-- `int32_not_minus1`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def int32_not_minus1_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_int32_not_minus1.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_int32_not_minus1.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_int32_not_minus1.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))) (.int .i32 g.2.2.2)

theorem int32_not_minus1_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "int32_not_minus1" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_int32_not_minus1 (int32_not_minus1_inferred_spec prog.tags) := by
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

/-- `is_cred_timestamp_set`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def is_cred_timestamp_set_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_cred_timestamp_set.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_cred_timestamp_set.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_cred_timestamp_set.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2)

theorem is_cred_timestamp_set_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_cred_enc_part") "timestamp" = some (8, (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "is_cred_timestamp_set" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_cred_timestamp_set (is_cred_timestamp_set_inferred_spec prog.tags) := by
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

/-- `is_enc_kdc_rep_start_set`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def is_enc_kdc_rep_start_set_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_enc_kdc_rep_start_set.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_enc_kdc_rep_start_set.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_enc_kdc_rep_start_set.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2)

theorem is_enc_kdc_rep_start_set_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_enc_kdc_rep_part") "times" = some (36, (.typedef "krb5_ticket_times" (.structTy "_krb5_ticket_times"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_ticket_times") "starttime" = some (4, (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "is_enc_kdc_rep_start_set" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_enc_kdc_rep_start_set (is_enc_kdc_rep_start_set_inferred_spec prog.tags) := by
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

/-- `is_priv_timestamp_set`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def is_priv_timestamp_set_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_priv_timestamp_set.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_priv_timestamp_set.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_priv_timestamp_set.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2)

theorem is_priv_timestamp_set_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_priv_enc_part") "timestamp" = some (24, (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "is_priv_timestamp_set" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_priv_timestamp_set (is_priv_timestamp_set_inferred_spec prog.tags) := by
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

/-- `is_renewable_flag_set`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def is_renewable_flag_set_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_renewable_flag_set.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_renewable_flag_set.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_renewable_flag_set.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2)

theorem is_renewable_flag_set_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_enc_kdc_rep_part") "flags" = some (32, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "is_renewable_flag_set" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_renewable_flag_set (is_renewable_flag_set_inferred_spec prog.tags) := by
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

/-- `is_s4u_principal_present`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def is_s4u_principal_present_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_s4u_principal_present.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_s4u_principal_present.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_s4u_principal_present.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2.2.2)

theorem is_s4u_principal_present_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "krb5_principal_data") "length" = some (32, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) :
    PCMBodyValid prog cfg ext n "is_s4u_principal_present" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_s4u_principal_present (is_s4u_principal_present_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `is_safe_timestamp_set`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def is_safe_timestamp_set_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_safe_timestamp_set.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_safe_timestamp_set.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_safe_timestamp_set.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2)

theorem is_safe_timestamp_set_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_safe") "timestamp" = some (24, (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "is_safe_timestamp_set" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_safe_timestamp_set (is_safe_timestamp_set_inferred_spec prog.tags) := by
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

/-- `is_salt_present`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def is_salt_present_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_salt_present.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_salt_present.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_salt_present.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)

theorem is_salt_present_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_etype_info_entry") "length" = some (8, (.int .u32))) :
    PCMBodyValid prog cfg ext n "is_salt_present" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_is_salt_present (is_salt_present_inferred_spec prog.tags) := by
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

/-- `nonempty_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nonempty_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_nonempty_data.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_nonempty_data.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_nonempty_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2

theorem nonempty_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_data") "length" = some (4, (.int .u32))) :
    PCMBodyValid prog cfg ext n "nonempty_data" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_nonempty_data (nonempty_data_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nonempty_enc_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def nonempty_enc_data_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_nonempty_enc_data.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_nonempty_enc_data.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_nonempty_enc_data.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem nonempty_enc_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_enc_data") "ciphertext" = some (16, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "nonempty_enc_data" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_nonempty_enc_data (nonempty_enc_data_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibKrb5Asn1Asn1KEncode
