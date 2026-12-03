import Krb5.Code.src.lib.krb5.«asn.1».«asn1_k_encode.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/asn.1/asn1_k_encode.c`: bodies that call functions

`encode_krb5_ad_kdcissued`, `encode_krb5_ap_rep`, `encode_krb5_ap_rep_enc_part`,
`encode_krb5_ap_req`, `encode_krb5_as_rep`, `encode_krb5_as_req`, `encode_krb5_auth_pack`,
`encode_krb5_authdata`, `encode_krb5_authenticator`, `encode_krb5_cammac`,
`encode_krb5_checksum`, `encode_krb5_cred`, `encode_krb5_enc_cred_part`, `encode_krb5_enc_data`,
`encode_krb5_enc_kdc_rep_part`, `encode_krb5_enc_priv_part`,
`encode_krb5_enc_sam_response_enc_2`, `encode_krb5_enc_tkt_part`, `encode_krb5_encryption_key`,
`encode_krb5_error`, `encode_krb5_etype_info`, `encode_krb5_etype_info2`,
`encode_krb5_etype_list`, `encode_krb5_fast_req`, `encode_krb5_fast_response`,
`encode_krb5_iakerb_finished`, `encode_krb5_iakerb_header`, `encode_krb5_kdc_dh_key_info`,
`encode_krb5_kdc_req_body`, `encode_krb5_kkdcp_message`, `encode_krb5_otp_tokeninfo`,
`encode_krb5_pa_enc_ts`, `encode_krb5_pa_for_user`, `encode_krb5_pa_fx_fast_reply`,
`encode_krb5_pa_fx_fast_request`, `encode_krb5_pa_otp_challenge`, `encode_krb5_pa_otp_enc_req`,
`encode_krb5_pa_otp_req`, `encode_krb5_pa_pac_options`, `encode_krb5_pa_pac_req`,
`encode_krb5_pa_pk_as_rep`, `encode_krb5_pa_pk_as_req`, `encode_krb5_pa_s4u_x509_user`,
`encode_krb5_pa_spake`, `encode_krb5_padata_sequence`, `encode_krb5_pkinit_supp_pub_info`,
`encode_krb5_priv`, `encode_krb5_reply_key_pack`, `encode_krb5_s4u_userid`, `encode_krb5_safe`,
`encode_krb5_safe_with_body`, `encode_krb5_sam_challenge_2`, `encode_krb5_sam_challenge_2_body`,
`encode_krb5_sam_response_2`, `encode_krb5_secure_cookie`, `encode_krb5_setpw_req`,
`encode_krb5_sp80056a_other_info`, `encode_krb5_spake_factor`, `encode_krb5_td_dh_parameters`,
`encode_krb5_td_trusted_certifiers`, `encode_krb5_tgs_rep`, `encode_krb5_tgs_req`,
`encode_krb5_ticket`, `encode_krb5_typed_data`, `encode_utf8_strings`, `free_kdc_req_body`,
`krb5_decode_ticket`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Krb5/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred2.LibKrb5Asn1Asn1KEncode

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `encode_krb5_ad_kdcissued`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_ad_kdcissued_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ad_kdcissued.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ad_kdcissued.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ad_kdcissued.retTy rv⌝

theorem encode_krb5_ad_kdcissued_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_ad_kdcissued" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_ad_kdcissued" ++ prog.globalEnv).lookup "k5_atype_ad_kdc_issued" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_ad_kdcissued" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ad_kdcissued (encode_krb5_ad_kdcissued_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_ap_rep`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_ap_rep_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ap_rep.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ap_rep.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ap_rep.retTy rv⌝

theorem encode_krb5_ap_rep_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_ap_rep" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_ap_rep" ++ prog.globalEnv).lookup "k5_atype_ap_rep" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_ap_rep" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ap_rep (encode_krb5_ap_rep_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_ap_rep_enc_part`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_ap_rep_enc_part_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ap_rep_enc_part.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ap_rep_enc_part.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ap_rep_enc_part.retTy rv⌝

theorem encode_krb5_ap_rep_enc_part_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_ap_rep_enc_part" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_ap_rep_enc_part" ++ prog.globalEnv).lookup "k5_atype_ap_rep_enc_part" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_ap_rep_enc_part" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ap_rep_enc_part (encode_krb5_ap_rep_enc_part_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_ap_req`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_ap_req_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ap_req.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ap_req.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ap_req.retTy rv⌝

theorem encode_krb5_ap_req_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_ap_req" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_ap_req" ++ prog.globalEnv).lookup "k5_atype_ap_req" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_ap_req" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ap_req (encode_krb5_ap_req_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_as_rep`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_as_rep_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_as_rep.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_as_rep.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_as_rep.retTy rv⌝

theorem encode_krb5_as_rep_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_as_rep" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_as_rep" ++ prog.globalEnv).lookup "k5_atype_as_rep" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_as_rep" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_as_rep (encode_krb5_as_rep_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_as_req`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_as_req_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_as_req.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_as_req.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_as_req.retTy rv⌝

theorem encode_krb5_as_req_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_as_req" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_as_req" ++ prog.globalEnv).lookup "k5_atype_as_req_encode" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_as_req" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_as_req (encode_krb5_as_req_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_auth_pack`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_auth_pack_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_auth_pack.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_auth_pack.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_auth_pack.retTy rv⌝

theorem encode_krb5_auth_pack_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_auth_pack" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_auth_pack" ++ prog.globalEnv).lookup "k5_atype_auth_pack" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_auth_pack" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_auth_pack (encode_krb5_auth_pack_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_authdata`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_authdata_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_authdata.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_authdata.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_authdata.retTy rv⌝

theorem encode_krb5_authdata_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_authdata" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_authdata" ++ prog.globalEnv).lookup "k5_atype_auth_data" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_authdata" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_authdata (encode_krb5_authdata_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_authenticator`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_authenticator_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_authenticator.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_authenticator.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_authenticator.retTy rv⌝

theorem encode_krb5_authenticator_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_authenticator" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_authenticator" ++ prog.globalEnv).lookup "k5_atype_authenticator" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_authenticator" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_authenticator (encode_krb5_authenticator_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_cammac`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_cammac_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_cammac.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_cammac.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_cammac.retTy rv⌝

theorem encode_krb5_cammac_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_cammac" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_cammac" ++ prog.globalEnv).lookup "k5_atype_cammac" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_cammac" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_cammac (encode_krb5_cammac_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_checksum`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_checksum_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_checksum.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_checksum.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_checksum.retTy rv⌝

theorem encode_krb5_checksum_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_checksum" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_checksum" ++ prog.globalEnv).lookup "k5_atype_checksum" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_checksum" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_checksum (encode_krb5_checksum_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_cred`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_cred_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_cred.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_cred.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_cred.retTy rv⌝

theorem encode_krb5_cred_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_cred" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_cred" ++ prog.globalEnv).lookup "k5_atype_krb5_cred" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_cred" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_cred (encode_krb5_cred_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_enc_cred_part`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_enc_cred_part_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_cred_part.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_cred_part.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_cred_part.retTy rv⌝

theorem encode_krb5_enc_cred_part_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_enc_cred_part" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_enc_cred_part" ++ prog.globalEnv).lookup "k5_atype_enc_cred_part" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_enc_cred_part" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_cred_part (encode_krb5_enc_cred_part_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_enc_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_enc_data_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_data.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_data.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_data.retTy rv⌝

theorem encode_krb5_enc_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_enc_data" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_enc_data" ++ prog.globalEnv).lookup "k5_atype_encrypted_data" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_enc_data" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_data (encode_krb5_enc_data_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_enc_kdc_rep_part`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_enc_kdc_rep_part_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_kdc_rep_part.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_kdc_rep_part.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_kdc_rep_part.retTy rv⌝

theorem encode_krb5_enc_kdc_rep_part_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_enc_kdc_rep_part" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_enc_kdc_rep_part" ++ prog.globalEnv).lookup "k5_atype_enc_tgs_rep_part" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_enc_kdc_rep_part" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_kdc_rep_part (encode_krb5_enc_kdc_rep_part_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_enc_priv_part`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_enc_priv_part_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_priv_part.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_priv_part.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_priv_part.retTy rv⌝

theorem encode_krb5_enc_priv_part_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_enc_priv_part" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_enc_priv_part" ++ prog.globalEnv).lookup "k5_atype_priv_enc_part" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_enc_priv_part" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_priv_part (encode_krb5_enc_priv_part_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_enc_sam_response_enc_2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_enc_sam_response_enc_2_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_sam_response_enc_2.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_sam_response_enc_2.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_sam_response_enc_2.retTy rv⌝

theorem encode_krb5_enc_sam_response_enc_2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_enc_sam_response_enc_2" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_enc_sam_response_enc_2" ++ prog.globalEnv).lookup "k5_atype_enc_sam_response_enc_2" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_enc_sam_response_enc_2" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_sam_response_enc_2 (encode_krb5_enc_sam_response_enc_2_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_enc_tkt_part`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_enc_tkt_part_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_tkt_part.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_tkt_part.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_tkt_part.retTy rv⌝

theorem encode_krb5_enc_tkt_part_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_enc_tkt_part" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_enc_tkt_part" ++ prog.globalEnv).lookup "k5_atype_enc_tkt_part" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_enc_tkt_part" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_enc_tkt_part (encode_krb5_enc_tkt_part_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_encryption_key`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_encryption_key_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_encryption_key.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_encryption_key.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_encryption_key.retTy rv⌝

theorem encode_krb5_encryption_key_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_encryption_key" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_encryption_key" ++ prog.globalEnv).lookup "k5_atype_encryption_key" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_encryption_key" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_encryption_key (encode_krb5_encryption_key_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_error_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_error.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_error.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_error.retTy rv⌝

theorem encode_krb5_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_error" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_error" ++ prog.globalEnv).lookup "k5_atype_krb5_error" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_error" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_error (encode_krb5_error_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_etype_info`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_etype_info_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_etype_info.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_etype_info.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_etype_info.retTy rv⌝

theorem encode_krb5_etype_info_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_etype_info" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_etype_info" ++ prog.globalEnv).lookup "k5_atype_etype_info" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_etype_info" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_etype_info (encode_krb5_etype_info_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_etype_info2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_etype_info2_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_etype_info2.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_etype_info2.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_etype_info2.retTy rv⌝

theorem encode_krb5_etype_info2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_etype_info2" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_etype_info2" ++ prog.globalEnv).lookup "k5_atype_etype_info2" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_etype_info2" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_etype_info2 (encode_krb5_etype_info2_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_etype_list`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_etype_list_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_etype_list.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_etype_list.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_etype_list.retTy rv⌝

theorem encode_krb5_etype_list_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_etype_list" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_etype_list" ++ prog.globalEnv).lookup "k5_atype_etype_list" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_etype_list" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_etype_list (encode_krb5_etype_list_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_fast_req`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_fast_req_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_fast_req.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_fast_req.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_fast_req.retTy rv⌝

theorem encode_krb5_fast_req_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_fast_req" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_fast_req" ++ prog.globalEnv).lookup "k5_atype_fast_req" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_fast_req" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_fast_req (encode_krb5_fast_req_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_fast_response`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_fast_response_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_fast_response.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_fast_response.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_fast_response.retTy rv⌝

theorem encode_krb5_fast_response_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_fast_response" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_fast_response" ++ prog.globalEnv).lookup "k5_atype_fast_response" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_fast_response" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_fast_response (encode_krb5_fast_response_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_iakerb_finished`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_iakerb_finished_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_iakerb_finished.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_iakerb_finished.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_iakerb_finished.retTy rv⌝

theorem encode_krb5_iakerb_finished_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_iakerb_finished" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_iakerb_finished" ++ prog.globalEnv).lookup "k5_atype_iakerb_finished" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_iakerb_finished" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_iakerb_finished (encode_krb5_iakerb_finished_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_iakerb_header`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_iakerb_header_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_iakerb_header.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_iakerb_header.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_iakerb_header.retTy rv⌝

theorem encode_krb5_iakerb_header_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_iakerb_header" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_iakerb_header" ++ prog.globalEnv).lookup "k5_atype_iakerb_header" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_iakerb_header" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_iakerb_header (encode_krb5_iakerb_header_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_kdc_dh_key_info`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_kdc_dh_key_info_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_kdc_dh_key_info.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_kdc_dh_key_info.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_kdc_dh_key_info.retTy rv⌝

theorem encode_krb5_kdc_dh_key_info_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_kdc_dh_key_info" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_kdc_dh_key_info" ++ prog.globalEnv).lookup "k5_atype_kdc_dh_key_info" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_kdc_dh_key_info" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_kdc_dh_key_info (encode_krb5_kdc_dh_key_info_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_kdc_req_body`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_kdc_req_body_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_kdc_req_body.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_kdc_req_body.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_kdc_req_body.retTy rv⌝

theorem encode_krb5_kdc_req_body_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_kdc_req_body" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_kdc_req_body" ++ prog.globalEnv).lookup "k5_atype_kdc_req_body" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_kdc_req_body" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_kdc_req_body (encode_krb5_kdc_req_body_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_kkdcp_message`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_kkdcp_message_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_kkdcp_message.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_kkdcp_message.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_kkdcp_message.retTy rv⌝

theorem encode_krb5_kkdcp_message_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_kkdcp_message" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_kkdcp_message" ++ prog.globalEnv).lookup "k5_atype_kkdcp_message" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_kkdcp_message" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_kkdcp_message (encode_krb5_kkdcp_message_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_otp_tokeninfo`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_otp_tokeninfo_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_otp_tokeninfo.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_otp_tokeninfo.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_otp_tokeninfo.retTy rv⌝

theorem encode_krb5_otp_tokeninfo_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_otp_tokeninfo" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_otp_tokeninfo" ++ prog.globalEnv).lookup "k5_atype_otp_tokeninfo" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_otp_tokeninfo" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_otp_tokeninfo (encode_krb5_otp_tokeninfo_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_pa_enc_ts`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_pa_enc_ts_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_enc_ts.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_enc_ts.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_enc_ts.retTy rv⌝

theorem encode_krb5_pa_enc_ts_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_pa_enc_ts" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_pa_enc_ts" ++ prog.globalEnv).lookup "k5_atype_pa_enc_ts" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_pa_enc_ts" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_enc_ts (encode_krb5_pa_enc_ts_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_pa_for_user`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_pa_for_user_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_for_user.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_for_user.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_for_user.retTy rv⌝

theorem encode_krb5_pa_for_user_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_pa_for_user" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_pa_for_user" ++ prog.globalEnv).lookup "k5_atype_pa_for_user" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_pa_for_user" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_for_user (encode_krb5_pa_for_user_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_pa_fx_fast_reply`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_pa_fx_fast_reply_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_fx_fast_reply.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_fx_fast_reply.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_fx_fast_reply.retTy rv⌝

theorem encode_krb5_pa_fx_fast_reply_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_pa_fx_fast_reply" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_pa_fx_fast_reply" ++ prog.globalEnv).lookup "k5_atype_pa_fx_fast_reply" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_pa_fx_fast_reply" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_fx_fast_reply (encode_krb5_pa_fx_fast_reply_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_pa_fx_fast_request`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_pa_fx_fast_request_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_fx_fast_request.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_fx_fast_request.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_fx_fast_request.retTy rv⌝

theorem encode_krb5_pa_fx_fast_request_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_pa_fx_fast_request" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_pa_fx_fast_request" ++ prog.globalEnv).lookup "k5_atype_pa_fx_fast_request" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_pa_fx_fast_request" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_fx_fast_request (encode_krb5_pa_fx_fast_request_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_pa_otp_challenge`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_pa_otp_challenge_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_otp_challenge.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_otp_challenge.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_otp_challenge.retTy rv⌝

theorem encode_krb5_pa_otp_challenge_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_pa_otp_challenge" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_pa_otp_challenge" ++ prog.globalEnv).lookup "k5_atype_pa_otp_challenge" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_pa_otp_challenge" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_otp_challenge (encode_krb5_pa_otp_challenge_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_pa_otp_enc_req`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_pa_otp_enc_req_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_otp_enc_req.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_otp_enc_req.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_otp_enc_req.retTy rv⌝

theorem encode_krb5_pa_otp_enc_req_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_pa_otp_enc_req" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_pa_otp_enc_req" ++ prog.globalEnv).lookup "k5_atype_pa_otp_enc_req" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_pa_otp_enc_req" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_otp_enc_req (encode_krb5_pa_otp_enc_req_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_pa_otp_req`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_pa_otp_req_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_otp_req.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_otp_req.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_otp_req.retTy rv⌝

theorem encode_krb5_pa_otp_req_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_pa_otp_req" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_pa_otp_req" ++ prog.globalEnv).lookup "k5_atype_pa_otp_req" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_pa_otp_req" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_otp_req (encode_krb5_pa_otp_req_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_pa_pac_options`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_pa_pac_options_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_pac_options.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_pac_options.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_pac_options.retTy rv⌝

theorem encode_krb5_pa_pac_options_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_pa_pac_options" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_pa_pac_options" ++ prog.globalEnv).lookup "k5_atype_pa_pac_options" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_pa_pac_options" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_pac_options (encode_krb5_pa_pac_options_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_pa_pac_req`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_pa_pac_req_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_pac_req.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_pac_req.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_pac_req.retTy rv⌝

theorem encode_krb5_pa_pac_req_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_pa_pac_req" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_pa_pac_req" ++ prog.globalEnv).lookup "k5_atype_pa_pac_req" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_pa_pac_req" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_pac_req (encode_krb5_pa_pac_req_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_pa_pk_as_rep`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_pa_pk_as_rep_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_pk_as_rep.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_pk_as_rep.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_pk_as_rep.retTy rv⌝

theorem encode_krb5_pa_pk_as_rep_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_pa_pk_as_rep" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_pa_pk_as_rep" ++ prog.globalEnv).lookup "k5_atype_pa_pk_as_rep" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_pa_pk_as_rep" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_pk_as_rep (encode_krb5_pa_pk_as_rep_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_pa_pk_as_req`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_pa_pk_as_req_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_pk_as_req.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_pk_as_req.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_pk_as_req.retTy rv⌝

theorem encode_krb5_pa_pk_as_req_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_pa_pk_as_req" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_pa_pk_as_req" ++ prog.globalEnv).lookup "k5_atype_pa_pk_as_req" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_pa_pk_as_req" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_pk_as_req (encode_krb5_pa_pk_as_req_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_pa_s4u_x509_user`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_pa_s4u_x509_user_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_s4u_x509_user.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_s4u_x509_user.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_s4u_x509_user.retTy rv⌝

theorem encode_krb5_pa_s4u_x509_user_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_pa_s4u_x509_user" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_pa_s4u_x509_user" ++ prog.globalEnv).lookup "k5_atype_pa_s4u_x509_user" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_pa_s4u_x509_user" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_s4u_x509_user (encode_krb5_pa_s4u_x509_user_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_pa_spake`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_pa_spake_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_spake.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_spake.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_spake.retTy rv⌝

theorem encode_krb5_pa_spake_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_pa_spake" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_pa_spake" ++ prog.globalEnv).lookup "k5_atype_pa_spake" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_pa_spake" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pa_spake (encode_krb5_pa_spake_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_padata_sequence`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_padata_sequence_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_padata_sequence.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_padata_sequence.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_padata_sequence.retTy rv⌝

theorem encode_krb5_padata_sequence_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_padata_sequence" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_padata_sequence" ++ prog.globalEnv).lookup "k5_atype_seqof_pa_data" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_padata_sequence" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_padata_sequence (encode_krb5_padata_sequence_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_pkinit_supp_pub_info`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_pkinit_supp_pub_info_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pkinit_supp_pub_info.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pkinit_supp_pub_info.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pkinit_supp_pub_info.retTy rv⌝

theorem encode_krb5_pkinit_supp_pub_info_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_pkinit_supp_pub_info" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_pkinit_supp_pub_info" ++ prog.globalEnv).lookup "k5_atype_pkinit_supp_pub_info" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_pkinit_supp_pub_info" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_pkinit_supp_pub_info (encode_krb5_pkinit_supp_pub_info_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_priv`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_priv_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_priv.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_priv.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_priv.retTy rv⌝

theorem encode_krb5_priv_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_priv" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_priv" ++ prog.globalEnv).lookup "k5_atype_priv" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_priv" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_priv (encode_krb5_priv_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_reply_key_pack`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_reply_key_pack_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_reply_key_pack.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_reply_key_pack.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_reply_key_pack.retTy rv⌝

theorem encode_krb5_reply_key_pack_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_reply_key_pack" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_reply_key_pack" ++ prog.globalEnv).lookup "k5_atype_reply_key_pack" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_reply_key_pack" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_reply_key_pack (encode_krb5_reply_key_pack_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_s4u_userid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_s4u_userid_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_s4u_userid.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_s4u_userid.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_s4u_userid.retTy rv⌝

theorem encode_krb5_s4u_userid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_s4u_userid" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_s4u_userid" ++ prog.globalEnv).lookup "k5_atype_s4u_userid" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_s4u_userid" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_s4u_userid (encode_krb5_s4u_userid_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_safe`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_safe_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_safe.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_safe.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_safe.retTy rv⌝

theorem encode_krb5_safe_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_safe" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_safe" ++ prog.globalEnv).lookup "k5_atype_safe" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_safe" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_safe (encode_krb5_safe_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_safe_with_body`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_safe_with_body_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_safe_with_body.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_safe_with_body.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_safe_with_body.retTy rv⌝

theorem encode_krb5_safe_with_body_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_safe_with_body" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_safe_with_body" ++ prog.globalEnv).lookup "k5_atype_safe_with_body" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_safe_with_body" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_safe_with_body (encode_krb5_safe_with_body_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_sam_challenge_2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_sam_challenge_2_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_sam_challenge_2.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_sam_challenge_2.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_sam_challenge_2.retTy rv⌝

theorem encode_krb5_sam_challenge_2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_sam_challenge_2" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_sam_challenge_2" ++ prog.globalEnv).lookup "k5_atype_sam_challenge_2" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_sam_challenge_2" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_sam_challenge_2 (encode_krb5_sam_challenge_2_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_sam_challenge_2_body`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_sam_challenge_2_body_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_sam_challenge_2_body.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_sam_challenge_2_body.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_sam_challenge_2_body.retTy rv⌝

theorem encode_krb5_sam_challenge_2_body_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_sam_challenge_2_body" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_sam_challenge_2_body" ++ prog.globalEnv).lookup "k5_atype_sam_challenge_2_body" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_sam_challenge_2_body" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_sam_challenge_2_body (encode_krb5_sam_challenge_2_body_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_sam_response_2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_sam_response_2_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_sam_response_2.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_sam_response_2.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_sam_response_2.retTy rv⌝

theorem encode_krb5_sam_response_2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_sam_response_2" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_sam_response_2" ++ prog.globalEnv).lookup "k5_atype_sam_response_2" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_sam_response_2" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_sam_response_2 (encode_krb5_sam_response_2_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_secure_cookie`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_secure_cookie_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_secure_cookie.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_secure_cookie.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_secure_cookie.retTy rv⌝

theorem encode_krb5_secure_cookie_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_secure_cookie" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_secure_cookie" ++ prog.globalEnv).lookup "k5_atype_secure_cookie" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_secure_cookie" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_secure_cookie (encode_krb5_secure_cookie_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_setpw_req`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_setpw_req_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_setpw_req.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_setpw_req.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_setpw_req.retTy rv⌝

theorem encode_krb5_setpw_req_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_setpw_req" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_setpw_req" ++ prog.globalEnv).lookup "k5_atype_setpw_req" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_setpw_req" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_setpw_req (encode_krb5_setpw_req_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_sp80056a_other_info`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_sp80056a_other_info_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_sp80056a_other_info.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_sp80056a_other_info.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_sp80056a_other_info.retTy rv⌝

theorem encode_krb5_sp80056a_other_info_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_sp80056a_other_info" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_sp80056a_other_info" ++ prog.globalEnv).lookup "k5_atype_sp80056a_other_info" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_sp80056a_other_info" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_sp80056a_other_info (encode_krb5_sp80056a_other_info_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_spake_factor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_spake_factor_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_spake_factor.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_spake_factor.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_spake_factor.retTy rv⌝

theorem encode_krb5_spake_factor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_spake_factor" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_spake_factor" ++ prog.globalEnv).lookup "k5_atype_spake_factor" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_spake_factor" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_spake_factor (encode_krb5_spake_factor_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_td_dh_parameters`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_td_dh_parameters_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_td_dh_parameters.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_td_dh_parameters.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_td_dh_parameters.retTy rv⌝

theorem encode_krb5_td_dh_parameters_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_td_dh_parameters" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_td_dh_parameters" ++ prog.globalEnv).lookup "k5_atype_seqof_algorithm_identifier" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_td_dh_parameters" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_td_dh_parameters (encode_krb5_td_dh_parameters_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_td_trusted_certifiers`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_td_trusted_certifiers_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_td_trusted_certifiers.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_td_trusted_certifiers.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_td_trusted_certifiers.retTy rv⌝

theorem encode_krb5_td_trusted_certifiers_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_td_trusted_certifiers" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_td_trusted_certifiers" ++ prog.globalEnv).lookup "k5_atype_seqof_external_principal_identifier" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_td_trusted_certifiers" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_td_trusted_certifiers (encode_krb5_td_trusted_certifiers_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_tgs_rep`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_tgs_rep_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_tgs_rep.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_tgs_rep.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_tgs_rep.retTy rv⌝

theorem encode_krb5_tgs_rep_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_tgs_rep" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_tgs_rep" ++ prog.globalEnv).lookup "k5_atype_tgs_rep" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_tgs_rep" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_tgs_rep (encode_krb5_tgs_rep_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_tgs_req`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_tgs_req_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_tgs_req.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_tgs_req.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_tgs_req.retTy rv⌝

theorem encode_krb5_tgs_req_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_tgs_req" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_tgs_req" ++ prog.globalEnv).lookup "k5_atype_tgs_req_encode" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_tgs_req" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_tgs_req (encode_krb5_tgs_req_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_ticket`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_ticket_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ticket.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ticket.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ticket.retTy rv⌝

theorem encode_krb5_ticket_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_ticket" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_ticket" ++ prog.globalEnv).lookup "k5_atype_ticket" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_ticket" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_ticket (encode_krb5_ticket_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_krb5_typed_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_krb5_typed_data_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_typed_data.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_typed_data.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_typed_data.retTy rv⌝

theorem encode_krb5_typed_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_krb5_typed_data" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_krb5_typed_data" ++ prog.globalEnv).lookup "k5_atype_seqof_typed_data" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_krb5_typed_data" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_krb5_typed_data (encode_krb5_typed_data_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `encode_utf8_strings`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_asn1_full_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def encode_utf8_strings_inferred_spec (_tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_utf8_strings.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_utf8_strings.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b2 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_utf8_strings.retTy rv⌝

theorem encode_utf8_strings_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "encode_utf8_strings" ++ prog.globalEnv).lookup "k5_asn1_full_encode" = none)
    (hce0 : enumConst? prog.tags "k5_asn1_full_encode" = none)
    (hcp0 : prog.fnProtos "k5_asn1_full_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_asn1_full_encode" (PCMFnSpec.handed [(.ptr (.const_ .void)), (.ptr (.const_ (.structTy "atype_info"))), (.ptr (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hgv2 : (prog.fnStatics "encode_utf8_strings" ++ prog.globalEnv).lookup "k5_atype_seqof_utf8_data" = some (b2, (.const_ (.structTy "atype_info")))) :
    PCMBodyValid prog cfg ext n "encode_utf8_strings" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_encode_utf8_strings (encode_utf8_strings_inferred_spec prog.tags b2 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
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

/-- `free_kdc_req_body`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_principal`, `free`, `krb5_free_addresses`, `krb5_free_tickets`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def free_kdc_req_body_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_free_kdc_req_body.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_free_kdc_req_body.retTy
  ghost := BlockId × Nat × Frac × Val × Val × Val × Val × Val × Val × G0 × G0 × G1 × G2 × G1 × G3
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 120 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.1 (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))) g.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [Val.null, g.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.null, g.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.null, g.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.1] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.null, g.2.2.2.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_free_kdc_req_body.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 64) g.2.2.1 (.ptr (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 104) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 120) g.2.2.1 (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))) g.2.2.2.2.2.2.2.2.1

theorem free_kdc_req_body_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "free_kdc_req_body" ++ prog.globalEnv).lookup "krb5_free_principal" = none)
    (hce0 : enumConst? prog.tags "krb5_free_principal" = none)
    (hcp0 : prog.fnProtos "krb5_free_principal" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_principal" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0))
    (hcl1 : (prog.fnStatics "free_kdc_req_body" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hcl2 : (prog.fnStatics "free_kdc_req_body" ++ prog.globalEnv).lookup "krb5_free_addresses" = none)
    (hce2 : enumConst? prog.tags "krb5_free_addresses" = none)
    (hcp2 : prog.fnProtos "krb5_free_addresses" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P2).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P2).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_addresses" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P2))
    (hcl3 : (prog.fnStatics "free_kdc_req_body" ++ prog.globalEnv).lookup "krb5_free_tickets" = none)
    (hce3 : enumConst? prog.tags "krb5_free_tickets" = none)
    (hcp3 : prog.fnProtos "krb5_free_tickets" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))] false .void P3).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))] false .void P3).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))] false .void P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_tickets" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))] false .void P3))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_kdc_req") "client" = some (24, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_kdc_req") "server" = some (32, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_kdc_req") "ktype" = some (64, (.ptr (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_kdc_req") "addresses" = some (72, (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_kdc_req") "authorization_data" = some (80, (.typedef "krb5_enc_data" (.structTy "_krb5_enc_data"))))
    (hfl5 : fieldLayout? prog.tags (.structTy "_krb5_enc_data") "ciphertext" = some (16, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl6 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl7 : fieldLayout? prog.tags (.structTy "_krb5_kdc_req") "second_ticket" = some (120, (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))))) :
    PCMBodyValid prog cfg ext n "free_kdc_req_body" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_free_kdc_req_body (free_kdc_req_body_inferred_spec prog.tags P0 P1 P2 P3) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2, v3, v4, v5, gc0, gc1, gc2, gc3, gc4, gc5⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_decode_ticket`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `decode_krb5_ticket`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_decode_ticket_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_krb5_decode_ticket.params.map (·.ty)
  retTy := Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_krb5_decode_ticket.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_krb5_decode_ticket.retTy rv⌝

theorem krb5_decode_ticket_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_decode_ticket" ++ prog.globalEnv).lookup "decode_krb5_ticket" = none)
    (hce0 : enumConst? prog.tags "decode_krb5_ticket" = none)
    (hcp0 : prog.fnProtos "decode_krb5_ticket" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "decode_krb5_ticket" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "krb5_data" (.structTy "_krb5_data")))), (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_decode_ticket" Krb5.LibKrb5Asn1.Asn1KEncode.sourceTU_fn_krb5_decode_ticket (krb5_decode_ticket_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5Asn1Asn1KEncode
