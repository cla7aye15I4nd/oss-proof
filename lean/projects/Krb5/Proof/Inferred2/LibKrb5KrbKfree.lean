import Krb5.Code.src.lib.krb5.krb.«kfree.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/krb/kfree.c`: bodies that call functions

`free_vmac`, `k5_free_algorithm_identifier`, `k5_free_kkdcp_message`, `k5_free_secure_cookie`,
`k5_free_spake_factor`, `krb5_free_ad_kdcissued`, `krb5_free_address`, `krb5_free_ap_rep`,
`krb5_free_ap_rep_enc_part`, `krb5_free_ap_req`, `krb5_free_authenticator`,
`krb5_free_authenticator_contents`, `krb5_free_checksum`, `krb5_free_checksum_contents`,
`krb5_free_cred`, `krb5_free_cred_contents`, `krb5_free_creds`, `krb5_free_data`,
`krb5_free_data_contents`, `krb5_free_enc_data`, `krb5_free_enc_kdc_rep_part`,
`krb5_free_enc_sam_response_enc_2`, `krb5_free_enc_sam_response_enc_2_contents`,
`krb5_free_enc_tkt_part`, `krb5_free_error`, `krb5_free_fast_armor`, `krb5_free_fast_finished`,
`krb5_free_fast_req`, `krb5_free_fast_response`, `krb5_free_iakerb_finished`,
`krb5_free_iakerb_header`, `krb5_free_kdc_rep`, `krb5_free_kdc_req`, `krb5_free_keyblock`,
`krb5_free_keyblock_contents`, `krb5_free_octet_data`, `krb5_free_pa_enc_ts`,
`krb5_free_pa_for_user`, `krb5_free_pa_pac_req`, `krb5_free_pa_s4u_x509_user`, `krb5_free_priv`,
`krb5_free_priv_enc_part`, `krb5_free_s4u_userid_contents`, `krb5_free_safe`,
`krb5_free_sam_challenge_2`, `krb5_free_sam_challenge_2_body`, `krb5_free_sam_response_2`,
`krb5_free_sam_response_2_contents`, `krb5_free_string`, `krb5_free_ticket`,
`krb5_free_tkt_authent`, `krb5_free_unparsed_name`.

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

namespace Krb5.Proof.Inferred2.LibKrb5KrbKfree

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `free_vmac`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_principal`, `krb5_free_checksum_contents`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def free_vmac_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_free_vmac.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_free_vmac.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_free_vmac.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.1

theorem free_vmac_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "free_vmac" ++ prog.globalEnv).lookup "krb5_free_principal" = none)
    (hce0 : enumConst? prog.tags "krb5_free_principal" = none)
    (hcp0 : prog.fnProtos "krb5_free_principal" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_principal" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0))
    (hcl1 : (prog.fnStatics "free_vmac" ++ prog.globalEnv).lookup "krb5_free_checksum_contents" = none)
    (hce1 : enumConst? prog.tags "krb5_free_checksum_contents" = none)
    (hcp1 : prog.fnProtos "krb5_free_checksum_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_checksum_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P1))
    (hcl2 : (prog.fnStatics "free_vmac" ++ prog.globalEnv).lookup "free" = none)
    (hce2 : enumConst? prog.tags "free" = none)
    (hcp2 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P2).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_verifier_mac") "princ" = some (0, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_verifier_mac") "checksum" = some (16, (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))) :
    PCMBodyValid prog cfg ext n "free_vmac" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_free_vmac (free_vmac_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1, gc2⟩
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

/-- `k5_free_algorithm_identifier`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_free_algorithm_identifier_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_k5_free_algorithm_identifier.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_k5_free_algorithm_identifier.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × G0 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_k5_free_algorithm_identifier.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1

theorem k5_free_algorithm_identifier_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_free_algorithm_identifier" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_algorithm_identifier") "algorithm" = some (0, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_algorithm_identifier") "parameters" = some (16, (.typedef "krb5_data" (.structTy "_krb5_data")))) :
    PCMBodyValid prog cfg ext n "k5_free_algorithm_identifier" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_k5_free_algorithm_identifier (k5_free_algorithm_identifier_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, gc0, gc1, gc2⟩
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

/-- `k5_free_kkdcp_message`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_free_kkdcp_message_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_k5_free_kkdcp_message.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_k5_free_kkdcp_message.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × G0 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_k5_free_kkdcp_message.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1

theorem k5_free_kkdcp_message_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_free_kkdcp_message" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_kkdcp_message") "target_domain" = some (16, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_kkdcp_message") "kerb_message" = some (0, (.typedef "krb5_data" (.structTy "_krb5_data")))) :
    PCMBodyValid prog cfg ext n "k5_free_kkdcp_message" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_k5_free_kkdcp_message (k5_free_kkdcp_message_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v0, gc0, gc1, gc2⟩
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

/-- `k5_free_secure_cookie`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_zapfree_pa_data`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_free_secure_cookie_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_k5_free_secure_cookie.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_k5_free_secure_cookie.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_k5_free_secure_cookie.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))) g.2.2.2.2.2.1

theorem k5_free_secure_cookie_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_free_secure_cookie" ++ prog.globalEnv).lookup "k5_zapfree_pa_data" = none)
    (hce0 : enumConst? prog.tags "k5_zapfree_pa_data" = none)
    (hcp0 : prog.fnProtos "k5_zapfree_pa_data" = some ((PCMFnSpec.handed [(.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_zapfree_pa_data" (PCMFnSpec.handed [(.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0))
    (hcl1 : (prog.fnStatics "k5_free_secure_cookie" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_secure_cookie") "data" = some (8, (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))))) :
    PCMBodyValid prog cfg ext n "k5_free_secure_cookie" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_k5_free_secure_cookie (k5_free_secure_cookie_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1⟩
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

/-- `k5_free_spake_factor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`, `zapfree`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_free_spake_factor_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_k5_free_spake_factor.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_k5_free_spake_factor.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val × G0 × G0 × G1 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 4) g.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [Val.null] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.1, ofIntCast IntKind.u64 (if IntKind.u32.signed = true then g.2.2.2.2.2.2.2.1.toInt else (↑g.2.2.2.2.2.2.2.1.toNat : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_k5_free_spake_factor.retTy rv⌝

theorem k5_free_spake_factor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_free_spake_factor" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hcl1 : (prog.fnStatics "k5_free_spake_factor" ++ prog.globalEnv).lookup "zapfree" = none)
    (hce1 : enumConst? prog.tags "zapfree" = none)
    (hcp1 : prog.fnProtos "zapfree" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "zapfree" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "krb5_spake_factor_st") "data" = some (8, (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_data") "length" = some (4, (.int .u32))) :
    PCMBodyValid prog cfg ext n "k5_free_spake_factor" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_k5_free_spake_factor (k5_free_spake_factor_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v2, v1, gc0, gc1, gc2, gc3⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_free_ad_kdcissued`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_checksum_contents`, `krb5_free_principal`, `krb5_free_authdata`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_ad_kdcissued_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ad_kdcissued.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ad_kdcissued.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × G0 × G1 × G2 × G3
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.1] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ad_kdcissued.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))) g.2.2.2.2.2.2.1

theorem krb5_free_ad_kdcissued_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_ad_kdcissued" ++ prog.globalEnv).lookup "krb5_free_checksum_contents" = none)
    (hce0 : enumConst? prog.tags "krb5_free_checksum_contents" = none)
    (hcp0 : prog.fnProtos "krb5_free_checksum_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_checksum_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_ad_kdcissued" ++ prog.globalEnv).lookup "krb5_free_principal" = none)
    (hce1 : enumConst? prog.tags "krb5_free_principal" = none)
    (hcp1 : prog.fnProtos "krb5_free_principal" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_principal" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5_free_ad_kdcissued" ++ prog.globalEnv).lookup "krb5_free_authdata" = none)
    (hce2 : enumConst? prog.tags "krb5_free_authdata" = none)
    (hcp2 : prog.fnProtos "krb5_free_authdata" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P2).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P2).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_authdata" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P2))
    (hcl3 : (prog.fnStatics "krb5_free_ad_kdcissued" ++ prog.globalEnv).lookup "free" = none)
    (hce3 : enumConst? prog.tags "free" = none)
    (hcp3 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P3).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P3).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P3))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_ad_kdcissued") "ad_checksum" = some (0, (.typedef "krb5_checksum" (.structTy "_krb5_checksum"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_ad_kdcissued") "i_principal" = some (24, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_ad_kdcissued") "elements" = some (32, (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))))) :
    PCMBodyValid prog cfg ext n "krb5_free_ad_kdcissued" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ad_kdcissued (krb5_free_ad_kdcissued_inferred_spec prog.tags P0 P1 P2 P3) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, gc0, gc1, gc2, gc3⟩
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

/-- `krb5_free_address`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_address_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_address.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_address.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [g.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_address.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.1

theorem krb5_free_address_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_address" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_address") "contents" = some (16, (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))) :
    PCMBodyValid prog cfg ext n "krb5_free_address" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_address (krb5_free_address_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1⟩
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

/-- `krb5_free_ap_rep`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_ap_rep_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ap_rep.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ap_rep.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [g.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ap_rep.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1

theorem krb5_free_ap_rep_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_ap_rep" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_ap_rep") "enc_part" = some (8, (.typedef "krb5_enc_data" (.structTy "_krb5_enc_data"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_enc_data") "ciphertext" = some (16, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "krb5_free_ap_rep" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ap_rep (krb5_free_ap_rep_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1⟩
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

/-- `krb5_free_ap_rep_enc_part`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_keyblock`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_ap_rep_enc_part_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ap_rep_enc_part.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ap_rep_enc_part.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ap_rep_enc_part.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))) g.2.2.2.2.2.1

theorem krb5_free_ap_rep_enc_part_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_ap_rep_enc_part" ++ prog.globalEnv).lookup "krb5_free_keyblock" = none)
    (hce0 : enumConst? prog.tags "krb5_free_keyblock" = none)
    (hcp0 : prog.fnProtos "krb5_free_keyblock" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_keyblock" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_ap_rep_enc_part" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_ap_rep_enc_part") "subkey" = some (16, (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))) :
    PCMBodyValid prog cfg ext n "krb5_free_ap_rep_enc_part" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ap_rep_enc_part (krb5_free_ap_rep_enc_part_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1⟩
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

/-- `krb5_free_ap_req`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_ticket`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_ap_req_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ap_req.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ap_req.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × G0 × G1 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ap_req.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1

theorem krb5_free_ap_req_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_ap_req" ++ prog.globalEnv).lookup "krb5_free_ticket" = none)
    (hce0 : enumConst? prog.tags "krb5_free_ticket" = none)
    (hcp0 : prog.fnProtos "krb5_free_ticket" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_ticket" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_ap_req" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_ap_req") "ticket" = some (8, (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_ap_req") "authenticator" = some (16, (.typedef "krb5_enc_data" (.structTy "_krb5_enc_data"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_enc_data") "ciphertext" = some (16, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "krb5_free_ap_req" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ap_req (krb5_free_ap_req_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, gc0, gc1, gc2⟩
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

/-- `krb5_free_authenticator`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_authenticator_contents`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_authenticator_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_authenticator.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_authenticator.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_authenticator.retTy rv⌝

theorem krb5_free_authenticator_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_authenticator" ++ prog.globalEnv).lookup "krb5_free_authenticator_contents" = none)
    (hce0 : enumConst? prog.tags "krb5_free_authenticator_contents" = none)
    (hcp0 : prog.fnProtos "krb5_free_authenticator_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_authenticator" (.structTy "_krb5_authenticator")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_authenticator" (.structTy "_krb5_authenticator")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_authenticator" (.structTy "_krb5_authenticator")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_authenticator_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_authenticator" (.structTy "_krb5_authenticator")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_authenticator" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1)) :
    PCMBodyValid prog cfg ext n "krb5_free_authenticator" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_authenticator (krb5_free_authenticator_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `krb5_free_authenticator_contents`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_checksum`, `krb5_free_principal`, `krb5_free_keyblock`, `krb5_free_authdata`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_authenticator_contents_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_authenticator_contents.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_authenticator_contents.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × Val × Val × Val × G0 × G1 × G2 × G3
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 8) (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.1 ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 16) (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum"))) g.2.2.2.2.2.1 ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 32) (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))) g.2.2.2.2.2.2.1 ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 48) (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.1] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_authenticator_contents.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 16) (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 32) (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 48) (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))

theorem krb5_free_authenticator_contents_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_authenticator_contents" ++ prog.globalEnv).lookup "krb5_free_checksum" = none)
    (hce0 : enumConst? prog.tags "krb5_free_checksum" = none)
    (hcp0 : prog.fnProtos "krb5_free_checksum" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_checksum" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_authenticator_contents" ++ prog.globalEnv).lookup "krb5_free_principal" = none)
    (hce1 : enumConst? prog.tags "krb5_free_principal" = none)
    (hcp1 : prog.fnProtos "krb5_free_principal" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_principal" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5_free_authenticator_contents" ++ prog.globalEnv).lookup "krb5_free_keyblock" = none)
    (hce2 : enumConst? prog.tags "krb5_free_keyblock" = none)
    (hcp2 : prog.fnProtos "krb5_free_keyblock" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P2).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P2).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_keyblock" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P2))
    (hcl3 : (prog.fnStatics "krb5_free_authenticator_contents" ++ prog.globalEnv).lookup "krb5_free_authdata" = none)
    (hce3 : enumConst? prog.tags "krb5_free_authdata" = none)
    (hcp3 : prog.fnProtos "krb5_free_authdata" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P3).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P3).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_authdata" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P3))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_authenticator") "checksum" = some (16, (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_authenticator") "client" = some (8, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_authenticator") "subkey" = some (32, (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_authenticator") "authorization_data" = some (48, (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))))) :
    PCMBodyValid prog cfg ext n "krb5_free_authenticator_contents" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_authenticator_contents (krb5_free_authenticator_contents_inferred_spec prog.tags P0 P1 P2 P3) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v1, v0, v2, v3, gc0, gc1, gc2, gc3⟩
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

/-- `krb5_free_checksum`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_checksum_contents`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_checksum_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_checksum.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_checksum.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_checksum.retTy rv⌝

theorem krb5_free_checksum_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_checksum" ++ prog.globalEnv).lookup "krb5_free_checksum_contents" = none)
    (hce0 : enumConst? prog.tags "krb5_free_checksum_contents" = none)
    (hcp0 : prog.fnProtos "krb5_free_checksum_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_checksum_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_checksum" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1)) :
    PCMBodyValid prog cfg ext n "krb5_free_checksum" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_checksum (krb5_free_checksum_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `krb5_free_checksum_contents`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_checksum_contents_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_checksum_contents.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_checksum_contents.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.int .u32) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 16) (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2 [g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_checksum_contents.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.int .u32) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 16) (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))

theorem krb5_free_checksum_contents_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_checksum_contents" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_checksum") "contents" = some (16, (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_checksum") "length" = some (8, (.int .u32))) :
    PCMBodyValid prog cfg ext n "krb5_free_checksum_contents" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_checksum_contents (krb5_free_checksum_contents_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, gc0⟩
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

/-- `krb5_free_cred`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_tickets`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_cred_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_cred.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_cred.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × G0 × G1 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_cred.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1

theorem krb5_free_cred_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_cred" ++ prog.globalEnv).lookup "krb5_free_tickets" = none)
    (hce0 : enumConst? prog.tags "krb5_free_tickets" = none)
    (hcp0 : prog.fnProtos "krb5_free_tickets" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_tickets" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_cred" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_cred") "tickets" = some (8, (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_cred") "enc_part" = some (16, (.typedef "krb5_enc_data" (.structTy "_krb5_enc_data"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_enc_data") "ciphertext" = some (16, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "krb5_free_cred" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_cred (krb5_free_cred_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, gc0, gc1, gc2⟩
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

/-- `krb5_free_cred_contents`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_principal`, `krb5_free_keyblock_contents`, `free`, `krb5_free_addresses`, `krb5_free_authdata`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_cred_contents_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) {G4 : Type} (P4 : G4 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_cred_contents.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_cred_contents.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × Val × Val × Val × Val × Val × G0 × G0 × G1 × G2 × G2 × G3 × G4
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 8) (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.1 ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 16) (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.1 ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 72) (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))) g.2.2.2.2.2.2.1 ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 88) (.ptr (.int .i8)) g.2.2.2.2.2.2.2.1 ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 104) (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.1 ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 112) (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))) g.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 24) : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.1] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.1] ∗
    P4 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_cred_contents.retTy rv⌝

theorem krb5_free_cred_contents_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp} {G4 : Type} {P4 : G4 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_cred_contents" ++ prog.globalEnv).lookup "krb5_free_principal" = none)
    (hce0 : enumConst? prog.tags "krb5_free_principal" = none)
    (hcp0 : prog.fnProtos "krb5_free_principal" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_principal" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_cred_contents" ++ prog.globalEnv).lookup "krb5_free_keyblock_contents" = none)
    (hce1 : enumConst? prog.tags "krb5_free_keyblock_contents" = none)
    (hcp1 : prog.fnProtos "krb5_free_keyblock_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_keyblock_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5_free_cred_contents" ++ prog.globalEnv).lookup "free" = none)
    (hce2 : enumConst? prog.tags "free" = none)
    (hcp2 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P2).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P2))
    (hcl3 : (prog.fnStatics "krb5_free_cred_contents" ++ prog.globalEnv).lookup "krb5_free_addresses" = none)
    (hce3 : enumConst? prog.tags "krb5_free_addresses" = none)
    (hcp3 : prog.fnProtos "krb5_free_addresses" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P3).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P3).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_addresses" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P3))
    (hcl4 : (prog.fnStatics "krb5_free_cred_contents" ++ prog.globalEnv).lookup "krb5_free_authdata" = none)
    (hce4 : enumConst? prog.tags "krb5_free_authdata" = none)
    (hcp4 : prog.fnProtos "krb5_free_authdata" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P4).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P4).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P4).variadic))
    (hcv4 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_authdata" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P4))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_creds") "client" = some (8, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_creds") "server" = some (16, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_creds") "keyblock" = some (24, (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_creds") "ticket" = some (80, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl5 : fieldLayout? prog.tags (.structTy "_krb5_creds") "second_ticket" = some (96, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl6 : fieldLayout? prog.tags (.structTy "_krb5_creds") "addresses" = some (72, (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))))
    (hfl7 : fieldLayout? prog.tags (.structTy "_krb5_creds") "authdata" = some (112, (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))))) :
    PCMBodyValid prog cfg ext n "krb5_free_cred_contents" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_cred_contents (krb5_free_cred_contents_inferred_spec prog.tags P0 P1 P2 P3 P4) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  have _hcv4 := hcv4 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, v1, v4, v2, v3, v5, gc0, gc1, gc2, gc3, gc4, gc5, gc6⟩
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

/-- `krb5_free_creds`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_cred_contents`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_creds_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_creds.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_creds.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_creds.retTy rv⌝

theorem krb5_free_creds_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_creds" ++ prog.globalEnv).lookup "krb5_free_cred_contents" = none)
    (hce0 : enumConst? prog.tags "krb5_free_cred_contents" = none)
    (hcp0 : prog.fnProtos "krb5_free_cred_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_creds" (.structTy "_krb5_creds")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_creds" (.structTy "_krb5_creds")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_creds" (.structTy "_krb5_creds")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_cred_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_creds" (.structTy "_krb5_creds")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_creds" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1)) :
    PCMBodyValid prog cfg ext n "krb5_free_creds" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_creds (krb5_free_creds_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `krb5_free_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_data_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_data.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_data.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [g.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_data.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1

theorem krb5_free_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_data" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "krb5_free_data" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_data (krb5_free_data_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1⟩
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

/-- `krb5_free_data_contents`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_data_contents_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_data_contents.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_data_contents.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 4) (.int .u32) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 8) (.ptr (.int .i8)) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2 [g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_data_contents.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 4) (.int .u32) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.ptr (.int .i8))

theorem krb5_free_data_contents_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_data_contents" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_data") "length" = some (4, (.int .u32))) :
    PCMBodyValid prog cfg ext n "krb5_free_data_contents" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_data_contents (krb5_free_data_contents_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, gc0⟩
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

/-- `krb5_free_enc_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_data_contents`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_enc_data_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_data.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_data.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_data.retTy rv⌝

theorem krb5_free_enc_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_enc_data" ++ prog.globalEnv).lookup "krb5_free_data_contents" = none)
    (hce0 : enumConst? prog.tags "krb5_free_data_contents" = none)
    (hcp0 : prog.fnProtos "krb5_free_data_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_data_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_enc_data" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_enc_data") "ciphertext" = some (16, (.typedef "krb5_data" (.structTy "_krb5_data")))) :
    PCMBodyValid prog cfg ext n "krb5_free_enc_data" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_data (krb5_free_enc_data_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `krb5_free_enc_kdc_rep_part`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_keyblock`, `krb5_free_last_req`, `krb5_free_principal`, `krb5_free_addresses`, `krb5_free_pa_data`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_enc_kdc_rep_part_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) {G4 : Type} (P4 : G4 → List Val → PProp) {G5 : Type} (P5 : G5 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_kdc_rep_part.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_kdc_rep_part.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × Val × Val × G0 × G1 × G2 × G3 × G4 × G5
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_last_req_entry" (.structTy "_krb5_last_req_entry")))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 56) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 72) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))) g.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.1] ∗
    P4 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.1] ∗
    P5 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_kdc_rep_part.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_last_req_entry" (.structTy "_krb5_last_req_entry")))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 56) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 72) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))) g.2.2.2.2.2.2.2.2.2.1

theorem krb5_free_enc_kdc_rep_part_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp} {G4 : Type} {P4 : G4 → List Val → PProp} {G5 : Type} {P5 : G5 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_enc_kdc_rep_part" ++ prog.globalEnv).lookup "krb5_free_keyblock" = none)
    (hce0 : enumConst? prog.tags "krb5_free_keyblock" = none)
    (hcp0 : prog.fnProtos "krb5_free_keyblock" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_keyblock" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_enc_kdc_rep_part" ++ prog.globalEnv).lookup "krb5_free_last_req" = none)
    (hce1 : enumConst? prog.tags "krb5_free_last_req" = none)
    (hcp1 : prog.fnProtos "krb5_free_last_req" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_last_req_entry" (.structTy "_krb5_last_req_entry"))))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_last_req_entry" (.structTy "_krb5_last_req_entry"))))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_last_req_entry" (.structTy "_krb5_last_req_entry"))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_last_req" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_last_req_entry" (.structTy "_krb5_last_req_entry"))))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5_free_enc_kdc_rep_part" ++ prog.globalEnv).lookup "krb5_free_principal" = none)
    (hce2 : enumConst? prog.tags "krb5_free_principal" = none)
    (hcp2 : prog.fnProtos "krb5_free_principal" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P2).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P2).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_principal" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P2))
    (hcl3 : (prog.fnStatics "krb5_free_enc_kdc_rep_part" ++ prog.globalEnv).lookup "krb5_free_addresses" = none)
    (hce3 : enumConst? prog.tags "krb5_free_addresses" = none)
    (hcp3 : prog.fnProtos "krb5_free_addresses" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P3).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P3).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_addresses" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P3))
    (hcl4 : (prog.fnStatics "krb5_free_enc_kdc_rep_part" ++ prog.globalEnv).lookup "krb5_free_pa_data" = none)
    (hce4 : enumConst? prog.tags "krb5_free_pa_data" = none)
    (hcp4 : prog.fnProtos "krb5_free_pa_data" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P4).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P4).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P4).variadic))
    (hcv4 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_pa_data" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P4))
    (hcl5 : (prog.fnStatics "krb5_free_enc_kdc_rep_part" ++ prog.globalEnv).lookup "free" = none)
    (hce5 : enumConst? prog.tags "free" = none)
    (hcp5 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P5).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P5).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P5).variadic))
    (hcv5 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P5))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_enc_kdc_rep_part") "session" = some (8, (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_enc_kdc_rep_part") "last_req" = some (16, (.ptr (.ptr (.typedef "krb5_last_req_entry" (.structTy "_krb5_last_req_entry"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_enc_kdc_rep_part") "server" = some (56, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_enc_kdc_rep_part") "caddrs" = some (64, (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_enc_kdc_rep_part") "enc_padata" = some (72, (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))))) :
    PCMBodyValid prog cfg ext n "krb5_free_enc_kdc_rep_part" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_kdc_rep_part (krb5_free_enc_kdc_rep_part_inferred_spec prog.tags P0 P1 P2 P3 P4 P5) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  have _hcv4 := hcv4 n
  have _hcv5 := hcv5 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, v2, v3, v4, gc0, gc1, gc2, gc3, gc4, gc5⟩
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

/-- `krb5_free_enc_sam_response_enc_2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_enc_sam_response_enc_2_contents`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_enc_sam_response_enc_2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_sam_response_enc_2.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_sam_response_enc_2.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_sam_response_enc_2.retTy rv⌝

theorem krb5_free_enc_sam_response_enc_2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_enc_sam_response_enc_2" ++ prog.globalEnv).lookup "krb5_free_enc_sam_response_enc_2_contents" = none)
    (hce0 : enumConst? prog.tags "krb5_free_enc_sam_response_enc_2_contents" = none)
    (hcp0 : prog.fnProtos "krb5_free_enc_sam_response_enc_2_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_enc_sam_response_enc_2" (.structTy "_krb5_enc_sam_response_enc_2")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_enc_sam_response_enc_2" (.structTy "_krb5_enc_sam_response_enc_2")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_enc_sam_response_enc_2" (.structTy "_krb5_enc_sam_response_enc_2")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_enc_sam_response_enc_2_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_enc_sam_response_enc_2" (.structTy "_krb5_enc_sam_response_enc_2")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_enc_sam_response_enc_2" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1)) :
    PCMBodyValid prog cfg ext n "krb5_free_enc_sam_response_enc_2" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_sam_response_enc_2 (krb5_free_enc_sam_response_enc_2_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `krb5_free_enc_sam_response_enc_2_contents`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_data_contents`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_enc_sam_response_enc_2_contents_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_sam_response_enc_2_contents.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_sam_response_enc_2_contents.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_sam_response_enc_2_contents.retTy rv⌝

theorem krb5_free_enc_sam_response_enc_2_contents_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_enc_sam_response_enc_2_contents" ++ prog.globalEnv).lookup "krb5_free_data_contents" = none)
    (hce0 : enumConst? prog.tags "krb5_free_data_contents" = none)
    (hcp0 : prog.fnProtos "krb5_free_data_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_data_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_enc_sam_response_enc_2") "sam_sad" = some (8, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "krb5_free_enc_sam_response_enc_2_contents" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_sam_response_enc_2_contents (krb5_free_enc_sam_response_enc_2_contents_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0⟩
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

/-- `krb5_free_enc_tkt_part`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_keyblock`, `krb5_free_principal`, `free`, `krb5_free_addresses`, `krb5_free_authdata`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_enc_tkt_part_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) {G4 : Type} (P4 : G4 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_tkt_part.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_tkt_part.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × Val × Val × G0 × G1 × G2 × G3 × G4 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 72) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))) g.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.1] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.1] ∗
    P4 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_tkt_part.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 72) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))) g.2.2.2.2.2.2.2.2.2.1

theorem krb5_free_enc_tkt_part_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp} {G4 : Type} {P4 : G4 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_enc_tkt_part" ++ prog.globalEnv).lookup "krb5_free_keyblock" = none)
    (hce0 : enumConst? prog.tags "krb5_free_keyblock" = none)
    (hcp0 : prog.fnProtos "krb5_free_keyblock" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_keyblock" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_enc_tkt_part" ++ prog.globalEnv).lookup "krb5_free_principal" = none)
    (hce1 : enumConst? prog.tags "krb5_free_principal" = none)
    (hcp1 : prog.fnProtos "krb5_free_principal" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_principal" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5_free_enc_tkt_part" ++ prog.globalEnv).lookup "free" = none)
    (hce2 : enumConst? prog.tags "free" = none)
    (hcp2 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P2).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P2))
    (hcl3 : (prog.fnStatics "krb5_free_enc_tkt_part" ++ prog.globalEnv).lookup "krb5_free_addresses" = none)
    (hce3 : enumConst? prog.tags "krb5_free_addresses" = none)
    (hcp3 : prog.fnProtos "krb5_free_addresses" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P3).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P3).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_addresses" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P3))
    (hcl4 : (prog.fnStatics "krb5_free_enc_tkt_part" ++ prog.globalEnv).lookup "krb5_free_authdata" = none)
    (hce4 : enumConst? prog.tags "krb5_free_authdata" = none)
    (hcp4 : prog.fnProtos "krb5_free_authdata" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P4).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P4).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P4).variadic))
    (hcv4 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_authdata" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P4))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_enc_tkt_part") "session" = some (8, (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_enc_tkt_part") "client" = some (16, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_enc_tkt_part") "transited" = some (24, (.typedef "krb5_transited" (.structTy "_krb5_transited"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_transited") "tr_contents" = some (8, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl5 : fieldLayout? prog.tags (.structTy "_krb5_enc_tkt_part") "caddrs" = some (64, (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))))
    (hfl6 : fieldLayout? prog.tags (.structTy "_krb5_enc_tkt_part") "authorization_data" = some (72, (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))))) :
    PCMBodyValid prog cfg ext n "krb5_free_enc_tkt_part" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_enc_tkt_part (krb5_free_enc_tkt_part_inferred_spec prog.tags P0 P1 P2 P3 P4) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  have _hcv4 := hcv4 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, v2, v3, v4, gc0, gc1, gc2, gc3, gc4, gc5⟩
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

/-- `krb5_free_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_principal`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_error_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_error.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_error.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × Val × G0 × G0 × G1 × G1 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_error.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.1

theorem krb5_free_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_error" ++ prog.globalEnv).lookup "krb5_free_principal" = none)
    (hce0 : enumConst? prog.tags "krb5_free_principal" = none)
    (hcp0 : prog.fnProtos "krb5_free_principal" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_principal" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_error" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_error") "client" = some (24, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_error") "server" = some (32, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_error") "text" = some (40, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_error") "e_data" = some (56, (.typedef "krb5_data" (.structTy "_krb5_data")))) :
    PCMBodyValid prog cfg ext n "krb5_free_error" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_error (krb5_free_error_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, v2, v3, gc0, gc1, gc2, gc3, gc4⟩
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

/-- `krb5_free_fast_armor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_data_contents`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_fast_armor_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_fast_armor.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_fast_armor.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_fast_armor.retTy rv⌝

theorem krb5_free_fast_armor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_fast_armor" ++ prog.globalEnv).lookup "krb5_free_data_contents" = none)
    (hce0 : enumConst? prog.tags "krb5_free_data_contents" = none)
    (hcp0 : prog.fnProtos "krb5_free_data_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_data_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_fast_armor" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_fast_armor") "armor_value" = some (8, (.typedef "krb5_data" (.structTy "_krb5_data")))) :
    PCMBodyValid prog cfg ext n "krb5_free_fast_armor" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_fast_armor (krb5_free_fast_armor_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `krb5_free_fast_finished`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_principal`, `krb5_free_checksum_contents`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_fast_finished_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_fast_finished.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_fast_finished.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_fast_finished.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.1

theorem krb5_free_fast_finished_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_fast_finished" ++ prog.globalEnv).lookup "krb5_free_principal" = none)
    (hce0 : enumConst? prog.tags "krb5_free_principal" = none)
    (hcp0 : prog.fnProtos "krb5_free_principal" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_principal" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_fast_finished" ++ prog.globalEnv).lookup "krb5_free_checksum_contents" = none)
    (hce1 : enumConst? prog.tags "krb5_free_checksum_contents" = none)
    (hcp1 : prog.fnProtos "krb5_free_checksum_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_checksum_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5_free_fast_finished" ++ prog.globalEnv).lookup "free" = none)
    (hce2 : enumConst? prog.tags "free" = none)
    (hcp2 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P2).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_fast_finished") "client" = some (8, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_fast_finished") "ticket_checksum" = some (16, (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))) :
    PCMBodyValid prog cfg ext n "krb5_free_fast_finished" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_fast_finished (krb5_free_fast_finished_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1, gc2⟩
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

/-- `krb5_free_fast_req`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_kdc_req`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_fast_req_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_fast_req.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_fast_req.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req"))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_fast_req.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req"))) g.2.2.2.2.2.1

theorem krb5_free_fast_req_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_fast_req" ++ prog.globalEnv).lookup "krb5_free_kdc_req" = none)
    (hce0 : enumConst? prog.tags "krb5_free_kdc_req" = none)
    (hcp0 : prog.fnProtos "krb5_free_kdc_req" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_kdc_req" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_fast_req" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_fast_req") "req_body" = some (8, (.ptr (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req"))))) :
    PCMBodyValid prog cfg ext n "krb5_free_fast_req" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_fast_req (krb5_free_fast_req_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1⟩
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

/-- `krb5_free_fast_response`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_pa_data`, `krb5_free_fast_finished`, `krb5_free_keyblock`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_fast_response_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_fast_response.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_fast_response.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × G0 × G1 × G2 × G3
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.typedef "krb5_fast_finished" (.structTy "_krb5_fast_finished"))) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.1] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_fast_response.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.typedef "krb5_fast_finished" (.structTy "_krb5_fast_finished"))) g.2.2.2.2.2.2.2.1

theorem krb5_free_fast_response_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_fast_response" ++ prog.globalEnv).lookup "krb5_free_pa_data" = none)
    (hce0 : enumConst? prog.tags "krb5_free_pa_data" = none)
    (hcp0 : prog.fnProtos "krb5_free_pa_data" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_pa_data" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_fast_response" ++ prog.globalEnv).lookup "krb5_free_fast_finished" = none)
    (hce1 : enumConst? prog.tags "krb5_free_fast_finished" = none)
    (hcp1 : prog.fnProtos "krb5_free_fast_finished" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_fast_finished" (.structTy "_krb5_fast_finished")))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_fast_finished" (.structTy "_krb5_fast_finished")))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_fast_finished" (.structTy "_krb5_fast_finished")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_fast_finished" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_fast_finished" (.structTy "_krb5_fast_finished")))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5_free_fast_response" ++ prog.globalEnv).lookup "krb5_free_keyblock" = none)
    (hce2 : enumConst? prog.tags "krb5_free_keyblock" = none)
    (hcp2 : prog.fnProtos "krb5_free_keyblock" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P2).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P2).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_keyblock" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P2))
    (hcl3 : (prog.fnStatics "krb5_free_fast_response" ++ prog.globalEnv).lookup "free" = none)
    (hce3 : enumConst? prog.tags "free" = none)
    (hcp3 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P3).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P3).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P3))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_fast_response") "padata" = some (8, (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_fast_response") "finished" = some (24, (.ptr (.typedef "krb5_fast_finished" (.structTy "_krb5_fast_finished")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_fast_response") "strengthen_key" = some (16, (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))) :
    PCMBodyValid prog cfg ext n "krb5_free_fast_response" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_fast_response (krb5_free_fast_response_inferred_spec prog.tags P0 P1 P2 P3) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2, v1, gc0, gc1, gc2, gc3⟩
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

/-- `krb5_free_iakerb_finished`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_checksum_contents`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_iakerb_finished_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_iakerb_finished.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_iakerb_finished.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_iakerb_finished.retTy rv⌝

theorem krb5_free_iakerb_finished_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_iakerb_finished" ++ prog.globalEnv).lookup "krb5_free_checksum_contents" = none)
    (hce0 : enumConst? prog.tags "krb5_free_checksum_contents" = none)
    (hcp0 : prog.fnProtos "krb5_free_checksum_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_checksum_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_iakerb_finished" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_iakerb_finished") "checksum" = some (0, (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))) :
    PCMBodyValid prog cfg ext n "krb5_free_iakerb_finished" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_iakerb_finished (krb5_free_iakerb_finished_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `krb5_free_iakerb_header`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_data_contents`, `krb5_free_data`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_iakerb_header_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_iakerb_header.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_iakerb_header.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_iakerb_header.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))) g.2.2.2.2.2.1

theorem krb5_free_iakerb_header_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_iakerb_header" ++ prog.globalEnv).lookup "krb5_free_data_contents" = none)
    (hce0 : enumConst? prog.tags "krb5_free_data_contents" = none)
    (hcp0 : prog.fnProtos "krb5_free_data_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_data_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_iakerb_header" ++ prog.globalEnv).lookup "krb5_free_data" = none)
    (hce1 : enumConst? prog.tags "krb5_free_data" = none)
    (hcp1 : prog.fnProtos "krb5_free_data" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_data" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5_free_iakerb_header" ++ prog.globalEnv).lookup "free" = none)
    (hce2 : enumConst? prog.tags "free" = none)
    (hcp2 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P2).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_iakerb_header") "target_realm" = some (0, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_iakerb_header") "cookie" = some (16, (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))))) :
    PCMBodyValid prog cfg ext n "krb5_free_iakerb_header" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_iakerb_header (krb5_free_iakerb_header_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1, gc2⟩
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

/-- `krb5_free_kdc_rep`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_pa_data`, `krb5_free_principal`, `krb5_free_ticket`, `free`, `krb5_free_enc_kdc_rep_part`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_kdc_rep_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) {G4 : Type} (P4 : G4 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_kdc_rep.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_kdc_rep.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × Val × Val × G0 × G1 × G2 × G3 × G4 × G3
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 56) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.ptr (.typedef "krb5_enc_kdc_rep_part" (.structTy "_krb5_enc_kdc_rep_part"))) g.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.1] ∗
    P4 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.1] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_kdc_rep.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 56) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.ptr (.typedef "krb5_enc_kdc_rep_part" (.structTy "_krb5_enc_kdc_rep_part"))) g.2.2.2.2.2.2.2.2.2.1

theorem krb5_free_kdc_rep_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp} {G4 : Type} {P4 : G4 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_kdc_rep" ++ prog.globalEnv).lookup "krb5_free_pa_data" = none)
    (hce0 : enumConst? prog.tags "krb5_free_pa_data" = none)
    (hcp0 : prog.fnProtos "krb5_free_pa_data" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_pa_data" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_kdc_rep" ++ prog.globalEnv).lookup "krb5_free_principal" = none)
    (hce1 : enumConst? prog.tags "krb5_free_principal" = none)
    (hcp1 : prog.fnProtos "krb5_free_principal" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_principal" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5_free_kdc_rep" ++ prog.globalEnv).lookup "krb5_free_ticket" = none)
    (hce2 : enumConst? prog.tags "krb5_free_ticket" = none)
    (hcp2 : prog.fnProtos "krb5_free_ticket" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))] false .void P2).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))] false .void P2).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_ticket" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))] false .void P2))
    (hcl3 : (prog.fnStatics "krb5_free_kdc_rep" ++ prog.globalEnv).lookup "free" = none)
    (hce3 : enumConst? prog.tags "free" = none)
    (hcp3 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P3).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P3).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P3))
    (hcl4 : (prog.fnStatics "krb5_free_kdc_rep" ++ prog.globalEnv).lookup "krb5_free_enc_kdc_rep_part" = none)
    (hce4 : enumConst? prog.tags "krb5_free_enc_kdc_rep_part" = none)
    (hcp4 : prog.fnProtos "krb5_free_enc_kdc_rep_part" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_enc_kdc_rep_part" (.structTy "_krb5_enc_kdc_rep_part")))] false .void P4).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_enc_kdc_rep_part" (.structTy "_krb5_enc_kdc_rep_part")))] false .void P4).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_enc_kdc_rep_part" (.structTy "_krb5_enc_kdc_rep_part")))] false .void P4).variadic))
    (hcv4 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_enc_kdc_rep_part" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_enc_kdc_rep_part" (.structTy "_krb5_enc_kdc_rep_part")))] false .void P4))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_kdc_rep") "padata" = some (8, (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_kdc_rep") "client" = some (16, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_kdc_rep") "ticket" = some (24, (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_kdc_rep") "enc_part" = some (32, (.typedef "krb5_enc_data" (.structTy "_krb5_enc_data"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_enc_data") "ciphertext" = some (16, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl5 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl6 : fieldLayout? prog.tags (.structTy "_krb5_kdc_rep") "enc_part2" = some (64, (.ptr (.typedef "krb5_enc_kdc_rep_part" (.structTy "_krb5_enc_kdc_rep_part"))))) :
    PCMBodyValid prog cfg ext n "krb5_free_kdc_rep" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_kdc_rep (krb5_free_kdc_rep_inferred_spec prog.tags P0 P1 P2 P3 P4) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  have _hcv4 := hcv4 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, v2, v3, v4, gc0, gc1, gc2, gc3, gc4, gc5⟩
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

/-- `krb5_free_kdc_req`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_pa_data`, `krb5_free_principal`, `free`, `krb5_free_addresses`, `krb5_free_authdata`, `krb5_free_tickets`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_kdc_req_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) {G4 : Type} (P4 : G4 → List Val → PProp) {G5 : Type} (P5 : G5 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_kdc_req.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_kdc_req.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × Val × Val × Val × Val × Val × G0 × G1 × G1 × G2 × G3 × G2 × G4 × G5 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 120 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.ptr (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 72) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 104) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 112) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 120) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))) g.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.1] ∗
    P3 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.2.2.2.2.1] ∗
    P4 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.2.2.1] ∗
    P5 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_kdc_req.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 64) g.2.2.2.2.1 (.ptr (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 72) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 104) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 112) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata")))) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 120) g.2.2.2.2.1 (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))) g.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem krb5_free_kdc_req_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp} {G4 : Type} {P4 : G4 → List Val → PProp} {G5 : Type} {P5 : G5 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_kdc_req" ++ prog.globalEnv).lookup "krb5_free_pa_data" = none)
    (hce0 : enumConst? prog.tags "krb5_free_pa_data" = none)
    (hcp0 : prog.fnProtos "krb5_free_pa_data" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_pa_data" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_kdc_req" ++ prog.globalEnv).lookup "krb5_free_principal" = none)
    (hce1 : enumConst? prog.tags "krb5_free_principal" = none)
    (hcp1 : prog.fnProtos "krb5_free_principal" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_principal" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5_free_kdc_req" ++ prog.globalEnv).lookup "free" = none)
    (hce2 : enumConst? prog.tags "free" = none)
    (hcp2 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P2).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P2))
    (hcl3 : (prog.fnStatics "krb5_free_kdc_req" ++ prog.globalEnv).lookup "krb5_free_addresses" = none)
    (hce3 : enumConst? prog.tags "krb5_free_addresses" = none)
    (hcp3 : prog.fnProtos "krb5_free_addresses" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P3).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P3).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_addresses" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))] false .void P3))
    (hcl4 : (prog.fnStatics "krb5_free_kdc_req" ++ prog.globalEnv).lookup "krb5_free_authdata" = none)
    (hce4 : enumConst? prog.tags "krb5_free_authdata" = none)
    (hcp4 : prog.fnProtos "krb5_free_authdata" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P4).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P4).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P4).variadic))
    (hcv4 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_authdata" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))] false .void P4))
    (hcl5 : (prog.fnStatics "krb5_free_kdc_req" ++ prog.globalEnv).lookup "krb5_free_tickets" = none)
    (hce5 : enumConst? prog.tags "krb5_free_tickets" = none)
    (hcp5 : prog.fnProtos "krb5_free_tickets" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))] false .void P5).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))] false .void P5).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))] false .void P5).variadic))
    (hcv5 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_tickets" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))))] false .void P5))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_kdc_req") "padata" = some (8, (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_kdc_req") "client" = some (24, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_kdc_req") "server" = some (32, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_kdc_req") "ktype" = some (64, (.ptr (.typedef "krb5_enctype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_kdc_req") "addresses" = some (72, (.ptr (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))))
    (hfl5 : fieldLayout? prog.tags (.structTy "_krb5_kdc_req") "authorization_data" = some (80, (.typedef "krb5_enc_data" (.structTy "_krb5_enc_data"))))
    (hfl6 : fieldLayout? prog.tags (.structTy "_krb5_enc_data") "ciphertext" = some (16, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl7 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl8 : fieldLayout? prog.tags (.structTy "_krb5_kdc_req") "unenc_authdata" = some (112, (.ptr (.ptr (.typedef "krb5_authdata" (.structTy "_krb5_authdata"))))))
    (hfl9 : fieldLayout? prog.tags (.structTy "_krb5_kdc_req") "second_ticket" = some (120, (.ptr (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))))) :
    PCMBodyValid prog cfg ext n "krb5_free_kdc_req" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_kdc_req (krb5_free_kdc_req_inferred_spec prog.tags P0 P1 P2 P3 P4 P5) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  have _hcv4 := hcv4 n
  have _hcv5 := hcv5 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, v2, v3, v4, v5, v6, v7, gc0, gc1, gc2, gc3, gc4, gc5, gc6, gc7, gc8⟩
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

/-- `krb5_free_keyblock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5int_c_free_keyblock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_keyblock_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_keyblock.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_keyblock.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_keyblock.retTy rv⌝

theorem krb5_free_keyblock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_keyblock" ++ prog.globalEnv).lookup "krb5int_c_free_keyblock" = none)
    (hce0 : enumConst? prog.tags "krb5int_c_free_keyblock" = none)
    (hcp0 : prog.fnProtos "krb5int_c_free_keyblock" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5int_c_free_keyblock" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0)) :
    PCMBodyValid prog cfg ext n "krb5_free_keyblock" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_keyblock (krb5_free_keyblock_inferred_spec prog.tags P0) := by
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

/-- `krb5_free_keyblock_contents`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5int_c_free_keyblock_contents`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_keyblock_contents_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_keyblock_contents.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_keyblock_contents.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_keyblock_contents.retTy rv⌝

theorem krb5_free_keyblock_contents_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_keyblock_contents" ++ prog.globalEnv).lookup "krb5int_c_free_keyblock_contents" = none)
    (hce0 : enumConst? prog.tags "krb5int_c_free_keyblock_contents" = none)
    (hcp0 : prog.fnProtos "krb5int_c_free_keyblock_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5int_c_free_keyblock_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock")))] false .void P0)) :
    PCMBodyValid prog cfg ext n "krb5_free_keyblock_contents" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_keyblock_contents (krb5_free_keyblock_contents_inferred_spec prog.tags P0) := by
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

/-- `krb5_free_octet_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_octet_data_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_octet_data.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_octet_data.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [g.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_octet_data.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.1

theorem krb5_free_octet_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_octet_data" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_octet_data") "data" = some (8, (.ptr (.typedef "krb5_octet" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))) :
    PCMBodyValid prog cfg ext n "krb5_free_octet_data" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_octet_data (krb5_free_octet_data_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1⟩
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

/-- `krb5_free_pa_enc_ts`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_pa_enc_ts_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_pa_enc_ts.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_pa_enc_ts.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_pa_enc_ts.retTy rv⌝

theorem krb5_free_pa_enc_ts_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_pa_enc_ts" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "krb5_free_pa_enc_ts" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_pa_enc_ts (krb5_free_pa_enc_ts_inferred_spec prog.tags P0) := by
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

/-- `krb5_free_pa_for_user`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_principal`, `krb5_free_checksum_contents`, `krb5_free_data_contents`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_pa_for_user_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_pa_for_user.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_pa_for_user.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × G0 × G1 × G2 × G3
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))] ∗
    P2 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 32) : Int))] ∗
    P3 g.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_pa_for_user.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))

theorem krb5_free_pa_for_user_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_pa_for_user" ++ prog.globalEnv).lookup "krb5_free_principal" = none)
    (hce0 : enumConst? prog.tags "krb5_free_principal" = none)
    (hcp0 : prog.fnProtos "krb5_free_principal" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_principal" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_pa_for_user" ++ prog.globalEnv).lookup "krb5_free_checksum_contents" = none)
    (hce1 : enumConst? prog.tags "krb5_free_checksum_contents" = none)
    (hcp1 : prog.fnProtos "krb5_free_checksum_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_checksum_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5_free_pa_for_user" ++ prog.globalEnv).lookup "krb5_free_data_contents" = none)
    (hce2 : enumConst? prog.tags "krb5_free_data_contents" = none)
    (hcp2 : prog.fnProtos "krb5_free_data_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P2).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P2).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_data_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P2))
    (hcl3 : (prog.fnStatics "krb5_free_pa_for_user" ++ prog.globalEnv).lookup "free" = none)
    (hce3 : enumConst? prog.tags "free" = none)
    (hcp3 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P3).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P3).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P3))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_pa_for_user") "user" = some (0, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_pa_for_user") "cksum" = some (8, (.typedef "krb5_checksum" (.structTy "_krb5_checksum"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_pa_for_user") "auth_package" = some (32, (.typedef "krb5_data" (.structTy "_krb5_data")))) :
    PCMBodyValid prog cfg ext n "krb5_free_pa_for_user" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_pa_for_user (krb5_free_pa_for_user_inferred_spec prog.tags P0 P1 P2 P3) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, gc0, gc1, gc2, gc3⟩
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

/-- `krb5_free_pa_pac_req`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_pa_pac_req_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_pa_pac_req.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_pa_pac_req.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_pa_pac_req.retTy rv⌝

theorem krb5_free_pa_pac_req_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_pa_pac_req" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "krb5_free_pa_pac_req" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_pa_pac_req (krb5_free_pa_pac_req_inferred_spec prog.tags P0) := by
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

/-- `krb5_free_pa_s4u_x509_user`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_s4u_userid_contents`, `krb5_free_checksum_contents`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_pa_s4u_x509_user_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_pa_s4u_x509_user.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_pa_s4u_x509_user.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 0) : Int))] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 40) : Int))] ∗
    P2 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_pa_s4u_x509_user.retTy rv⌝

theorem krb5_free_pa_s4u_x509_user_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_pa_s4u_x509_user" ++ prog.globalEnv).lookup "krb5_free_s4u_userid_contents" = none)
    (hce0 : enumConst? prog.tags "krb5_free_s4u_userid_contents" = none)
    (hcp0 : prog.fnProtos "krb5_free_s4u_userid_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_s4u_userid" (.structTy "_krb5_s4u_userid")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_s4u_userid" (.structTy "_krb5_s4u_userid")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_s4u_userid" (.structTy "_krb5_s4u_userid")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_s4u_userid_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_s4u_userid" (.structTy "_krb5_s4u_userid")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_pa_s4u_x509_user" ++ prog.globalEnv).lookup "krb5_free_checksum_contents" = none)
    (hce1 : enumConst? prog.tags "krb5_free_checksum_contents" = none)
    (hcp1 : prog.fnProtos "krb5_free_checksum_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_checksum_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5_free_pa_s4u_x509_user" ++ prog.globalEnv).lookup "free" = none)
    (hce2 : enumConst? prog.tags "free" = none)
    (hcp2 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P2).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_pa_s4u_x509_user") "user_id" = some (0, (.typedef "krb5_s4u_userid" (.structTy "_krb5_s4u_userid"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_pa_s4u_x509_user") "cksum" = some (40, (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))) :
    PCMBodyValid prog cfg ext n "krb5_free_pa_s4u_x509_user" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_pa_s4u_x509_user (krb5_free_pa_s4u_x509_user_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2⟩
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

/-- `krb5_free_priv`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_priv_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_priv.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_priv.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [g.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_priv.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1

theorem krb5_free_priv_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_priv" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_priv") "enc_part" = some (8, (.typedef "krb5_enc_data" (.structTy "_krb5_enc_data"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_enc_data") "ciphertext" = some (16, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "krb5_free_priv" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_priv (krb5_free_priv_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1⟩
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

/-- `krb5_free_priv_enc_part`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`, `krb5_free_address`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_priv_enc_part_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_priv_enc_part.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_priv_enc_part.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × G0 × G1 × G1 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.1 (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_priv_enc_part.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.1 (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))) g.2.2.2.2.2.2.2.1

theorem krb5_free_priv_enc_part_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_priv_enc_part" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_priv_enc_part" ++ prog.globalEnv).lookup "krb5_free_address" = none)
    (hce1 : enumConst? prog.tags "krb5_free_address" = none)
    (hcp1 : prog.fnProtos "krb5_free_address" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_address" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_priv_enc_part") "user_data" = some (8, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_priv_enc_part") "r_address" = some (48, (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_priv_enc_part") "s_address" = some (40, (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))))) :
    PCMBodyValid prog cfg ext n "krb5_free_priv_enc_part" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_priv_enc_part (krb5_free_priv_enc_part_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2, v1, gc0, gc1, gc2, gc3⟩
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

/-- `krb5_free_s4u_userid_contents`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_principal`, `krb5_free_data_contents`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_s4u_userid_contents_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_s4u_userid_contents.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_s4u_userid_contents.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 8) (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.1 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 20) (.int .u32) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 24) (.ptr (.int .i8)) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 32) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_s4u_userid_contents.retTy rv⌝

theorem krb5_free_s4u_userid_contents_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_s4u_userid_contents" ++ prog.globalEnv).lookup "krb5_free_principal" = none)
    (hce0 : enumConst? prog.tags "krb5_free_principal" = none)
    (hcp0 : prog.fnProtos "krb5_free_principal" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_principal" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_s4u_userid_contents" ++ prog.globalEnv).lookup "krb5_free_data_contents" = none)
    (hce1 : enumConst? prog.tags "krb5_free_data_contents" = none)
    (hcp1 : prog.fnProtos "krb5_free_data_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_data_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_s4u_userid") "nonce" = some (0, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_s4u_userid") "user" = some (8, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_s4u_userid") "subject_cert" = some (16, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_data") "length" = some (4, (.int .u32)))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl5 : fieldLayout? prog.tags (.structTy "_krb5_s4u_userid") "options" = some (32, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "krb5_free_s4u_userid_contents" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_s4u_userid_contents (krb5_free_s4u_userid_contents_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v1, gc0, gc1⟩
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

/-- `krb5_free_safe`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`, `krb5_free_address`, `krb5_free_checksum`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_safe_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_safe.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_safe.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × Val × G0 × G1 × G1 × G2 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.1 (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 56) g.2.2.2.2.1 (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum"))) g.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_safe.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.1 (.ptr (.typedef "krb5_address" (.structTy "_krb5_address"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 56) g.2.2.2.2.1 (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum"))) g.2.2.2.2.2.2.2.2.1

theorem krb5_free_safe_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_safe" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_safe" ++ prog.globalEnv).lookup "krb5_free_address" = none)
    (hce1 : enumConst? prog.tags "krb5_free_address" = none)
    (hcp1 : prog.fnProtos "krb5_free_address" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_address" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5_free_safe" ++ prog.globalEnv).lookup "krb5_free_checksum" = none)
    (hce2 : enumConst? prog.tags "krb5_free_checksum" = none)
    (hcp2 : prog.fnProtos "krb5_free_checksum" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P2).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P2).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_checksum" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum")))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_safe") "user_data" = some (8, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_safe") "r_address" = some (48, (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_safe") "s_address" = some (40, (.ptr (.typedef "krb5_address" (.structTy "_krb5_address")))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_safe") "checksum" = some (56, (.ptr (.typedef "krb5_checksum" (.structTy "_krb5_checksum"))))) :
    PCMBodyValid prog cfg ext n "krb5_free_safe" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_safe (krb5_free_safe_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2, v1, v3, gc0, gc1, gc2, gc3, gc4⟩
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

/-- `krb5_free_sam_challenge_2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_sam_challenge_2_contents`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_sam_challenge_2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_sam_challenge_2.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_sam_challenge_2.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_sam_challenge_2.retTy rv⌝

theorem krb5_free_sam_challenge_2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_sam_challenge_2" ++ prog.globalEnv).lookup "krb5_free_sam_challenge_2_contents" = none)
    (hce0 : enumConst? prog.tags "krb5_free_sam_challenge_2_contents" = none)
    (hcp0 : prog.fnProtos "krb5_free_sam_challenge_2_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_sam_challenge_2" (.structTy "_krb5_sam_challenge_2")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_sam_challenge_2" (.structTy "_krb5_sam_challenge_2")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_sam_challenge_2" (.structTy "_krb5_sam_challenge_2")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_sam_challenge_2_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_sam_challenge_2" (.structTy "_krb5_sam_challenge_2")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_sam_challenge_2" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1)) :
    PCMBodyValid prog cfg ext n "krb5_free_sam_challenge_2" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_sam_challenge_2 (krb5_free_sam_challenge_2_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `krb5_free_sam_challenge_2_body`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_sam_challenge_2_body_contents`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_sam_challenge_2_body_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_sam_challenge_2_body.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_sam_challenge_2_body.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_sam_challenge_2_body.retTy rv⌝

theorem krb5_free_sam_challenge_2_body_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_sam_challenge_2_body" ++ prog.globalEnv).lookup "krb5_free_sam_challenge_2_body_contents" = none)
    (hce0 : enumConst? prog.tags "krb5_free_sam_challenge_2_body_contents" = none)
    (hcp0 : prog.fnProtos "krb5_free_sam_challenge_2_body_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_sam_challenge_2_body" (.structTy "_krb5_sam_challenge_2_body")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_sam_challenge_2_body" (.structTy "_krb5_sam_challenge_2_body")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_sam_challenge_2_body" (.structTy "_krb5_sam_challenge_2_body")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_sam_challenge_2_body_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_sam_challenge_2_body" (.structTy "_krb5_sam_challenge_2_body")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_sam_challenge_2_body" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1)) :
    PCMBodyValid prog cfg ext n "krb5_free_sam_challenge_2_body" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_sam_challenge_2_body (krb5_free_sam_challenge_2_body_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `krb5_free_sam_response_2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_sam_response_2_contents`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_sam_response_2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_sam_response_2.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_sam_response_2.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_sam_response_2.retTy rv⌝

theorem krb5_free_sam_response_2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_sam_response_2" ++ prog.globalEnv).lookup "krb5_free_sam_response_2_contents" = none)
    (hce0 : enumConst? prog.tags "krb5_free_sam_response_2_contents" = none)
    (hcp0 : prog.fnProtos "krb5_free_sam_response_2_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_sam_response_2" (.structTy "_krb5_sam_response_2")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_sam_response_2" (.structTy "_krb5_sam_response_2")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_sam_response_2" (.structTy "_krb5_sam_response_2")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_sam_response_2_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_sam_response_2" (.structTy "_krb5_sam_response_2")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_sam_response_2" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1)) :
    PCMBodyValid prog cfg ext n "krb5_free_sam_response_2" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_sam_response_2 (krb5_free_sam_response_2_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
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

/-- `krb5_free_sam_response_2_contents`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_data_contents`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_sam_response_2_contents_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_sam_response_2_contents.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_sam_response_2_contents.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 56) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 32 + 16) : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 16) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_sam_response_2_contents.retTy rv⌝

theorem krb5_free_sam_response_2_contents_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_sam_response_2_contents" ++ prog.globalEnv).lookup "krb5_free_data_contents" = none)
    (hce0 : enumConst? prog.tags "krb5_free_data_contents" = none)
    (hcp0 : prog.fnProtos "krb5_free_data_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_data_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data")))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_sam_response_2") "sam_track_id" = some (16, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_sam_response_2") "sam_enc_nonce_or_sad" = some (32, (.typedef "krb5_enc_data" (.structTy "_krb5_enc_data"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_enc_data") "ciphertext" = some (16, (.typedef "krb5_data" (.structTy "_krb5_data")))) :
    PCMBodyValid prog cfg ext n "krb5_free_sam_response_2_contents" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_sam_response_2_contents (krb5_free_sam_response_2_contents_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, gc0, gc1⟩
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

/-- `krb5_free_string`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_string_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_string.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_string.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_string.retTy rv⌝

theorem krb5_free_string_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_string" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "krb5_free_string" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_string (krb5_free_string_inferred_spec prog.tags P0) := by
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

/-- `krb5_free_ticket`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_principal`, `free`, `krb5_free_enc_tkt_part`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_ticket_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ticket.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ticket.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × G0 × G1 × G2 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.1 (.ptr (.typedef "krb5_enc_tkt_part" (.structTy "_krb5_enc_tkt_part"))) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ticket.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.1 (.ptr (.typedef "krb5_enc_tkt_part" (.structTy "_krb5_enc_tkt_part"))) g.2.2.2.2.2.2.2.1

theorem krb5_free_ticket_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_ticket" ++ prog.globalEnv).lookup "krb5_free_principal" = none)
    (hce0 : enumConst? prog.tags "krb5_free_principal" = none)
    (hcp0 : prog.fnProtos "krb5_free_principal" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_principal" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_ticket" ++ prog.globalEnv).lookup "free" = none)
    (hce1 : enumConst? prog.tags "free" = none)
    (hcp1 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P1))
    (hcl2 : (prog.fnStatics "krb5_free_ticket" ++ prog.globalEnv).lookup "krb5_free_enc_tkt_part" = none)
    (hce2 : enumConst? prog.tags "krb5_free_enc_tkt_part" = none)
    (hcp2 : prog.fnProtos "krb5_free_enc_tkt_part" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_enc_tkt_part" (.structTy "_krb5_enc_tkt_part")))] false .void P2).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_enc_tkt_part" (.structTy "_krb5_enc_tkt_part")))] false .void P2).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_enc_tkt_part" (.structTy "_krb5_enc_tkt_part")))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_enc_tkt_part" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_enc_tkt_part" (.structTy "_krb5_enc_tkt_part")))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_ticket") "server" = some (8, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_ticket") "enc_part" = some (16, (.typedef "krb5_enc_data" (.structTy "_krb5_enc_data"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_enc_data") "ciphertext" = some (16, (.typedef "krb5_data" (.structTy "_krb5_data"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_data") "data" = some (8, (.ptr (.int .i8))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_ticket") "enc_part2" = some (48, (.ptr (.typedef "krb5_enc_tkt_part" (.structTy "_krb5_enc_tkt_part"))))) :
    PCMBodyValid prog cfg ext n "krb5_free_ticket" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_ticket (krb5_free_ticket_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, v2, gc0, gc1, gc2, gc3⟩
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

/-- `krb5_free_tkt_authent`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_ticket`, `krb5_free_authenticator`, `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_free_tkt_authent_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_tkt_authent.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_tkt_authent.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × Val × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "krb5_authenticator" (.structTy "_krb5_authenticator"))) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.1] ∗
    P2 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_tkt_authent.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket"))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "krb5_authenticator" (.structTy "_krb5_authenticator"))) g.2.2.2.2.2.2.1

theorem krb5_free_tkt_authent_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_tkt_authent" ++ prog.globalEnv).lookup "krb5_free_ticket" = none)
    (hce0 : enumConst? prog.tags "krb5_free_ticket" = none)
    (hcp0 : prog.fnProtos "krb5_free_ticket" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_ticket" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))] false .void P0))
    (hcl1 : (prog.fnStatics "krb5_free_tkt_authent" ++ prog.globalEnv).lookup "krb5_free_authenticator" = none)
    (hce1 : enumConst? prog.tags "krb5_free_authenticator" = none)
    (hcp1 : prog.fnProtos "krb5_free_authenticator" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_authenticator" (.structTy "_krb5_authenticator")))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_authenticator" (.structTy "_krb5_authenticator")))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_authenticator" (.structTy "_krb5_authenticator")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_authenticator" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_authenticator" (.structTy "_krb5_authenticator")))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5_free_tkt_authent" ++ prog.globalEnv).lookup "free" = none)
    (hce2 : enumConst? prog.tags "free" = none)
    (hcp2 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P2).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_tkt_authent") "ticket" = some (8, (.ptr (.typedef "krb5_ticket" (.structTy "_krb5_ticket")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_tkt_authent") "authenticator" = some (16, (.ptr (.typedef "krb5_authenticator" (.structTy "_krb5_authenticator"))))) :
    PCMBodyValid prog cfg ext n "krb5_free_tkt_authent" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_tkt_authent (krb5_free_tkt_authent_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, gc0, gc1, gc2⟩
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

/-- `krb5_free_unparsed_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `free`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_free_unparsed_name_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_unparsed_name.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_unparsed_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_unparsed_name.retTy rv⌝

theorem krb5_free_unparsed_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_free_unparsed_name" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0)) :
    PCMBodyValid prog cfg ext n "krb5_free_unparsed_name" Krb5.LibKrb5Krb.Kfree.sourceTU_fn_krb5_free_unparsed_name (krb5_free_unparsed_name_inferred_spec prog.tags P0) := by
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

end Krb5.Proof.Inferred2.LibKrb5KrbKfree
