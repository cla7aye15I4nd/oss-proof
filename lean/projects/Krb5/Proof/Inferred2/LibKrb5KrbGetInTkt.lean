import Krb5.Code.src.lib.krb5.krb.«get_in_tkt.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/krb5/krb/get_in_tkt.c`: bodies that call functions

`accept_method_data`, `clear_cc_config_out_data`, `k5_init_creds_current_time`,
`krb5_init_creds_get`, `krb5_init_creds_get_creds`.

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

namespace Krb5.Proof.Inferred2.LibKrb5KrbGetInTkt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `accept_method_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_free_pa_data`, `sort_krb5_padata_sequence`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def accept_method_data_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_accept_method_data.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_accept_method_data.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 384 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 200) (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 328) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 384) (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.2.2.1 + 8) : Int)), g.2.2.2.2.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_accept_method_data.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 200) (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 328) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 384) (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data")))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)))

theorem accept_method_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "accept_method_data" ++ prog.globalEnv).lookup "krb5_free_pa_data" = none)
    (hce0 : enumConst? prog.tags "krb5_free_pa_data" = none)
    (hcp0 : prog.fnProtos "krb5_free_pa_data" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_free_pa_data" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false .void P0))
    (hcl1 : (prog.fnStatics "accept_method_data" ++ prog.globalEnv).lookup "sort_krb5_padata_sequence" = none)
    (hce1 : enumConst? prog.tags "sort_krb5_padata_sequence" = none)
    (hcp1 : prog.fnProtos "sort_krb5_padata_sequence" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "sort_krb5_padata_sequence" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_data" (.structTy "_krb5_data"))), (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_init_creds_context") "method_padata" = some (384, (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_init_creds_context") "err_padata" = some (200, (.ptr (.ptr (.typedef "krb5_pa_data" (.structTy "_krb5_pa_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_init_creds_context") "request" = some (328, (.ptr (.typedef "krb5_kdc_req" (.structTy "_krb5_kdc_req")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_kdc_req") "client" = some (24, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "krb5_principal_data") "realm" = some (8, (.typedef "krb5_data" (.structTy "_krb5_data")))) :
    PCMBodyValid prog cfg ext n "accept_method_data" Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_accept_method_data (accept_method_data_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v1, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `clear_cc_config_out_data`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_json_release`, `k5_json_object_create`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def clear_cc_config_out_data_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_clear_cc_config_out_data.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_clear_cc_config_out_data.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 536 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 536) (.typedef "k5_json_object" (.ptr (.structTy "k5_json_object_st"))) g.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.1 [g.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 536) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_clear_cc_config_out_data.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 536) (.typedef "k5_json_object" (.ptr (.structTy "k5_json_object_st")))

theorem clear_cc_config_out_data_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "clear_cc_config_out_data" ++ prog.globalEnv).lookup "k5_json_release" = none)
    (hce0 : enumConst? prog.tags "k5_json_release" = none)
    (hcp0 : prog.fnProtos "k5_json_release" = some ((PCMFnSpec.handed [(.typedef "k5_json_value" (.ptr .void))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "k5_json_value" (.ptr .void))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "k5_json_value" (.ptr .void))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_json_release" (PCMFnSpec.handed [(.typedef "k5_json_value" (.ptr .void))] false .void P0))
    (hcl1 : (prog.fnStatics "clear_cc_config_out_data" ++ prog.globalEnv).lookup "k5_json_object_create" = none)
    (hce1 : enumConst? prog.tags "k5_json_object_create" = none)
    (hcp1 : prog.fnProtos "k5_json_object_create" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_json_object" (.ptr (.structTy "k5_json_object_st"))))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_json_object" (.ptr (.structTy "k5_json_object_st"))))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_json_object" (.ptr (.structTy "k5_json_object_st"))))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5_json_object_create" (PCMFnSpec.handed [(.ptr (.typedef "k5_json_object" (.ptr (.structTy "k5_json_object_st"))))] false (.int .i32) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_init_creds_context") "cc_config_out" = some (536, (.typedef "k5_json_object" (.ptr (.structTy "k5_json_object_st"))))) :
    PCMBodyValid prog cfg ext n "clear_cc_config_out_data" Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_clear_cc_config_out_data (clear_cc_config_out_data_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, gc0, gc1⟩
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

/-- `k5_init_creds_current_time`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_us_timeofday`, `k5_time_with_offset`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_init_creds_current_time_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_k5_init_creds_current_time.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_k5_init_creds_current_time.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 76 < ptrDiffLimit ∧ g.2.2.2.1 + 552 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 76) g.2.2.2.2.2.2.2.2.2.1 (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 544) g.2.2.2.2.2.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 548) g.2.2.2.2.2.2.2.2.2.1 (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 552) g.2.2.2.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_k5_init_creds_current_time.retTy rv⌝

theorem k5_init_creds_current_time_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_init_creds_current_time" ++ prog.globalEnv).lookup "krb5_us_timeofday" = none)
    (hce0 : enumConst? prog.tags "krb5_us_timeofday" = none)
    (hcp0 : prog.fnProtos "krb5_us_timeofday" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))), (.ptr (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))), (.ptr (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))), (.ptr (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_us_timeofday" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))), (.ptr (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hcl1 : (prog.fnStatics "k5_init_creds_current_time" ++ prog.globalEnv).lookup "k5_time_with_offset" = none)
    (hce1 : enumConst? prog.tags "k5_time_with_offset" = none)
    (hcp1 : prog.fnProtos "k5_time_with_offset" = some ((PCMFnSpec.handed [(.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), (.ptr (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))), (.ptr (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), (.ptr (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))), (.ptr (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), (.ptr (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))), (.ptr (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5_time_with_offset" (PCMFnSpec.handed [(.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))), (.ptr (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))), (.ptr (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_init_creds_context") "pa_offset_state" = some (552, (.int .u32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_context") "library_options" = some (76, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_init_creds_context") "pa_offset" = some (544, (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_init_creds_context") "pa_offset_usec" = some (548, (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))
    (hen0 : enumConst? prog.tags "NO_OFFSET" = some 0)
    (hgl0 : (prog.fnStatics "k5_init_creds_current_time" ++ prog.globalEnv).lookup "NO_OFFSET" = none)
    (hen1 : enumConst? prog.tags "AUTH_OFFSET" = some 2)
    (hgl1 : (prog.fnStatics "k5_init_creds_current_time" ++ prog.globalEnv).lookup "AUTH_OFFSET" = none) :
    PCMBodyValid prog cfg ext n "k5_init_creds_current_time" Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_k5_init_creds_current_time (k5_init_creds_current_time_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, b4, o4, q, v1, v2, v3, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha3
  subst _ha4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_init_creds_get`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_init_creds_get`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_init_creds_get_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_krb5_init_creds_get.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_krb5_init_creds_get.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_krb5_init_creds_get.retTy rv⌝

theorem krb5_init_creds_get_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_init_creds_get" ++ prog.globalEnv).lookup "k5_init_creds_get" = none)
    (hce0 : enumConst? prog.tags "k5_init_creds_get" = none)
    (hcp0 : prog.fnProtos "k5_init_creds_get" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_init_creds_context" (.ptr (.structTy "_krb5_init_creds_context"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.structTy "kdclist"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_init_creds_context" (.ptr (.structTy "_krb5_init_creds_context"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.structTy "kdclist"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_init_creds_context" (.ptr (.structTy "_krb5_init_creds_context"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.structTy "kdclist"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_init_creds_get" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_init_creds_context" (.ptr (.structTy "_krb5_init_creds_context"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.structTy "kdclist"))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_init_creds_get" Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_krb5_init_creds_get (krb5_init_creds_get_inferred_spec prog.tags P0) := by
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

/-- `krb5_init_creds_get_creds`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_copy_creds_contents`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_init_creds_get_creds_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_krb5_init_creds_get_creds.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_krb5_init_creds_get_creds.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 160 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 160) g.2.2.2.2.2.2.1 (.typedef "krb5_boolean" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 208) : Int)),  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_krb5_init_creds_get_creds.retTy rv⌝

theorem krb5_init_creds_get_creds_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_init_creds_get_creds" ++ prog.globalEnv).lookup "k5_copy_creds_contents" = none)
    (hce0 : enumConst? prog.tags "k5_copy_creds_contents" = none)
    (hcp0 : prog.fnProtos "k5_copy_creds_contents" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_creds" (.structTy "_krb5_creds")))), (.ptr (.typedef "krb5_creds" (.structTy "_krb5_creds")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_creds" (.structTy "_krb5_creds")))), (.ptr (.typedef "krb5_creds" (.structTy "_krb5_creds")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_creds" (.structTy "_krb5_creds")))), (.ptr (.typedef "krb5_creds" (.structTy "_krb5_creds")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_copy_creds_contents" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.typedef "krb5_creds" (.structTy "_krb5_creds")))), (.ptr (.typedef "krb5_creds" (.structTy "_krb5_creds")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_init_creds_context") "complete" = some (160, (.typedef "krb5_boolean" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_init_creds_context") "cred" = some (208, (.typedef "krb5_creds" (.structTy "_krb5_creds")))) :
    PCMBodyValid prog cfg ext n "krb5_init_creds_get_creds" Krb5.LibKrb5Krb.GetInTkt.sourceTU_fn_krb5_init_creds_get_creds (krb5_init_creds_get_creds_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

end Krb5.Proof.Inferred2.LibKrb5KrbGetInTkt
