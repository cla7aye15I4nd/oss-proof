import Krb5.Code.src.lib.gssapi.krb5.«acquire_cred.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/krb5/acquire_cred.c`: bodies that call functions

`iakerb_gss_acquire_cred`, `iakerb_gss_acquire_cred_from`,
`iakerb_gss_acquire_cred_with_password`, `krb5_gss_acquire_cred`, `krb5_gss_acquire_cred_from`,
`krb5_gss_acquire_cred_with_password`, `maybe_get_initial_cred`.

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

namespace Krb5.Proof.Inferred2.LibGssapiKrb5AcquireCred

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `iakerb_gss_acquire_cred`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `acquire_cred`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def iakerb_gss_acquire_cred_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_iakerb_gss_acquire_cred.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_iakerb_gss_acquire_cred.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.null, Val.int IntKind.u32 g.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.2.2.1, Val.null, Val.null,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_iakerb_gss_acquire_cred.retTy rv⌝

theorem iakerb_gss_acquire_cred_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "iakerb_gss_acquire_cred" ++ prog.globalEnv).lookup "acquire_cred" = none)
    (hce0 : enumConst? prog.tags "acquire_cred" = none)
    (hcp0 : prog.fnProtos "acquire_cred" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "acquire_cred" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "iakerb_gss_acquire_cred" Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_iakerb_gss_acquire_cred (iakerb_gss_acquire_cred_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, b5, o5, b6, o6, b7, o7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha3
  subst _ha5
  subst _ha6
  subst _ha7
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `iakerb_gss_acquire_cred_from`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `acquire_cred_from`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def iakerb_gss_acquire_cred_from_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_iakerb_gss_acquire_cred_from.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_iakerb_gss_acquire_cred_from.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_iakerb_gss_acquire_cred_from.retTy rv⌝

theorem iakerb_gss_acquire_cred_from_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "iakerb_gss_acquire_cred_from" ++ prog.globalEnv).lookup "acquire_cred_from" = none)
    (hce0 : enumConst? prog.tags "acquire_cred_from" = none)
    (hcp0 : prog.fnProtos "acquire_cred_from" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "gss_const_key_value_set_t" (.ptr (.const_ (.typedef "gss_key_value_set_desc" (.structTy "gss_key_value_set_struct"))))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "gss_const_key_value_set_t" (.ptr (.const_ (.typedef "gss_key_value_set_desc" (.structTy "gss_key_value_set_struct"))))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "gss_const_key_value_set_t" (.ptr (.const_ (.typedef "gss_key_value_set_desc" (.structTy "gss_key_value_set_struct"))))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "acquire_cred_from" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "gss_const_key_value_set_t" (.ptr (.const_ (.typedef "gss_key_value_set_desc" (.structTy "gss_key_value_set_struct"))))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "iakerb_gss_acquire_cred_from" Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_iakerb_gss_acquire_cred_from (iakerb_gss_acquire_cred_from_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, b5, o5, b6, o6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha3
  subst _ha5
  subst _ha6
  subst _ha7
  subst _ha8
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `iakerb_gss_acquire_cred_with_password`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `acquire_cred`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def iakerb_gss_acquire_cred_with_password_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_iakerb_gss_acquire_cred_with_password.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_iakerb_gss_acquire_cred_with_password.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.1, Val.null, Val.null,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_iakerb_gss_acquire_cred_with_password.retTy rv⌝

theorem iakerb_gss_acquire_cred_with_password_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "iakerb_gss_acquire_cred_with_password" ++ prog.globalEnv).lookup "acquire_cred" = none)
    (hce0 : enumConst? prog.tags "acquire_cred" = none)
    (hcp0 : prog.fnProtos "acquire_cred" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "acquire_cred" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "iakerb_gss_acquire_cred_with_password" Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_iakerb_gss_acquire_cred_with_password (iakerb_gss_acquire_cred_with_password_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, b4, o4, _x5, b6, o6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha4
  subst _ha6
  subst _ha7
  subst _ha8
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_gss_acquire_cred`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `acquire_cred`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_gss_acquire_cred_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_krb5_gss_acquire_cred.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_krb5_gss_acquire_cred.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.null, Val.int IntKind.u32 g.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.2.2.1, Val.null, Val.null,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_krb5_gss_acquire_cred.retTy rv⌝

theorem krb5_gss_acquire_cred_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_gss_acquire_cred" ++ prog.globalEnv).lookup "acquire_cred" = none)
    (hce0 : enumConst? prog.tags "acquire_cred" = none)
    (hcp0 : prog.fnProtos "acquire_cred" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "acquire_cred" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_gss_acquire_cred" Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_krb5_gss_acquire_cred (krb5_gss_acquire_cred_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, b5, o5, b6, o6, b7, o7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha3
  subst _ha5
  subst _ha6
  subst _ha7
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_gss_acquire_cred_from`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `acquire_cred_from`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_gss_acquire_cred_from_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_krb5_gss_acquire_cred_from.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_krb5_gss_acquire_cred_from.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_krb5_gss_acquire_cred_from.retTy rv⌝

theorem krb5_gss_acquire_cred_from_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_gss_acquire_cred_from" ++ prog.globalEnv).lookup "acquire_cred_from" = none)
    (hce0 : enumConst? prog.tags "acquire_cred_from" = none)
    (hcp0 : prog.fnProtos "acquire_cred_from" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "gss_const_key_value_set_t" (.ptr (.const_ (.typedef "gss_key_value_set_desc" (.structTy "gss_key_value_set_struct"))))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "gss_const_key_value_set_t" (.ptr (.const_ (.typedef "gss_key_value_set_desc" (.structTy "gss_key_value_set_struct"))))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "gss_const_key_value_set_t" (.ptr (.const_ (.typedef "gss_key_value_set_desc" (.structTy "gss_key_value_set_struct"))))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "acquire_cred_from" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "gss_const_key_value_set_t" (.ptr (.const_ (.typedef "gss_key_value_set_desc" (.structTy "gss_key_value_set_struct"))))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_gss_acquire_cred_from" Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_krb5_gss_acquire_cred_from (krb5_gss_acquire_cred_from_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, b5, o5, b6, o6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha3
  subst _ha5
  subst _ha6
  subst _ha7
  subst _ha8
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_gss_acquire_cred_with_password`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `acquire_cred`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_gss_acquire_cred_with_password_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_krb5_gss_acquire_cred_with_password.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_krb5_gss_acquire_cred_with_password.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.int IntKind.u32 g.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.1, Val.null, Val.null,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_krb5_gss_acquire_cred_with_password.retTy rv⌝

theorem krb5_gss_acquire_cred_with_password_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_gss_acquire_cred_with_password" ++ prog.globalEnv).lookup "acquire_cred" = none)
    (hce0 : enumConst? prog.tags "acquire_cred" = none)
    (hcp0 : prog.fnProtos "acquire_cred" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "acquire_cred" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))), (.typedef "krb5_keytab" (.ptr (.structTy "_krb5_kt"))), (.typedef "krb5_boolean" (.int .u32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "krb5_gss_acquire_cred_with_password" Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_krb5_gss_acquire_cred_with_password (krb5_gss_acquire_cred_with_password_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, _x3, b4, o4, _x5, b6, o6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha4
  subst _ha6
  subst _ha7
  subst _ha8
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `maybe_get_initial_cred`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `get_initial_cred`, `krb5_clear_error_message`, `kg_cred_time_to_refresh`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def maybe_get_initial_cred_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_maybe_get_initial_cred.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_maybe_get_initial_cred.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 8 × BitVec 32 × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 116 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 48) g.2.2.2.2.2.2.1 (.typedef "krb5_gss_name_t" (.ptr (.structTy "_krb5_gss_name_rec"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 72) g.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 116) g.2.2.2.2.2.2.1 (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_maybe_get_initial_cred.retTy rv⌝

theorem maybe_get_initial_cred_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "maybe_get_initial_cred" ++ prog.globalEnv).lookup "get_initial_cred" = none)
    (hce0 : enumConst? prog.tags "get_initial_cred" = none)
    (hcp0 : prog.fnProtos "get_initial_cred" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.structTy "verify_params"))), (.ptr (.typedef "krb5_gss_cred_id_rec" (.structTy "_krb5_gss_cred_id_rec")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.structTy "verify_params"))), (.ptr (.typedef "krb5_gss_cred_id_rec" (.structTy "_krb5_gss_cred_id_rec")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.structTy "verify_params"))), (.ptr (.typedef "krb5_gss_cred_id_rec" (.structTy "_krb5_gss_cred_id_rec")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "get_initial_cred" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.const_ (.structTy "verify_params"))), (.ptr (.typedef "krb5_gss_cred_id_rec" (.structTy "_krb5_gss_cred_id_rec")))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P0))
    (hcl1 : (prog.fnStatics "maybe_get_initial_cred" ++ prog.globalEnv).lookup "krb5_clear_error_message" = none)
    (hce1 : enumConst? prog.tags "krb5_clear_error_message" = none)
    (hcp1 : prog.fnProtos "krb5_clear_error_message" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false .void P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false .void P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5_clear_error_message" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context")))] false .void P1))
    (hcl2 : (prog.fnStatics "maybe_get_initial_cred" ++ prog.globalEnv).lookup "kg_cred_time_to_refresh" = none)
    (hce2 : enumConst? prog.tags "kg_cred_time_to_refresh" = none)
    (hcp2 : prog.fnProtos "kg_cred_time_to_refresh" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_gss_cred_id_rec" (.structTy "_krb5_gss_cred_id_rec")))] false (.typedef "krb5_boolean" (.int .u32)) P2).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_gss_cred_id_rec" (.structTy "_krb5_gss_cred_id_rec")))] false (.typedef "krb5_boolean" (.int .u32)) P2).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_gss_cred_id_rec" (.structTy "_krb5_gss_cred_id_rec")))] false (.typedef "krb5_boolean" (.int .u32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "kg_cred_time_to_refresh" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.ptr (.typedef "krb5_gss_cred_id_rec" (.structTy "_krb5_gss_cred_id_rec")))] false (.typedef "krb5_boolean" (.int .u32)) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_gss_cred_id_rec") "name" = some (48, (.typedef "krb5_gss_name_t" (.ptr (.structTy "_krb5_gss_name_rec")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_gss_cred_id_rec") "iakerb_mech" = some (72, (.bitField (.int .u32) 1 1)))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_gss_cred_id_rec") "expire" = some (116, (.typedef "krb5_timestamp" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "maybe_get_initial_cred" Krb5.LibGssapiKrb5.AcquireCred.sourceTU_fn_maybe_get_initial_cred (maybe_get_initial_cred_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v1, v2, gc0, gc1, gc2⟩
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

end Krb5.Proof.Inferred2.LibGssapiKrb5AcquireCred
