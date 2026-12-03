import Krb5.Code.src.lib.gssapi.spnego.«spnego_mech.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/spnego/spnego_mech.c`: bodies that call functions

`gss_spnegoint_lib_fini`, `gss_spnegoint_lib_init`, `make_spnego_token`,
`spnego_gss_acquire_cred`, `spnego_gss_compare_name`, `spnego_gss_delete_name_attribute`,
`spnego_gss_delete_sec_context`, `spnego_gss_display_name`, `spnego_gss_display_name_ext`,
`spnego_gss_duplicate_name`, `spnego_gss_export_cred`, `spnego_gss_export_name_composite`,
`spnego_gss_get_name_attribute`, `spnego_gss_import_name`, `spnego_gss_inquire_cred_by_oid`,
`spnego_gss_inquire_name`, `spnego_gss_localname`, `spnego_gss_map_name_to_any`,
`spnego_gss_process_context_token`, `spnego_gss_release_any_name_mapping`,
`spnego_gss_release_name`, `spnego_gss_set_name_attribute`, `spnego_gss_set_neg_mechs`,
`spnego_gss_set_sec_context_option`.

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

namespace Krb5.Proof.Inferred2.LibGssapiSpnegoSpnegoMech

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gss_spnegoint_lib_fini`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5int_key_delete`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gss_spnegoint_lib_fini_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_gss_spnegoint_lib_fini.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_gss_spnegoint_lib_fini.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g [ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 4).toInt else (↑(BitVec.ofInt 32 4).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_gss_spnegoint_lib_fini.retTy rv⌝

theorem gss_spnegoint_lib_fini_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gss_spnegoint_lib_fini" ++ prog.globalEnv).lookup "krb5int_key_delete" = none)
    (hce0 : enumConst? prog.tags "krb5int_key_delete" = none)
    (hcp0 : prog.fnProtos "krb5int_key_delete" = some ((PCMFnSpec.handed [(.typedef "k5_key_t" (.int .u32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "k5_key_t" (.int .u32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "k5_key_t" (.int .u32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5int_key_delete" (PCMFnSpec.handed [(.typedef "k5_key_t" (.int .u32))] false (.int .i32) P0))
    (hen0 : enumConst? prog.tags "K5_KEY_GSS_SPNEGO_STATUS" = some 4)
    (hgl0 : (prog.fnStatics "gss_spnegoint_lib_fini" ++ prog.globalEnv).lookup "K5_KEY_GSS_SPNEGO_STATUS" = none) :
    PCMBodyValid prog cfg ext n "gss_spnegoint_lib_fini" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_gss_spnegoint_lib_fini (gss_spnegoint_lib_fini_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gss_spnegoint_lib_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5int_key_register`, `gss_spnegomechglue_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gss_spnegoint_lib_init_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_gss_spnegoint_lib_init.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_gss_spnegoint_lib_init.retTy
  ghost := G0 × G1
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g.1 [ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 4).toInt else (↑(BitVec.ofInt 32 4).toNat : Int)),  Val.null] ∗
    P1 g.2 []
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_gss_spnegoint_lib_init.retTy rv⌝

theorem gss_spnegoint_lib_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gss_spnegoint_lib_init" ++ prog.globalEnv).lookup "krb5int_key_register" = none)
    (hce0 : enumConst? prog.tags "krb5int_key_register" = none)
    (hcp0 : prog.fnProtos "krb5int_key_register" = some ((PCMFnSpec.handed [(.typedef "k5_key_t" (.int .u32)), (.fnPtr .void [(.ptr .void)] false)] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.typedef "k5_key_t" (.int .u32)), (.fnPtr .void [(.ptr .void)] false)] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.typedef "k5_key_t" (.int .u32)), (.fnPtr .void [(.ptr .void)] false)] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5int_key_register" (PCMFnSpec.handed [(.typedef "k5_key_t" (.int .u32)), (.fnPtr .void [(.ptr .void)] false)] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "gss_spnegoint_lib_init" ++ prog.globalEnv).lookup "gss_spnegomechglue_init" = none)
    (hce1 : enumConst? prog.tags "gss_spnegomechglue_init" = none)
    (hcp1 : prog.fnProtos "gss_spnegomechglue_init" = some ((PCMFnSpec.handed ([] : List CTy) false (.int .i32) P1).retTy, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P1).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "gss_spnegomechglue_init" (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P1))
    (hen0 : enumConst? prog.tags "K5_KEY_GSS_SPNEGO_STATUS" = some 4)
    (hgl0 : (prog.fnStatics "gss_spnegoint_lib_init" ++ prog.globalEnv).lookup "K5_KEY_GSS_SPNEGO_STATUS" = none) :
    PCMBodyValid prog cfg ext n "gss_spnegoint_lib_init" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_gss_spnegoint_lib_init (gss_spnegoint_lib_init_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨gc0, gc1⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `make_spnego_token`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssalloc_strdup`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def make_spnego_token_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_make_spnego_token.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_make_spnego_token.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_make_spnego_token.retTy rv⌝

theorem make_spnego_token_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "make_spnego_token" ++ prog.globalEnv).lookup "gssalloc_strdup" = none)
    (hce0 : enumConst? prog.tags "gssalloc_strdup" = none)
    (hcp0 : prog.fnProtos "gssalloc_strdup" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.ptr (.int .i8)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.ptr (.int .i8)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.ptr (.int .i8)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssalloc_strdup" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8)))] false (.ptr (.int .i8)) P0)) :
    PCMBodyValid prog cfg ext n "make_spnego_token" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_make_spnego_token (make_spnego_token_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_acquire_cred`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `spnego_gss_acquire_cred_from`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_acquire_cred_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_acquire_cred.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_acquire_cred.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.1, Val.null, Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_acquire_cred.retTy rv⌝

theorem spnego_gss_acquire_cred_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_acquire_cred" ++ prog.globalEnv).lookup "spnego_gss_acquire_cred_from" = none)
    (hce0 : enumConst? prog.tags "spnego_gss_acquire_cred_from" = none)
    (hcp0 : prog.fnProtos "spnego_gss_acquire_cred_from" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "gss_const_key_value_set_t" (.ptr (.const_ (.typedef "gss_key_value_set_desc" (.structTy "gss_key_value_set_struct"))))), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "gss_const_key_value_set_t" (.ptr (.const_ (.typedef "gss_key_value_set_desc" (.structTy "gss_key_value_set_struct"))))), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "gss_const_key_value_set_t" (.ptr (.const_ (.typedef "gss_key_value_set_desc" (.structTy "gss_key_value_set_struct"))))), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "spnego_gss_acquire_cred_from" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.typedef "gss_cred_usage_t" (.int .i32)), (.typedef "gss_const_key_value_set_t" (.ptr (.const_ (.typedef "gss_key_value_set_desc" (.structTy "gss_key_value_set_struct"))))), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "spnego_gss_acquire_cred" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_acquire_cred (spnego_gss_acquire_cred_inferred_spec prog.tags P0) := by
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

/-- `spnego_gss_compare_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_compare_name`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_compare_name_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_compare_name.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_compare_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_compare_name.retTy rv⌝

theorem spnego_gss_compare_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_compare_name" ++ prog.globalEnv).lookup "gss_compare_name" = none)
    (hce0 : enumConst? prog.tags "gss_compare_name" = none)
    (hcp0 : prog.fnProtos "gss_compare_name" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.ptr (.int .i32))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.ptr (.int .i32))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.ptr (.int .i32))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_compare_name" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.ptr (.int .i32))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "spnego_gss_compare_name" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_compare_name (spnego_gss_compare_name_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_delete_name_attribute`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_delete_name_attribute`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_delete_name_attribute_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_delete_name_attribute.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_delete_name_attribute.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_delete_name_attribute.retTy rv⌝

theorem spnego_gss_delete_name_attribute_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_delete_name_attribute" ++ prog.globalEnv).lookup "gss_delete_name_attribute" = none)
    (hce0 : enumConst? prog.tags "gss_delete_name_attribute" = none)
    (hcp0 : prog.fnProtos "gss_delete_name_attribute" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_delete_name_attribute" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "spnego_gss_delete_name_attribute" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_delete_name_attribute (spnego_gss_delete_name_attribute_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0⟩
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_delete_sec_context`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_delete_sec_context`, `release_spnego_ctx`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def spnego_gss_delete_sec_context_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_delete_sec_context.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_delete_sec_context.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.typedef "spnego_gss_ctx_id_t" (.ptr (.structTy "spnego_ctx_st"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.2.2.1 + 40) : Int)),  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_delete_sec_context.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.typedef "spnego_gss_ctx_id_t" (.ptr (.structTy "spnego_ctx_st"))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)))

theorem spnego_gss_delete_sec_context_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_delete_sec_context" ++ prog.globalEnv).lookup "gss_delete_sec_context" = none)
    (hce0 : enumConst? prog.tags "gss_delete_sec_context" = none)
    (hcp0 : prog.fnProtos "gss_delete_sec_context" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct")))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct")))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct")))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_delete_sec_context" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct")))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0))
    (hcl1 : (prog.fnStatics "spnego_gss_delete_sec_context" ++ prog.globalEnv).lookup "release_spnego_ctx" = none)
    (hce1 : enumConst? prog.tags "release_spnego_ctx" = none)
    (hcp1 : prog.fnProtos "release_spnego_ctx" = some ((PCMFnSpec.handed [(.ptr (.typedef "spnego_gss_ctx_id_t" (.ptr (.structTy "spnego_ctx_st"))))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "spnego_gss_ctx_id_t" (.ptr (.structTy "spnego_ctx_st"))))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "spnego_gss_ctx_id_t" (.ptr (.structTy "spnego_ctx_st"))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "release_spnego_ctx" (PCMFnSpec.handed [(.ptr (.typedef "spnego_gss_ctx_id_t" (.ptr (.structTy "spnego_ctx_st"))))] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "spnego_ctx_st") "ctx_handle" = some (40, (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))))) :
    PCMBodyValid prog cfg ext n "spnego_gss_delete_sec_context" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_delete_sec_context (spnego_gss_delete_sec_context_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_display_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_display_name`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_display_name_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_display_name.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_display_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_display_name.retTy rv⌝

theorem spnego_gss_display_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_display_name" ++ prog.globalEnv).lookup "gss_display_name" = none)
    (hce0 : enumConst? prog.tags "gss_display_name" = none)
    (hcp0 : prog.fnProtos "gss_display_name" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_display_name" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "spnego_gss_display_name" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_display_name (spnego_gss_display_name_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_display_name_ext`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_display_name_ext`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_display_name_ext_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_display_name_ext.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_display_name_ext.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_display_name_ext.retTy rv⌝

theorem spnego_gss_display_name_ext_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_display_name_ext" ++ prog.globalEnv).lookup "gss_display_name_ext" = none)
    (hce0 : enumConst? prog.tags "gss_display_name_ext" = none)
    (hcp0 : prog.fnProtos "gss_display_name_ext" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_display_name_ext" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "spnego_gss_display_name_ext" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_display_name_ext (spnego_gss_display_name_ext_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_duplicate_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_duplicate_name`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_duplicate_name_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_duplicate_name.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_duplicate_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_duplicate_name.retTy rv⌝

theorem spnego_gss_duplicate_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_duplicate_name" ++ prog.globalEnv).lookup "gss_duplicate_name" = none)
    (hce0 : enumConst? prog.tags "gss_duplicate_name" = none)
    (hcp0 : prog.fnProtos "gss_duplicate_name" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.ptr (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.ptr (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.ptr (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_duplicate_name" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.ptr (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "spnego_gss_duplicate_name" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_duplicate_name (spnego_gss_duplicate_name_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0⟩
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_export_cred`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_export_cred`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def spnego_gss_export_cred_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_export_cred.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_export_cred.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct"))) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_export_cred.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct"))) g.2.2.2.2.2.2.2.1

theorem spnego_gss_export_cred_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_export_cred" ++ prog.globalEnv).lookup "gss_export_cred" = none)
    (hce0 : enumConst? prog.tags "gss_export_cred" = none)
    (hcp0 : prog.fnProtos "gss_export_cred" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_export_cred" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("mcred", (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), ("neg_mechs", (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), ("no_ask_integ", (.int .i32))]) "mcred" = some (0, (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct"))))) :
    PCMBodyValid prog cfg ext n "spnego_gss_export_cred" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_export_cred (spnego_gss_export_cred_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_export_name_composite`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_export_name_composite`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_export_name_composite_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_export_name_composite.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_export_name_composite.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_export_name_composite.retTy rv⌝

theorem spnego_gss_export_name_composite_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_export_name_composite" ++ prog.globalEnv).lookup "gss_export_name_composite" = none)
    (hce0 : enumConst? prog.tags "gss_export_name_composite" = none)
    (hcp0 : prog.fnProtos "gss_export_name_composite" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_export_name_composite" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "spnego_gss_export_name_composite" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_export_name_composite (spnego_gss_export_name_composite_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0⟩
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_get_name_attribute`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_get_name_attribute`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_get_name_attribute_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_get_name_attribute.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_get_name_attribute.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_get_name_attribute.retTy rv⌝

theorem spnego_gss_get_name_attribute_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_get_name_attribute" ++ prog.globalEnv).lookup "gss_get_name_attribute" = none)
    (hce0 : enumConst? prog.tags "gss_get_name_attribute" = none)
    (hcp0 : prog.fnProtos "gss_get_name_attribute" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.int .i32)), (.ptr (.int .i32)), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.int .i32))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.int .i32)), (.ptr (.int .i32)), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.int .i32))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.int .i32)), (.ptr (.int .i32)), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.int .i32))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_get_name_attribute" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.int .i32)), (.ptr (.int .i32)), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.int .i32))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "spnego_gss_get_name_attribute" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_get_name_attribute (spnego_gss_get_name_attribute_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, b6, o6, b7, o7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6, _hlim7⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6 _hlim7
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
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
  subst _ha6
  subst _ha7
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_import_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_import_name`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_import_name_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_import_name.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_import_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_import_name.retTy rv⌝

theorem spnego_gss_import_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_import_name" ++ prog.globalEnv).lookup "gss_import_name" = none)
    (hce0 : enumConst? prog.tags "gss_import_name" = none)
    (hcp0 : prog.fnProtos "gss_import_name" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))), (.ptr (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))), (.ptr (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))), (.ptr (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_import_name" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct"))), (.ptr (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "spnego_gss_import_name" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_import_name (spnego_gss_import_name_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_inquire_cred_by_oid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_inquire_cred_by_oid`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def spnego_gss_inquire_cred_by_oid_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_inquire_cred_by_oid.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_inquire_cred_by_oid.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct"))) g.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_inquire_cred_by_oid.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct"))) g.2.2.2.2.2.2.2.2.2.1

theorem spnego_gss_inquire_cred_by_oid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_inquire_cred_by_oid" ++ prog.globalEnv).lookup "gss_inquire_cred_by_oid" = none)
    (hce0 : enumConst? prog.tags "gss_inquire_cred_by_oid" = none)
    (hcp0 : prog.fnProtos "gss_inquire_cred_by_oid" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))), (.ptr (.typedef "gss_buffer_set_t" (.ptr (.structTy "gss_buffer_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))), (.ptr (.typedef "gss_buffer_set_t" (.ptr (.structTy "gss_buffer_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))), (.ptr (.typedef "gss_buffer_set_t" (.ptr (.structTy "gss_buffer_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_inquire_cred_by_oid" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))), (.ptr (.typedef "gss_buffer_set_t" (.ptr (.structTy "gss_buffer_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("mcred", (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), ("neg_mechs", (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), ("no_ask_integ", (.int .i32))]) "mcred" = some (0, (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct"))))) :
    PCMBodyValid prog cfg ext n "spnego_gss_inquire_cred_by_oid" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_inquire_cred_by_oid (spnego_gss_inquire_cred_by_oid_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_inquire_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_inquire_name`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_inquire_name_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_inquire_name.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_inquire_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_inquire_name.retTy rv⌝

theorem spnego_gss_inquire_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_inquire_name" ++ prog.globalEnv).lookup "gss_inquire_name" = none)
    (hce0 : enumConst? prog.tags "gss_inquire_name" = none)
    (hcp0 : prog.fnProtos "gss_inquire_name" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))), (.ptr (.typedef "gss_buffer_set_t" (.ptr (.structTy "gss_buffer_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))), (.ptr (.typedef "gss_buffer_set_t" (.ptr (.structTy "gss_buffer_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))), (.ptr (.typedef "gss_buffer_set_t" (.ptr (.structTy "gss_buffer_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_inquire_name" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.ptr (.int .i32)), (.ptr (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))), (.ptr (.typedef "gss_buffer_set_t" (.ptr (.structTy "gss_buffer_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "spnego_gss_inquire_name" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_inquire_name (spnego_gss_inquire_name_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, gc0⟩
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

/-- `spnego_gss_localname`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_localname`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_localname_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_localname.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_localname.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.null,  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_localname.retTy rv⌝

theorem spnego_gss_localname_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_localname" ++ prog.globalEnv).lookup "gss_localname" = none)
    (hce0 : enumConst? prog.tags "gss_localname" = none)
    (hcp0 : prog.fnProtos "gss_localname" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.typedef "gss_const_OID" (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.typedef "gss_const_OID" (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.typedef "gss_const_OID" (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_localname" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct")))), (.typedef "gss_const_OID" (.ptr (.const_ (.typedef "gss_OID_desc" (.structTy "gss_OID_desc_struct"))))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "spnego_gss_localname" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_localname (spnego_gss_localname_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_map_name_to_any`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_map_name_to_any`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_map_name_to_any_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_map_name_to_any.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_map_name_to_any.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_map_name_to_any.retTy rv⌝

theorem spnego_gss_map_name_to_any_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_map_name_to_any" ++ prog.globalEnv).lookup "gss_map_name_to_any" = none)
    (hce0 : enumConst? prog.tags "gss_map_name_to_any" = none)
    (hcp0 : prog.fnProtos "gss_map_name_to_any" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.int .i32), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.typedef "gss_any_t" (.ptr (.structTy "gss_any"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.int .i32), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.typedef "gss_any_t" (.ptr (.structTy "gss_any"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.int .i32), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.typedef "gss_any_t" (.ptr (.structTy "gss_any"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_map_name_to_any" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.int .i32), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.typedef "gss_any_t" (.ptr (.structTy "gss_any"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "spnego_gss_map_name_to_any" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_map_name_to_any (spnego_gss_map_name_to_any_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, b4, o4, gc0⟩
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
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_process_context_token`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_process_context_token`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_process_context_token_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_process_context_token.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_process_context_token.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 76 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 40) g.2.2.2.2.2.2.1 (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 76) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1, Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_process_context_token.retTy rv⌝

theorem spnego_gss_process_context_token_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_process_context_token" ++ prog.globalEnv).lookup "gss_process_context_token" = none)
    (hce0 : enumConst? prog.tags "gss_process_context_token" = none)
    (hcp0 : prog.fnProtos "gss_process_context_token" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_process_context_token" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "spnego_ctx_st") "opened" = some (76, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "spnego_ctx_st") "ctx_handle" = some (40, (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))))) :
    PCMBodyValid prog cfg ext n "spnego_gss_process_context_token" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_process_context_token (spnego_gss_process_context_token_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v1, v0, gc0⟩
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_release_any_name_mapping`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_release_any_name_mapping`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_release_any_name_mapping_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_release_any_name_mapping.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_release_any_name_mapping.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_release_any_name_mapping.retTy rv⌝

theorem spnego_gss_release_any_name_mapping_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_release_any_name_mapping" ++ prog.globalEnv).lookup "gss_release_any_name_mapping" = none)
    (hce0 : enumConst? prog.tags "gss_release_any_name_mapping" = none)
    (hcp0 : prog.fnProtos "gss_release_any_name_mapping" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.typedef "gss_any_t" (.ptr (.structTy "gss_any"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.typedef "gss_any_t" (.ptr (.structTy "gss_any"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.typedef "gss_any_t" (.ptr (.structTy "gss_any"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_release_any_name_mapping" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.ptr (.typedef "gss_any_t" (.ptr (.structTy "gss_any"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "spnego_gss_release_any_name_mapping" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_release_any_name_mapping (spnego_gss_release_any_name_mapping_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_release_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_release_name`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_release_name_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_release_name.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_release_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_release_name.retTy rv⌝

theorem spnego_gss_release_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_release_name" ++ prog.globalEnv).lookup "gss_release_name" = none)
    (hce0 : enumConst? prog.tags "gss_release_name" = none)
    (hcp0 : prog.fnProtos "gss_release_name" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_release_name" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "spnego_gss_release_name" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_release_name (spnego_gss_release_name_inferred_spec prog.tags P0) := by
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

/-- `spnego_gss_set_name_attribute`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_set_name_attribute`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_set_name_attribute_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_set_name_attribute.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_set_name_attribute.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_set_name_attribute.retTy rv⌝

theorem spnego_gss_set_name_attribute_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_set_name_attribute" ++ prog.globalEnv).lookup "gss_set_name_attribute" = none)
    (hce0 : enumConst? prog.tags "gss_set_name_attribute" = none)
    (hcp0 : prog.fnProtos "gss_set_name_attribute" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.int .i32), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.int .i32), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.int .i32), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_set_name_attribute" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.int .i32), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))), (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct")))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "spnego_gss_set_name_attribute" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_set_name_attribute (spnego_gss_set_name_attribute_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, b4, o4, gc0⟩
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
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_set_neg_mechs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_release_oid_set`, `generic_gss_copy_oid_set`, `gss_set_neg_mechs`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_set_neg_mechs_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_set_neg_mechs.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_set_neg_mechs.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val × G0 × G1 × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))) g.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.ptr g.2.2.1   (Int64.ofInt    (↑(g.2.2.2.1 +       memberBit         (memberBit 0           (if             (CTy.typedef "gss_cred_id_t" (CTy.structTy "gss_cred_id_struct").ptr).bitWidth?.isSome =              true then            max 1 (alignofTy tags (CTy.typedef "gss_cred_id_t" (CTy.structTy "gss_cred_id_struct").ptr))           else sizeofTy tags (CTy.typedef "gss_cred_id_t" (CTy.structTy "gss_cred_id_struct").ptr))           (max 1 (alignofTy tags (CTy.typedef "gss_cred_id_t" (CTy.structTy "gss_cred_id_struct").ptr)))           (CTy.typedef "gss_cred_id_t" (CTy.structTy "gss_cred_id_struct").ptr).bitWidth? +          (CTy.typedef "gss_cred_id_t" (CTy.structTy "gss_cred_id_struct").ptr).bitWidth?.getD           (8 * sizeofTy tags (CTy.typedef "gss_cred_id_t" (CTy.structTy "gss_cred_id_struct").ptr)))         (if           (CTy.typedef "gss_OID_set" (CTy.structTy "gss_OID_set_desc_struct").ptr).bitWidth?.isSome =            true then          max 1 (alignofTy tags (CTy.typedef "gss_OID_set" (CTy.structTy "gss_OID_set_desc_struct").ptr))         else sizeofTy tags (CTy.typedef "gss_OID_set" (CTy.structTy "gss_OID_set_desc_struct").ptr))         (max 1 (alignofTy tags (CTy.typedef "gss_OID_set" (CTy.structTy "gss_OID_set_desc_struct").ptr)))         (CTy.typedef "gss_OID_set" (CTy.structTy "gss_OID_set_desc_struct").ptr).bitWidth? /        8) :     Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.1   (Int64.ofInt    (↑(g.2.2.2.1 +       memberBit         (memberBit 0           (if             (CTy.typedef "gss_cred_id_t" (CTy.structTy "gss_cred_id_struct").ptr).bitWidth?.isSome =              true then            max 1 (alignofTy tags (CTy.typedef "gss_cred_id_t" (CTy.structTy "gss_cred_id_struct").ptr))           else sizeofTy tags (CTy.typedef "gss_cred_id_t" (CTy.structTy "gss_cred_id_struct").ptr))           (max 1 (alignofTy tags (CTy.typedef "gss_cred_id_t" (CTy.structTy "gss_cred_id_struct").ptr)))           (CTy.typedef "gss_cred_id_t" (CTy.structTy "gss_cred_id_struct").ptr).bitWidth? +          (CTy.typedef "gss_cred_id_t" (CTy.structTy "gss_cred_id_struct").ptr).bitWidth?.getD           (8 * sizeofTy tags (CTy.typedef "gss_cred_id_t" (CTy.structTy "gss_cred_id_struct").ptr)))         (if           (CTy.typedef "gss_OID_set" (CTy.structTy "gss_OID_set_desc_struct").ptr).bitWidth?.isSome =            true then          max 1 (alignofTy tags (CTy.typedef "gss_OID_set" (CTy.structTy "gss_OID_set_desc_struct").ptr))         else sizeofTy tags (CTy.typedef "gss_OID_set" (CTy.structTy "gss_OID_set_desc_struct").ptr))         (max 1 (alignofTy tags (CTy.typedef "gss_OID_set" (CTy.structTy "gss_OID_set_desc_struct").ptr)))         (CTy.typedef "gss_OID_set" (CTy.structTy "gss_OID_set_desc_struct").ptr).bitWidth? /        8) :     Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 8) : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_set_neg_mechs.retTy rv⌝

theorem spnego_gss_set_neg_mechs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_set_neg_mechs" ++ prog.globalEnv).lookup "gss_release_oid_set" = none)
    (hce0 : enumConst? prog.tags "gss_release_oid_set" = none)
    (hcp0 : prog.fnProtos "gss_release_oid_set" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_release_oid_set" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0))
    (hcl1 : (prog.fnStatics "spnego_gss_set_neg_mechs" ++ prog.globalEnv).lookup "generic_gss_copy_oid_set" = none)
    (hce1 : enumConst? prog.tags "generic_gss_copy_oid_set" = none)
    (hcp1 : prog.fnProtos "generic_gss_copy_oid_set" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_set_desc" (.structTy "gss_OID_set_desc_struct"))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_set_desc" (.structTy "gss_OID_set_desc_struct"))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_set_desc" (.structTy "gss_OID_set_desc_struct"))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "generic_gss_copy_oid_set" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_set_desc" (.structTy "gss_OID_set_desc_struct"))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1))
    (hcl2 : (prog.fnStatics "spnego_gss_set_neg_mechs" ++ prog.globalEnv).lookup "gss_set_neg_mechs" = none)
    (hce2 : enumConst? prog.tags "gss_set_neg_mechs" = none)
    (hcp2 : prog.fnProtos "gss_set_neg_mechs" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct"))), (.const_ (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct"))), (.const_ (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct"))), (.const_ (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "gss_set_neg_mechs" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct"))), (.const_ (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P2))
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("mcred", (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), ("neg_mechs", (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), ("no_ask_integ", (.int .i32))]) "mcred" = some (0, (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("mcred", (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), ("neg_mechs", (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), ("no_ask_integ", (.int .i32))]) "neg_mechs" = some (8, (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))) :
    PCMBodyValid prog cfg ext n "spnego_gss_set_neg_mechs" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_set_neg_mechs (spnego_gss_set_neg_mechs_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v1, gc0, gc1, gc2, gc3, gc4⟩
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `spnego_gss_set_sec_context_option`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_set_sec_context_option`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def spnego_gss_set_sec_context_option_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_set_sec_context_option.params.map (·.ty)
  retTy := Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_set_sec_context_option.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))) (.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 40) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑(g.2.2.2.2.2.2.2.2.2.1 + 40) : Int)),  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_set_sec_context_option.retTy rv⌝

theorem spnego_gss_set_sec_context_option_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "spnego_gss_set_sec_context_option" ++ prog.globalEnv).lookup "gss_set_sec_context_option" = none)
    (hce0 : enumConst? prog.tags "gss_set_sec_context_option" = none)
    (hcp0 : prog.fnProtos "gss_set_sec_context_option" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct")))), (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))), (.const_ (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct")))), (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))), (.const_ (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct")))), (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))), (.const_ (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_set_sec_context_option" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct")))), (.const_ (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))), (.const_ (.typedef "gss_buffer_t" (.ptr (.structTy "gss_buffer_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "spnego_ctx_st") "ctx_handle" = some (40, (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct"))))) :
    PCMBodyValid prog cfg ext n "spnego_gss_set_sec_context_option" Krb5.LibGssapiSpnego.SpnegoMech.sourceTU_fn_spnego_gss_set_sec_context_option (spnego_gss_set_sec_context_option_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, q, v1, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

end Krb5.Proof.Inferred2.LibGssapiSpnegoSpnegoMech
