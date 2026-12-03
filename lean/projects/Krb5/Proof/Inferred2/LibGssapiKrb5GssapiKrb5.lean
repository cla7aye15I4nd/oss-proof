import Krb5.Code.src.lib.gssapi.krb5.«gssapi_krb5.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/krb5/gssapi_krb5.c`: bodies that call functions

`gss_krb5int_initialize_library`, `gss_krb5int_lib_fini`, `kg_caller_provided_ccache_name`,
`kg_get_defcred`.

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

namespace Krb5.Proof.Inferred2.LibGssapiKrb5GssapiKrb5

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gss_krb5int_initialize_library`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssint_mechglue_initialize_library`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gss_krb5int_initialize_library_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.GssapiKrb5.sourceTU_fn_gss_krb5int_initialize_library.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.GssapiKrb5.sourceTU_fn_gss_krb5int_initialize_library.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g []
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.GssapiKrb5.sourceTU_fn_gss_krb5int_initialize_library.retTy rv⌝

theorem gss_krb5int_initialize_library_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gss_krb5int_initialize_library" ++ prog.globalEnv).lookup "gssint_mechglue_initialize_library" = none)
    (hce0 : enumConst? prog.tags "gssint_mechglue_initialize_library" = none)
    (hcp0 : prog.fnProtos "gssint_mechglue_initialize_library" = some ((PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssint_mechglue_initialize_library" (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "gss_krb5int_initialize_library" Krb5.LibGssapiKrb5.GssapiKrb5.sourceTU_fn_gss_krb5int_initialize_library (gss_krb5int_initialize_library_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gss_krb5int_lib_fini`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `remove_error_table`, `krb5int_key_delete`, `k5_os_mutex_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gss_krb5int_lib_fini_inferred_spec (_tags : TypeEnv) (b0 : BlockId) (b1 : BlockId) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.GssapiKrb5.sourceTU_fn_gss_krb5int_lib_fini.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.GssapiKrb5.sourceTU_fn_gss_krb5int_lib_fini.retTy
  ghost := G0 × G1 × G1 × G1 × G2 × G2
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g.1 [Val.ptr b0 0] ∗
    P1 g.2.1 [ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 1).toInt else (↑(BitVec.ofInt 32 1).toNat : Int))] ∗
    P1 g.2.2.1 [ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))] ∗
    P1 g.2.2.2.1 [ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 3).toInt else (↑(BitVec.ofInt 32 3).toNat : Int))] ∗
    P2 g.2.2.2.2.1 [Val.ptr b1 0] ∗
    P2 g.2.2.2.2.2 [Val.ptr b2 0]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.GssapiKrb5.sourceTU_fn_gss_krb5int_lib_fini.retTy rv⌝

theorem gss_krb5int_lib_fini_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {b1 : BlockId} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gss_krb5int_lib_fini" ++ prog.globalEnv).lookup "remove_error_table" = none)
    (hce0 : enumConst? prog.tags "remove_error_table" = none)
    (hcp0 : prog.fnProtos "remove_error_table" = some ((PCMFnSpec.handed [(.ptr (.const_ (.structTy "error_table")))] false (.typedef "errcode_t" (.int .i64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "error_table")))] false (.typedef "errcode_t" (.int .i64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "error_table")))] false (.typedef "errcode_t" (.int .i64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "remove_error_table" (PCMFnSpec.handed [(.ptr (.const_ (.structTy "error_table")))] false (.typedef "errcode_t" (.int .i64)) P0))
    (hcl1 : (prog.fnStatics "gss_krb5int_lib_fini" ++ prog.globalEnv).lookup "krb5int_key_delete" = none)
    (hce1 : enumConst? prog.tags "krb5int_key_delete" = none)
    (hcp1 : prog.fnProtos "krb5int_key_delete" = some ((PCMFnSpec.handed [(.typedef "k5_key_t" (.int .u32))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.typedef "k5_key_t" (.int .u32))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.typedef "k5_key_t" (.int .u32))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "krb5int_key_delete" (PCMFnSpec.handed [(.typedef "k5_key_t" (.int .u32))] false (.int .i32) P1))
    (hcl2 : (prog.fnStatics "gss_krb5int_lib_fini" ++ prog.globalEnv).lookup "k5_os_mutex_destroy" = none)
    (hce2 : enumConst? prog.tags "k5_os_mutex_destroy" = none)
    (hcp2 : prog.fnProtos "k5_os_mutex_destroy" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_os_mutex_destroy" (PCMFnSpec.handed [(.ptr (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))] false (.int .i32) P2))
    (hen0 : enumConst? prog.tags "K5_KEY_GSS_KRB5_SET_CCACHE_OLD_NAME" = some 1)
    (hgl0 : (prog.fnStatics "gss_krb5int_lib_fini" ++ prog.globalEnv).lookup "K5_KEY_GSS_KRB5_SET_CCACHE_OLD_NAME" = none)
    (hen1 : enumConst? prog.tags "K5_KEY_GSS_KRB5_CCACHE_NAME" = some 2)
    (hgl1 : (prog.fnStatics "gss_krb5int_lib_fini" ++ prog.globalEnv).lookup "K5_KEY_GSS_KRB5_CCACHE_NAME" = none)
    (hen2 : enumConst? prog.tags "K5_KEY_GSS_KRB5_ERROR_MESSAGE" = some 3)
    (hgl2 : (prog.fnStatics "gss_krb5int_lib_fini" ++ prog.globalEnv).lookup "K5_KEY_GSS_KRB5_ERROR_MESSAGE" = none)
    (hgv0 : (prog.fnStatics "gss_krb5int_lib_fini" ++ prog.globalEnv).lookup "et_k5g_error_table" = some (b0, (.const_ (.structTy "error_table"))))
    (hgv1 : (prog.fnStatics "gss_krb5int_lib_fini" ++ prog.globalEnv).lookup "kg_kdc_flag_mutex" = some (b1, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hgv2 : (prog.fnStatics "gss_krb5int_lib_fini" ++ prog.globalEnv).lookup "gssint_krb5_keytab_lock" = some (b2, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "gss_krb5int_lib_fini" Krb5.LibGssapiKrb5.GssapiKrb5.sourceTU_fn_gss_krb5int_lib_fini (gss_krb5int_lib_fini_inferred_spec prog.tags b0 b1 b2 P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨gc0, gc1, gc2, gc3, gc4, gc5⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kg_caller_provided_ccache_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5int_getspecific`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def kg_caller_provided_ccache_name_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.GssapiKrb5.sourceTU_fn_kg_caller_provided_ccache_name.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.GssapiKrb5.sourceTU_fn_kg_caller_provided_ccache_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32) ∗
    P0 g.2.2.2.2 [ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 2).toInt else (↑(BitVec.ofInt 32 2).toNat : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiKrb5.GssapiKrb5.sourceTU_fn_kg_caller_provided_ccache_name.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .i32)

theorem kg_caller_provided_ccache_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kg_caller_provided_ccache_name" ++ prog.globalEnv).lookup "krb5int_getspecific" = none)
    (hce0 : enumConst? prog.tags "krb5int_getspecific" = none)
    (hcp0 : prog.fnProtos "krb5int_getspecific" = some ((PCMFnSpec.handed [(.typedef "k5_key_t" (.int .u32))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.typedef "k5_key_t" (.int .u32))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.typedef "k5_key_t" (.int .u32))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5int_getspecific" (PCMFnSpec.handed [(.typedef "k5_key_t" (.int .u32))] false (.ptr .void) P0))
    (hen0 : enumConst? prog.tags "K5_KEY_GSS_KRB5_CCACHE_NAME" = some 2)
    (hgl0 : (prog.fnStatics "kg_caller_provided_ccache_name" ++ prog.globalEnv).lookup "K5_KEY_GSS_KRB5_CCACHE_NAME" = none) :
    PCMBodyValid prog cfg ext n "kg_caller_provided_ccache_name" Krb5.LibGssapiKrb5.GssapiKrb5.sourceTU_fn_kg_caller_provided_ccache_name (kg_caller_provided_ccache_name_inferred_spec prog.tags P0) := by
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

/-- `kg_get_defcred`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_gss_acquire_cred`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def kg_get_defcred_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.GssapiKrb5.sourceTU_fn_kg_get_defcred.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.GssapiKrb5.sourceTU_fn_kg_get_defcred.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.null,  Val.int IntKind.u32   (BitVec.ofInt IntKind.u32.bits    (if IntKind.u64.signed = true then (BitVec.ofInt IntKind.u64.bits 4294967295).toInt    else (↑(BitVec.ofInt IntKind.u64.bits 4294967295).toNat : Int))),  Val.null, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.null,  Val.null]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiKrb5.GssapiKrb5.sourceTU_fn_kg_get_defcred.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))

theorem kg_get_defcred_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kg_get_defcred" ++ prog.globalEnv).lookup "krb5_gss_acquire_cred" = none)
    (hce0 : enumConst? prog.tags "krb5_gss_acquire_cred" = none)
    (hcp0 : prog.fnProtos "krb5_gss_acquire_cred" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))), (.typedef "gss_cred_usage_t" (.int .i32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))), (.typedef "gss_cred_usage_t" (.int .i32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))), (.typedef "gss_cred_usage_t" (.int .i32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_gss_acquire_cred" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))), (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))), (.typedef "gss_cred_usage_t" (.int .i32)), (.ptr (.typedef "gss_cred_id_t" (.ptr (.structTy "gss_cred_id_struct")))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct")))), (.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0)) :
    PCMBodyValid prog cfg ext n "kg_get_defcred" Krb5.LibGssapiKrb5.GssapiKrb5.sourceTU_fn_kg_get_defcred (kg_get_defcred_inferred_spec prog.tags P0) := by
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

end Krb5.Proof.Inferred2.LibGssapiKrb5GssapiKrb5
