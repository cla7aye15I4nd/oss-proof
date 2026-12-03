import Krb5.Code.src.lib.gssapi.krb5.«naming_exts.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/krb5/naming_exts.c`: bodies that call functions

`kg_compare_name`, `kg_duplicate_name`.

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

namespace Krb5.Proof.Inferred2.LibGssapiKrb5NamingExts

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kg_compare_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5_principal_compare`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def kg_compare_name_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.NamingExts.sourceTU_fn_kg_compare_name.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.NamingExts.sourceTU_fn_kg_compare_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiKrb5.NamingExts.sourceTU_fn_kg_compare_name.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.2.2.1

theorem kg_compare_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kg_compare_name" ++ prog.globalEnv).lookup "krb5_principal_compare" = none)
    (hce0 : enumConst? prog.tags "krb5_principal_compare" = none)
    (hcp0 : prog.fnProtos "krb5_principal_compare" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "krb5_boolean" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "krb5_boolean" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "krb5_boolean" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5_principal_compare" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))), (.typedef "krb5_const_principal" (.ptr (.const_ (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))] false (.typedef "krb5_boolean" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_gss_name_rec") "princ" = some (0, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))))) :
    PCMBodyValid prog cfg ext n "kg_compare_name" Krb5.LibGssapiKrb5.NamingExts.sourceTU_fn_kg_compare_name (kg_compare_name_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v1, gc0⟩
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

/-- `kg_duplicate_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_mutex_lock`, `kg_init_name`, `k5_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def kg_duplicate_name_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.NamingExts.sourceTU_fn_kg_duplicate_name.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.NamingExts.sourceTU_fn_kg_duplicate_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val × Val × Val × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 72 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 72) g.2.2.2.2.2.2.1 (.typedef "krb5_authdata_context" (.ptr (.structTy "_krb5_authdata_context"))) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 32) : Int))] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0),  Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑(g.2.2.2.1 + 32) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiKrb5.NamingExts.sourceTU_fn_kg_duplicate_name.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 72) g.2.2.2.2.2.2.1 (.typedef "krb5_authdata_context" (.ptr (.structTy "_krb5_authdata_context"))) g.2.2.2.2.2.2.2.2.2.2.1

theorem kg_duplicate_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "kg_duplicate_name" ++ prog.globalEnv).lookup "k5_mutex_lock" = none)
    (hce0 : enumConst? prog.tags "k5_mutex_lock" = none)
    (hcp0 : prog.fnProtos "k5_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0))
    (hcl1 : (prog.fnStatics "kg_duplicate_name" ++ prog.globalEnv).lookup "kg_init_name" = none)
    (hce1 : enumConst? prog.tags "kg_init_name" = none)
    (hcp1 : prog.fnProtos "kg_init_name" = some ((PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))), (.ptr (.int .i8)), (.ptr (.int .i8)), (.typedef "krb5_authdata_context" (.ptr (.structTy "_krb5_authdata_context"))), (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "krb5_gss_name_t" (.ptr (.structTy "_krb5_gss_name_rec"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).retTy, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))), (.ptr (.int .i8)), (.ptr (.int .i8)), (.typedef "krb5_authdata_context" (.ptr (.structTy "_krb5_authdata_context"))), (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "krb5_gss_name_t" (.ptr (.structTy "_krb5_gss_name_rec"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).paramTys, (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))), (.ptr (.int .i8)), (.ptr (.int .i8)), (.typedef "krb5_authdata_context" (.ptr (.structTy "_krb5_authdata_context"))), (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "krb5_gss_name_t" (.ptr (.structTy "_krb5_gss_name_rec"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "kg_init_name" (PCMFnSpec.handed [(.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))), (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data")))), (.ptr (.int .i8)), (.ptr (.int .i8)), (.typedef "krb5_authdata_context" (.ptr (.structTy "_krb5_authdata_context"))), (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))), (.ptr (.typedef "krb5_gss_name_t" (.ptr (.structTy "_krb5_gss_name_rec"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P1))
    (hcl2 : (prog.fnStatics "kg_duplicate_name" ++ prog.globalEnv).lookup "k5_mutex_unlock" = none)
    (hce2 : enumConst? prog.tags "k5_mutex_unlock" = none)
    (hcp2 : prog.fnProtos "k5_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_gss_name_rec") "lock" = some (32, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_gss_name_rec") "princ" = some (0, (.typedef "krb5_principal" (.ptr (.typedef "krb5_principal_data" (.structTy "krb5_principal_data"))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_gss_name_rec") "service" = some (8, (.ptr (.int .i8))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_krb5_gss_name_rec") "host" = some (16, (.ptr (.int .i8))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_krb5_gss_name_rec") "ad_context" = some (72, (.typedef "krb5_authdata_context" (.ptr (.structTy "_krb5_authdata_context"))))) :
    PCMBodyValid prog cfg ext n "kg_duplicate_name" Krb5.LibGssapiKrb5.NamingExts.sourceTU_fn_kg_duplicate_name (kg_duplicate_name_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v1, v2, v3, gc0, gc1, gc2⟩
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

end Krb5.Proof.Inferred2.LibGssapiKrb5NamingExts
