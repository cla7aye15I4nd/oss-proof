import Krb5.Code.src.lib.gssapi.krb5.«init_sec_context.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/krb5/init_sec_context.c`: bodies that call functions

`krb5_gss_init_context`, `krb5int_gss_use_kdc_context`.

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

namespace Krb5.Proof.Inferred2.LibGssapiKrb5InitSecContext

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_gss_init_context`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_krb5int_initialize_library`, `k5_mutex_lock`, `k5_mutex_unlock`, `krb5int_init_context_kdc`, `krb5_init_context`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5_gss_init_context_inferred_spec (tags : TypeEnv) (b1 : BlockId) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) {G4 : Type} (P4 : G4 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.InitSecContext.sourceTU_fn_krb5_gss_init_context.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.InitSecContext.sourceTU_fn_krb5_gss_init_context.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × G0 × G1 × G2 × G3 × G4
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags b2 0 g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    P0 g.2.2.2.2.1 [] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr b1 0] ∗
    P2 g.2.2.2.2.2.2.1 [Val.ptr b1 0] ∗
    P3 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P4 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.InitSecContext.sourceTU_fn_krb5_gss_init_context.retTy rv⌝

theorem krb5_gss_init_context_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp} {G4 : Type} {P4 : G4 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5_gss_init_context" ++ prog.globalEnv).lookup "gss_krb5int_initialize_library" = none)
    (hce0 : enumConst? prog.tags "gss_krb5int_initialize_library" = none)
    (hcp0 : prog.fnProtos "gss_krb5int_initialize_library" = some ((PCMFnSpec.handed ([] : List CTy) false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_krb5int_initialize_library" (PCMFnSpec.handed ([] : List CTy) false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0))
    (hcl1 : (prog.fnStatics "krb5_gss_init_context" ++ prog.globalEnv).lookup "k5_mutex_lock" = none)
    (hce1 : enumConst? prog.tags "k5_mutex_lock" = none)
    (hcp1 : prog.fnProtos "k5_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5_gss_init_context" ++ prog.globalEnv).lookup "k5_mutex_unlock" = none)
    (hce2 : enumConst? prog.tags "k5_mutex_unlock" = none)
    (hcp2 : prog.fnProtos "k5_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2))
    (hcl3 : (prog.fnStatics "krb5_gss_init_context" ++ prog.globalEnv).lookup "krb5int_init_context_kdc" = none)
    (hce3 : enumConst? prog.tags "krb5int_init_context_kdc" = none)
    (hcp3 : prog.fnProtos "krb5int_init_context_kdc" = some ((PCMFnSpec.handed [(.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P3).retTy, (PCMFnSpec.handed [(.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P3).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "krb5int_init_context_kdc" (PCMFnSpec.handed [(.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P3))
    (hcl4 : (prog.fnStatics "krb5_gss_init_context" ++ prog.globalEnv).lookup "krb5_init_context" = none)
    (hce4 : enumConst? prog.tags "krb5_init_context" = none)
    (hcp4 : prog.fnProtos "krb5_init_context" = some ((PCMFnSpec.handed [(.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P4).retTy, (PCMFnSpec.handed [(.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P4).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P4).variadic))
    (hcv4 : ∀ i, PCMFnValid prog cfg ext i "krb5_init_context" (PCMFnSpec.handed [(.ptr (.typedef "krb5_context" (.ptr (.structTy "_krb5_context"))))] false (.typedef "krb5_error_code" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) P4))
    (hgv1 : (prog.fnStatics "krb5_gss_init_context" ++ prog.globalEnv).lookup "kg_kdc_flag_mutex" = some (b1, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hgv2 : (prog.fnStatics "krb5_gss_init_context" ++ prog.globalEnv).lookup "kdc_flag" = some (b2, (.int .i32))) :
    PCMBodyValid prog cfg ext n "krb5_gss_init_context" Krb5.LibGssapiKrb5.InitSecContext.sourceTU_fn_krb5_gss_init_context (krb5_gss_init_context_inferred_spec prog.tags b1 b2 P0 P1 P2 P3 P4) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  have _hcv4 := hcv4 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0, gc1, gc2, gc3, gc4⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5int_gss_use_kdc_context`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gss_krb5int_initialize_library`, `k5_mutex_lock`, `k5_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5int_gss_use_kdc_context_inferred_spec (tags : TypeEnv) (b4 : BlockId) (b5 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.InitSecContext.sourceTU_fn_krb5int_gss_use_kdc_context.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.InitSecContext.sourceTU_fn_krb5int_gss_use_kdc_context.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsToAny tags b5 0 (.int .i32) ∗
    P0 g.2.2.2.2.2.2.2.2.1 [] ∗
    P1 g.2.2.2.2.2.2.2.2.2.1 [Val.ptr b4 0] ∗
    P2 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr b4 0]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiKrb5.InitSecContext.sourceTU_fn_krb5int_gss_use_kdc_context.retTy rv⌝

theorem krb5int_gss_use_kdc_context_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b4 : BlockId} {b5 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "krb5int_gss_use_kdc_context" ++ prog.globalEnv).lookup "gss_krb5int_initialize_library" = none)
    (hce0 : enumConst? prog.tags "gss_krb5int_initialize_library" = none)
    (hcp0 : prog.fnProtos "gss_krb5int_initialize_library" = some ((PCMFnSpec.handed ([] : List CTy) false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gss_krb5int_initialize_library" (PCMFnSpec.handed ([] : List CTy) false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P0))
    (hcl1 : (prog.fnStatics "krb5int_gss_use_kdc_context" ++ prog.globalEnv).lookup "k5_mutex_lock" = none)
    (hce1 : enumConst? prog.tags "k5_mutex_lock" = none)
    (hcp1 : prog.fnProtos "k5_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1))
    (hcl2 : (prog.fnStatics "krb5int_gss_use_kdc_context" ++ prog.globalEnv).lookup "k5_mutex_unlock" = none)
    (hce2 : enumConst? prog.tags "k5_mutex_unlock" = none)
    (hcp2 : prog.fnProtos "k5_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2))
    (hgv4 : (prog.fnStatics "krb5int_gss_use_kdc_context" ++ prog.globalEnv).lookup "kg_kdc_flag_mutex" = some (b4, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hgv5 : (prog.fnStatics "krb5int_gss_use_kdc_context" ++ prog.globalEnv).lookup "kdc_flag" = some (b5, (.int .i32))) :
    PCMBodyValid prog cfg ext n "krb5int_gss_use_kdc_context" Krb5.LibGssapiKrb5.InitSecContext.sourceTU_fn_krb5int_gss_use_kdc_context (krb5int_gss_use_kdc_context_inferred_spec prog.tags b4 b5 P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, gc0, gc1, gc2⟩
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

end Krb5.Proof.Inferred2.LibGssapiKrb5InitSecContext
