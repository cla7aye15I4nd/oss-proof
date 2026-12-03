import Krb5.Code.src.lib.gssapi.mechglue.«g_initialize.c»
import Krb5.Proof.Inferred.LibApputilsNetServer
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/lib/gssapi/mechglue/g_initialize.c`: bodies that call functions

`gss_indicate_mechs`, `gssint_mechglue_init`, `initMechList`.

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

namespace Krb5.Proof.Inferred2.LibGssapiMechglueGInitialize

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gss_indicate_mechs`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `gssint_mechglue_initialize_library`, `build_mechSet`, `k5_mutex_lock`, `generic_gss_copy_oid_set`, `k5_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gss_indicate_mechs_inferred_spec (tags : TypeEnv) (b2 : BlockId) (b3 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) {G4 : Type} (P4 : G4 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiMechglue.GInitialize.sourceTU_fn_gss_indicate_mechs.params.map (·.ty)
  retTy := Krb5.LibGssapiMechglue.GInitialize.sourceTU_fn_gss_indicate_mechs.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1 × G2 × G3 × G4
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))) ∗
    P0 g.2.2.2.2.1 [] ∗
    P1 g.2.2.2.2.2.1 [] ∗
    P2 g.2.2.2.2.2.2.1 [Val.ptr b2 0] ∗
    P3 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr b3 0, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P4 g.2.2.2.2.2.2.2.2 [Val.ptr b2 0]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiMechglue.GInitialize.sourceTU_fn_gss_indicate_mechs.retTy rv⌝

theorem gss_indicate_mechs_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {b3 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp} {G4 : Type} {P4 : G4 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gss_indicate_mechs" ++ prog.globalEnv).lookup "gssint_mechglue_initialize_library" = none)
    (hce0 : enumConst? prog.tags "gssint_mechglue_initialize_library" = none)
    (hcp0 : prog.fnProtos "gssint_mechglue_initialize_library" = some ((PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "gssint_mechglue_initialize_library" (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "gss_indicate_mechs" ++ prog.globalEnv).lookup "build_mechSet" = none)
    (hce1 : enumConst? prog.tags "build_mechSet" = none)
    (hcp1 : prog.fnProtos "build_mechSet" = some ((PCMFnSpec.handed ([] : List CTy) false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).retTy, (PCMFnSpec.handed ([] : List CTy) false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "build_mechSet" (PCMFnSpec.handed ([] : List CTy) false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P1))
    (hcl2 : (prog.fnStatics "gss_indicate_mechs" ++ prog.globalEnv).lookup "k5_mutex_lock" = none)
    (hce2 : enumConst? prog.tags "k5_mutex_lock" = none)
    (hcp2 : prog.fnProtos "k5_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2))
    (hcl3 : (prog.fnStatics "gss_indicate_mechs" ++ prog.globalEnv).lookup "generic_gss_copy_oid_set" = none)
    (hce3 : enumConst? prog.tags "generic_gss_copy_oid_set" = none)
    (hcp3 : prog.fnProtos "generic_gss_copy_oid_set" = some ((PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_set_desc" (.structTy "gss_OID_set_desc_struct"))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P3).retTy, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_set_desc" (.structTy "gss_OID_set_desc_struct"))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P3).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_set_desc" (.structTy "gss_OID_set_desc_struct"))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "generic_gss_copy_oid_set" (PCMFnSpec.handed [(.ptr (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.const_ (.ptr (.const_ (.typedef "gss_OID_set_desc" (.structTy "gss_OID_set_desc_struct"))))), (.ptr (.typedef "gss_OID_set" (.ptr (.structTy "gss_OID_set_desc_struct"))))] false (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) P3))
    (hcl4 : (prog.fnStatics "gss_indicate_mechs" ++ prog.globalEnv).lookup "k5_mutex_unlock" = none)
    (hce4 : enumConst? prog.tags "k5_mutex_unlock" = none)
    (hcp4 : prog.fnProtos "k5_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P4).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P4).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P4).variadic))
    (hcv4 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P4))
    (hgv2 : (prog.fnStatics "gss_indicate_mechs" ++ prog.globalEnv).lookup "g_mechSetLock" = some (b2, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hgv3 : (prog.fnStatics "gss_indicate_mechs" ++ prog.globalEnv).lookup "g_mechSet" = some (b3, (.typedef "gss_OID_set_desc" (.structTy "gss_OID_set_desc_struct")))) :
    PCMBodyValid prog cfg ext n "gss_indicate_mechs" Krb5.LibGssapiMechglue.GInitialize.sourceTU_fn_gss_indicate_mechs (gss_indicate_mechs_inferred_spec prog.tags b2 b3 P0 P1 P2 P3 P4) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  have _hcv4 := hcv4 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2, gc3, gc4⟩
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

/-- `gssint_mechglue_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `k5_mutex_finish_init`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
No specification is known here for `add_error_table`, `gss_krb5int_lib_init`, `gss_spnegoint_lib_init`, `gssint_mecherrmap_init`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gssint_mechglue_init_inferred_spec (_tags : TypeEnv) (b0 : BlockId) (_b1 : BlockId) (_b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) {G4 : Type} (P4 : G4 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiMechglue.GInitialize.sourceTU_fn_gssint_mechglue_init.params.map (·.ty)
  retTy := Krb5.LibGssapiMechglue.GInitialize.sourceTU_fn_gssint_mechglue_init.retTy
  ghost := G0 × G2 × G3 × G4
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g.1 [Val.ptr b0 0] ∗
    P2 g.2.1 [] ∗
    P3 g.2.2.1 [] ∗
    P4 g.2.2.2 []
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiMechglue.GInitialize.sourceTU_fn_gssint_mechglue_init.retTy rv⌝

theorem gssint_mechglue_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {b1 : BlockId} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp} {G4 : Type} {P4 : G4 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gssint_mechglue_init" ++ prog.globalEnv).lookup "add_error_table" = none)
    (hce0 : enumConst? prog.tags "add_error_table" = none)
    (hcp0 : prog.fnProtos "add_error_table" = some ((PCMFnSpec.handed [(.ptr (.const_ (.structTy "error_table")))] false (.typedef "errcode_t" (.int .i64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "error_table")))] false (.typedef "errcode_t" (.int .i64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "error_table")))] false (.typedef "errcode_t" (.int .i64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "add_error_table" (PCMFnSpec.handed [(.ptr (.const_ (.structTy "error_table")))] false (.typedef "errcode_t" (.int .i64)) P0))
    (hcl1 : (prog.fnStatics "gssint_mechglue_init" ++ prog.globalEnv).lookup "k5_mutex_finish_init" = none)
    (hce1 : enumConst? prog.tags "k5_mutex_finish_init" = none)
    (hcp1 : prog.fnProtos "k5_mutex_finish_init" = some ((Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_finish_init" (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags))
    (hcl2 : (prog.fnStatics "gssint_mechglue_init" ++ prog.globalEnv).lookup "gss_krb5int_lib_init" = none)
    (hce2 : enumConst? prog.tags "gss_krb5int_lib_init" = none)
    (hcp2 : prog.fnProtos "gss_krb5int_lib_init" = some ((PCMFnSpec.handed ([] : List CTy) false (.int .i32) P2).retTy, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P2).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "gss_krb5int_lib_init" (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P2))
    (hcl3 : (prog.fnStatics "gssint_mechglue_init" ++ prog.globalEnv).lookup "gss_spnegoint_lib_init" = none)
    (hce3 : enumConst? prog.tags "gss_spnegoint_lib_init" = none)
    (hcp3 : prog.fnProtos "gss_spnegoint_lib_init" = some ((PCMFnSpec.handed ([] : List CTy) false (.int .i32) P3).retTy, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P3).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "gss_spnegoint_lib_init" (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P3))
    (hcl4 : (prog.fnStatics "gssint_mechglue_init" ++ prog.globalEnv).lookup "gssint_mecherrmap_init" = none)
    (hce4 : enumConst? prog.tags "gssint_mecherrmap_init" = none)
    (hcp4 : prog.fnProtos "gssint_mecherrmap_init" = some ((PCMFnSpec.handed ([] : List CTy) false (.int .i32) P4).retTy, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P4).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P4).variadic))
    (hcv4 : ∀ i, PCMFnValid prog cfg ext i "gssint_mecherrmap_init" (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P4))
    (hgv0 : (prog.fnStatics "gssint_mechglue_init" ++ prog.globalEnv).lookup "et_ggss_error_table" = some (b0, (.const_ (.structTy "error_table"))))
    (hgv1 : (prog.fnStatics "gssint_mechglue_init" ++ prog.globalEnv).lookup "g_mechSetLock" = some (b1, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hgv2 : (prog.fnStatics "gssint_mechglue_init" ++ prog.globalEnv).lookup "g_mechListLock" = some (b2, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "gssint_mechglue_init" Krb5.LibGssapiMechglue.GInitialize.sourceTU_fn_gssint_mechglue_init (gssint_mechglue_init_inferred_spec prog.tags b0 b1 b2 P0 P2 P3 P4) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  have _hcv4 := hcv4 n
  pcm_enter
  rcases _g with ⟨gc0, gc1, gc2, gc3⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `initMechList`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `updateMechList`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def initMechList_inferred_spec (tags : TypeEnv) (b0 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.LibGssapiMechglue.GInitialize.sourceTU_fn_initMechList.params.map (·.ty)
  retTy := Krb5.LibGssapiMechglue.GInitialize.sourceTU_fn_initMechList.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsToRW tags b0 0 (.int .i32) (.int .i32 g.1) ∗
    P0 g.2 []
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibGssapiMechglue.GInitialize.sourceTU_fn_initMechList.retTy rv⌝

theorem initMechList_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "initMechList" ++ prog.globalEnv).lookup "updateMechList" = none)
    (hce0 : enumConst? prog.tags "updateMechList" = none)
    (hcp0 : prog.fnProtos "updateMechList" = some ((PCMFnSpec.handed ([] : List CTy) false .void P0).retTy, (PCMFnSpec.handed ([] : List CTy) false .void P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "updateMechList" (PCMFnSpec.handed ([] : List CTy) false .void P0))
    (hgv0 : (prog.fnStatics "initMechList" ++ prog.globalEnv).lookup "lazy_init" = some (b0, (.int .i32))) :
    PCMBodyValid prog cfg ext n "initMechList" Krb5.LibGssapiMechglue.GInitialize.sourceTU_fn_initMechList (initMechList_inferred_spec prog.tags b0 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨v0, gc0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

end Krb5.Proof.Inferred2.LibGssapiMechglueGInitialize
