import Krb5.Code.src.util.support.«errors.c»
import Krb5.Proof.Inferred.LibApputilsNetServer
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/util/support/errors.c`: bodies that call functions

`k5_clear_error`, `k5_free_error`, `k5_set_error_info_callout_fn`, `krb5int_err_init`.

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

namespace Krb5.Proof.Inferred2.UtilSupportErrors

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_clear_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_free_error`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_clear_error_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.Errors.sourceTU_fn_k5_clear_error.params.map (·.ty)
  retTy := Krb5.UtilSupport.Errors.sourceTU_fn_k5_clear_error.retTy
  ghost := BlockId × Nat × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 8) (.ptr (.int .i8)) g.2.2.1 ∗
    P0 g.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilSupport.Errors.sourceTU_fn_k5_clear_error.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.int .i8))

theorem k5_clear_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_clear_error" ++ prog.globalEnv).lookup "k5_free_error" = none)
    (hce0 : enumConst? prog.tags "k5_free_error" = none)
    (hcp0 : prog.fnProtos "k5_free_error" = some ((PCMFnSpec.handed [(.ptr (.structTy "errinfo")), (.ptr (.const_ (.int .i8)))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "errinfo")), (.ptr (.const_ (.int .i8)))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "errinfo")), (.ptr (.const_ (.int .i8)))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_free_error" (PCMFnSpec.handed [(.ptr (.structTy "errinfo")), (.ptr (.const_ (.int .i8)))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "errinfo") "msg" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "k5_clear_error" Krb5.UtilSupport.Errors.sourceTU_fn_k5_clear_error (k5_clear_error_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_free_error`: footprint inferred by `pcm_infer_fn`.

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
def k5_free_error_inferred_spec (tags : TypeEnv) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.Errors.sourceTU_fn_k5_free_error.params.map (·.ty)
  retTy := Krb5.UtilSupport.Errors.sourceTU_fn_k5_free_error.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags b2 0 g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilSupport.Errors.sourceTU_fn_k5_free_error.retTy rv⌝

theorem k5_free_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_free_error" ++ prog.globalEnv).lookup "free" = none)
    (hce0 : enumConst? prog.tags "free" = none)
    (hcp0 : prog.fnProtos "free" = some ((PCMFnSpec.handed [(.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "free" (PCMFnSpec.handed [(.ptr .void)] false .void P0))
    (hgv2 : (prog.fnStatics "k5_free_error" ++ prog.globalEnv).lookup "oom_msg" = some (b2, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "k5_free_error" Krb5.UtilSupport.Errors.sourceTU_fn_k5_free_error (k5_free_error_inferred_spec prog.tags b2 P0) := by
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

/-- `k5_set_error_info_callout_fn`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `krb5int_call_thread_support_init`, `k5_mutex_lock`, `k5_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_set_error_info_callout_fn_inferred_spec (tags : TypeEnv) (b1 : BlockId) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.Errors.sourceTU_fn_k5_set_error_info_callout_fn.params.map (·.ty)
  retTy := Krb5.UtilSupport.Errors.sourceTU_fn_k5_set_error_info_callout_fn.retTy
  ghost := Val × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [g.1]⌝ ∗
    PointsToAny tags b2 0 (.fnPtr (.ptr (.const_ (.int .i8))) [(.int .i64)] false) ∗
    P0 g.2.1 [] ∗
    P1 g.2.2.1 [Val.ptr b1 0] ∗
    P2 g.2.2.2 [Val.ptr b1 0]
  post := fun _ _ rv =>
    ⌜PCMRetCanon Krb5.UtilSupport.Errors.sourceTU_fn_k5_set_error_info_callout_fn.retTy rv⌝ ∗
    PointsToAny tags b2 0 (.fnPtr (.ptr (.const_ (.int .i8))) [(.int .i64)] false)

theorem k5_set_error_info_callout_fn_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "k5_set_error_info_callout_fn" ++ prog.globalEnv).lookup "krb5int_call_thread_support_init" = none)
    (hce0 : enumConst? prog.tags "krb5int_call_thread_support_init" = none)
    (hcp0 : prog.fnProtos "krb5int_call_thread_support_init" = some ((PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "krb5int_call_thread_support_init" (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "k5_set_error_info_callout_fn" ++ prog.globalEnv).lookup "k5_mutex_lock" = none)
    (hce1 : enumConst? prog.tags "k5_mutex_lock" = none)
    (hcp1 : prog.fnProtos "k5_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P1))
    (hcl2 : (prog.fnStatics "k5_set_error_info_callout_fn" ++ prog.globalEnv).lookup "k5_mutex_unlock" = none)
    (hce2 : enumConst? prog.tags "k5_mutex_unlock" = none)
    (hcp2 : prog.fnProtos "k5_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P2))
    (hgv1 : (prog.fnStatics "k5_set_error_info_callout_fn" ++ prog.globalEnv).lookup "krb5int_error_info_support_mutex" = some (b1, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))]))))))
    (hgv2 : (prog.fnStatics "k5_set_error_info_callout_fn" ++ prog.globalEnv).lookup "fptr" = some (b2, (.fnPtr (.ptr (.const_ (.int .i8))) [(.int .i64)] false))) :
    PCMBodyValid prog cfg ext n "k5_set_error_info_callout_fn" Krb5.UtilSupport.Errors.sourceTU_fn_k5_set_error_info_callout_fn (k5_set_error_info_callout_fn_inferred_spec prog.tags b1 b2 P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨_x0, gc0, gc1, gc2⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5int_err_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `k5_mutex_finish_init`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def krb5int_err_init_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := Krb5.UtilSupport.Errors.sourceTU_fn_krb5int_err_init.params.map (·.ty)
  retTy := Krb5.UtilSupport.Errors.sourceTU_fn_krb5int_err_init.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilSupport.Errors.sourceTU_fn_krb5int_err_init.retTy rv⌝

theorem krb5int_err_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hcl0 : (prog.fnStatics "krb5int_err_init" ++ prog.globalEnv).lookup "k5_mutex_finish_init" = none)
    (hce0 : enumConst? prog.tags "k5_mutex_finish_init" = none)
    (hcp0 : prog.fnProtos "k5_mutex_finish_init" = some ((Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).retTy, (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).paramTys, (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_finish_init" (Krb5.Proof.Inferred.LibApputilsNetServer.k5_mutex_finish_init_inferred_spec prog.tags))
    (hgv0 : (prog.fnStatics "krb5int_err_init" ++ prog.globalEnv).lookup "krb5int_error_info_support_mutex" = some (b0, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "krb5int_err_init" Krb5.UtilSupport.Errors.sourceTU_fn_krb5int_err_init (krb5int_err_init_inferred_spec prog.tags b0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  pcm_run

end

end Krb5.Proof.Inferred2.UtilSupportErrors
