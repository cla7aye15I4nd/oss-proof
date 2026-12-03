import Krb5.Code.src.util.et.«com_err.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `src/util/et/com_err.c`: bodies that call functions

`com_err_lock_hook_handle`, `reset_com_err_hook`, `set_com_err_hook`.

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

namespace Krb5.Proof.Inferred2.UtilEtComErr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `com_err_lock_hook_handle`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `k5_mutex_lock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def com_err_lock_hook_handle_inferred_spec (_tags : TypeEnv) (b0 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilEt.ComErr.sourceTU_fn_com_err_lock_hook_handle.params.map (·.ty)
  retTy := Krb5.UtilEt.ComErr.sourceTU_fn_com_err_lock_hook_handle.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g [Val.ptr b0 0]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilEt.ComErr.sourceTU_fn_com_err_lock_hook_handle.retTy rv⌝

theorem com_err_lock_hook_handle_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "com_err_lock_hook_handle" ++ prog.globalEnv).lookup "k5_mutex_lock" = none)
    (hce0 : enumConst? prog.tags "k5_mutex_lock" = none)
    (hcp0 : prog.fnProtos "k5_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P0))
    (hgv0 : (prog.fnStatics "com_err_lock_hook_handle" ++ prog.globalEnv).lookup "com_err_hook_lock" = some (b0, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "com_err_lock_hook_handle" Krb5.UtilEt.ComErr.sourceTU_fn_com_err_lock_hook_handle (com_err_lock_hook_handle_inferred_spec prog.tags b0 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `reset_com_err_hook`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `com_err_finish_init`, `abort`, `com_err_lock_hook_handle`, `k5_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def reset_com_err_hook_inferred_spec (tags : TypeEnv) (b0 : BlockId) (b1 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilEt.ComErr.sourceTU_fn_reset_com_err_hook.params.map (·.ty)
  retTy := Krb5.UtilEt.ComErr.sourceTU_fn_reset_com_err_hook.retTy
  ghost := Val × G0 × G1 × G2 × G3
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsToRW tags b0 0 (.typedef "et_old_error_hook_func" (.fnPtr .void [(.ptr (.const_ (.int .i8))), (.typedef "errcode_t" (.int .i64)), (.ptr (.const_ (.int .i8))), .vaList] false)) g.1 ∗
    P0 g.2.1 [] ∗
    P1 g.2.2.1 [] ∗
    P2 g.2.2.2.1 [] ∗
    P3 g.2.2.2.2 [Val.ptr b1 0]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilEt.ComErr.sourceTU_fn_reset_com_err_hook.retTy rv⌝

theorem reset_com_err_hook_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId} {b1 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "reset_com_err_hook" ++ prog.globalEnv).lookup "com_err_finish_init" = none)
    (hce0 : enumConst? prog.tags "com_err_finish_init" = none)
    (hcp0 : prog.fnProtos "com_err_finish_init" = some ((PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "com_err_finish_init" (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "reset_com_err_hook" ++ prog.globalEnv).lookup "abort" = none)
    (hce1 : enumConst? prog.tags "abort" = none)
    (hcp1 : prog.fnProtos "abort" = some ((PCMFnSpec.handed ([] : List CTy) false .void P1).retTy, (PCMFnSpec.handed ([] : List CTy) false .void P1).paramTys, (PCMFnSpec.handed ([] : List CTy) false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "abort" (PCMFnSpec.handed ([] : List CTy) false .void P1))
    (hcl2 : (prog.fnStatics "reset_com_err_hook" ++ prog.globalEnv).lookup "com_err_lock_hook_handle" = none)
    (hce2 : enumConst? prog.tags "com_err_lock_hook_handle" = none)
    (hcp2 : prog.fnProtos "com_err_lock_hook_handle" = some ((PCMFnSpec.handed ([] : List CTy) false .void P2).retTy, (PCMFnSpec.handed ([] : List CTy) false .void P2).paramTys, (PCMFnSpec.handed ([] : List CTy) false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "com_err_lock_hook_handle" (PCMFnSpec.handed ([] : List CTy) false .void P2))
    (hcl3 : (prog.fnStatics "reset_com_err_hook" ++ prog.globalEnv).lookup "k5_mutex_unlock" = none)
    (hce3 : enumConst? prog.tags "k5_mutex_unlock" = none)
    (hcp3 : prog.fnProtos "k5_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P3).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P3).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P3))
    (hgv0 : (prog.fnStatics "reset_com_err_hook" ++ prog.globalEnv).lookup "com_err_hook" = some (b0, (.typedef "et_old_error_hook_func" (.fnPtr .void [(.ptr (.const_ (.int .i8))), (.typedef "errcode_t" (.int .i64)), (.ptr (.const_ (.int .i8))), .vaList] false))))
    (hgv1 : (prog.fnStatics "reset_com_err_hook" ++ prog.globalEnv).lookup "com_err_hook_lock" = some (b1, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "reset_com_err_hook" Krb5.UtilEt.ComErr.sourceTU_fn_reset_com_err_hook (reset_com_err_hook_inferred_spec prog.tags b0 b1 P0 P1 P2 P3) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨v0, gc0, gc1, gc2, gc3⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `set_com_err_hook`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `com_err_finish_init`, `abort`, `com_err_lock_hook_handle`, `k5_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def set_com_err_hook_inferred_spec (tags : TypeEnv) (b1 : BlockId) (b2 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) {G3 : Type} (P3 : G3 → List Val → PProp) : PCMFnSpec where
  paramTys := Krb5.UtilEt.ComErr.sourceTU_fn_set_com_err_hook.params.map (·.ty)
  retTy := Krb5.UtilEt.ComErr.sourceTU_fn_set_com_err_hook.retTy
  ghost := Val × Val × G0 × G1 × G2 × G3
  pre := fun g args =>
    ⌜args = [g.1]⌝ ∗
    PointsToRW tags b1 0 (.typedef "et_old_error_hook_func" (.fnPtr .void [(.ptr (.const_ (.int .i8))), (.typedef "errcode_t" (.int .i64)), (.ptr (.const_ (.int .i8))), .vaList] false)) g.2.1 ∗
    P0 g.2.2.1 [] ∗
    P1 g.2.2.2.1 [] ∗
    P2 g.2.2.2.2.1 [] ∗
    P3 g.2.2.2.2.2 [Val.ptr b2 0]
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilEt.ComErr.sourceTU_fn_set_com_err_hook.retTy rv⌝

theorem set_com_err_hook_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId} {b2 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp} {G3 : Type} {P3 : G3 → List Val → PProp}
    (hcl0 : (prog.fnStatics "set_com_err_hook" ++ prog.globalEnv).lookup "com_err_finish_init" = none)
    (hce0 : enumConst? prog.tags "com_err_finish_init" = none)
    (hcp0 : prog.fnProtos "com_err_finish_init" = some ((PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "com_err_finish_init" (PCMFnSpec.handed ([] : List CTy) false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "set_com_err_hook" ++ prog.globalEnv).lookup "abort" = none)
    (hce1 : enumConst? prog.tags "abort" = none)
    (hcp1 : prog.fnProtos "abort" = some ((PCMFnSpec.handed ([] : List CTy) false .void P1).retTy, (PCMFnSpec.handed ([] : List CTy) false .void P1).paramTys, (PCMFnSpec.handed ([] : List CTy) false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "abort" (PCMFnSpec.handed ([] : List CTy) false .void P1))
    (hcl2 : (prog.fnStatics "set_com_err_hook" ++ prog.globalEnv).lookup "com_err_lock_hook_handle" = none)
    (hce2 : enumConst? prog.tags "com_err_lock_hook_handle" = none)
    (hcp2 : prog.fnProtos "com_err_lock_hook_handle" = some ((PCMFnSpec.handed ([] : List CTy) false .void P2).retTy, (PCMFnSpec.handed ([] : List CTy) false .void P2).paramTys, (PCMFnSpec.handed ([] : List CTy) false .void P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "com_err_lock_hook_handle" (PCMFnSpec.handed ([] : List CTy) false .void P2))
    (hcl3 : (prog.fnStatics "set_com_err_hook" ++ prog.globalEnv).lookup "k5_mutex_unlock" = none)
    (hce3 : enumConst? prog.tags "k5_mutex_unlock" = none)
    (hcp3 : prog.fnProtos "k5_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P3).retTy, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P3).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P3).variadic))
    (hcv3 : ∀ i, PCMFnValid prog cfg ext i "k5_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))] false .void P3))
    (hgv1 : (prog.fnStatics "set_com_err_hook" ++ prog.globalEnv).lookup "com_err_hook" = some (b1, (.typedef "et_old_error_hook_func" (.fnPtr .void [(.ptr (.const_ (.int .i8))), (.typedef "errcode_t" (.int .i64)), (.ptr (.const_ (.int .i8))), .vaList] false))))
    (hgv2 : (prog.fnStatics "set_com_err_hook" ++ prog.globalEnv).lookup "com_err_hook_lock" = some (b2, (.typedef "k5_mutex_t" (.typedef "k5_os_mutex" (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))))) :
    PCMBodyValid prog cfg ext n "set_com_err_hook" Krb5.UtilEt.ComErr.sourceTU_fn_set_com_err_hook (set_com_err_hook_inferred_spec prog.tags b1 b2 P0 P1 P2 P3) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  have _hcv3 := hcv3 n
  pcm_enter
  rcases _g with ⟨_x0, v0, gc0, gc1, gc2, gc3⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  pcm_run

end

end Krb5.Proof.Inferred2.UtilEtComErr
