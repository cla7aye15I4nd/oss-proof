import Curl.Code.lib.«curl_threads.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/curl_threads.c`: bodies that call functions

`Curl_cond_signal`, `Curl_cond_wait`, `Curl_thread_get_current_id`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Curl/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred2.LibCurlThreads

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_cond_signal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_cond_signal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_cond_signal_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.CurlThreads.sourceTU_fn_Curl_cond_signal.params.map (·.ty)
  retTy := Curl.Lib.CurlThreads.sourceTU_fn_Curl_cond_signal.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CurlThreads.sourceTU_fn_Curl_cond_signal.retTy rv⌝

theorem Curl_cond_signal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_cond_signal" ++ prog.globalEnv).lookup "pthread_cond_signal" = none)
    (hce0 : enumConst? prog.tags "pthread_cond_signal" = none)
    (hcp0 : prog.fnProtos "pthread_cond_signal" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_cond_signal" (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "Curl_cond_signal" Curl.Lib.CurlThreads.sourceTU_fn_Curl_cond_signal (Curl_cond_signal_inferred_spec prog.tags P0) := by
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

/-- `Curl_cond_wait`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_cond_wait`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_cond_wait_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.CurlThreads.sourceTU_fn_Curl_cond_wait.params.map (·.ty)
  retTy := Curl.Lib.CurlThreads.sourceTU_fn_Curl_cond_wait.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CurlThreads.sourceTU_fn_Curl_cond_wait.retTy rv⌝

theorem Curl_cond_wait_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_cond_wait" ++ prog.globalEnv).lookup "pthread_cond_wait" = none)
    (hce0 : enumConst? prog.tags "pthread_cond_wait" = none)
    (hcp0 : prog.fnProtos "pthread_cond_wait" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))]))), (.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))]))), (.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))]))), (.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_cond_wait" (PCMFnSpec.handed [(.ptr (.typedef "pthread_cond_t" (.anonUnion [("__data", (.structTy "__pthread_cond_s")), ("__size", (.array (.int .i8) (some 48))), ("__align", (.typedef "long long" (.int .i64)))]))), (.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "Curl_cond_wait" Curl.Lib.CurlThreads.sourceTU_fn_Curl_cond_wait (Curl_cond_wait_inferred_spec prog.tags P0) := by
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

/-- `Curl_thread_get_current_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_self`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_thread_get_current_id_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.CurlThreads.sourceTU_fn_Curl_thread_get_current_id.params.map (·.ty)
  retTy := Curl.Lib.CurlThreads.sourceTU_fn_Curl_thread_get_current_id.retTy
  ghost := G0
  pre := fun g args =>
    ⌜args = []⌝ ∗
    P0 g []
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CurlThreads.sourceTU_fn_Curl_thread_get_current_id.retTy rv⌝

theorem Curl_thread_get_current_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_thread_get_current_id" ++ prog.globalEnv).lookup "pthread_self" = none)
    (hce0 : enumConst? prog.tags "pthread_self" = none)
    (hcp0 : prog.fnProtos "pthread_self" = some ((PCMFnSpec.handed ([] : List CTy) false (.typedef "pthread_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed ([] : List CTy) false (.typedef "pthread_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed ([] : List CTy) false (.typedef "pthread_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_self" (PCMFnSpec.handed ([] : List CTy) false (.typedef "pthread_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "Curl_thread_get_current_id" Curl.Lib.CurlThreads.sourceTU_fn_Curl_thread_get_current_id (Curl_thread_get_current_id_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  pcm_run

end

end Curl.Proof.Inferred2.LibCurlThreads
