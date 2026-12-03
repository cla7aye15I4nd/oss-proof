import Curl.Code.lib.«thrdpool.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/thrdpool.c`: bodies that call functions

`Curl_thrdpool_signal`.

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

namespace Curl.Proof.Inferred2.LibThrdpool

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_thrdpool_signal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pthread_mutex_lock`, `thrdpool_signal`, `pthread_mutex_unlock`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_thrdpool_signal_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Thrdpool.sourceTU_fn_Curl_thrdpool_signal.params.map (·.ty)
  retTy := Curl.Lib.Thrdpool.sourceTU_fn_Curl_thrdpool_signal.retTy
  ghost := BlockId × Nat × BitVec 32 × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 16) : Int))] ∗
    P1 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u32 g.2.2.1] ∗
    P2 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 16) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Thrdpool.sourceTU_fn_Curl_thrdpool_signal.retTy rv⌝

theorem Curl_thrdpool_signal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_thrdpool_signal" ++ prog.globalEnv).lookup "pthread_mutex_lock" = none)
    (hce0 : enumConst? prog.tags "pthread_mutex_lock" = none)
    (hcp0 : prog.fnProtos "pthread_mutex_lock" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pthread_mutex_lock" (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "Curl_thrdpool_signal" ++ prog.globalEnv).lookup "thrdpool_signal" = none)
    (hce1 : enumConst? prog.tags "thrdpool_signal" = none)
    (hcp1 : prog.fnProtos "thrdpool_signal" = some ((PCMFnSpec.handed [(.ptr (.structTy "curl_thrdpool")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false (.typedef "CURLcode" (.int .u32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "curl_thrdpool")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false (.typedef "CURLcode" (.int .u32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "curl_thrdpool")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false (.typedef "CURLcode" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "thrdpool_signal" (PCMFnSpec.handed [(.ptr (.structTy "curl_thrdpool")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false (.typedef "CURLcode" (.int .u32)) P1))
    (hcl2 : (prog.fnStatics "Curl_thrdpool_signal" ++ prog.globalEnv).lookup "pthread_mutex_unlock" = none)
    (hce2 : enumConst? prog.tags "pthread_mutex_unlock" = none)
    (hcp2 : prog.fnProtos "pthread_mutex_unlock" = some ((PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P2).retTy, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P2).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "pthread_mutex_unlock" (PCMFnSpec.handed [(.ptr (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))] false (.int .i32) P2))
    (hfl0 : fieldLayout? prog.tags (.structTy "curl_thrdpool") "lock" = some (16, (.typedef "pthread_mutex_t" (.anonUnion [("__data", (.structTy "__pthread_mutex_s")), ("__size", (.array (.int .i8) (some 40))), ("__align", (.int .i64))])))) :
    PCMBodyValid prog cfg ext n "Curl_thrdpool_signal" Curl.Lib.Thrdpool.sourceTU_fn_Curl_thrdpool_signal (Curl_thrdpool_signal_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Curl.Proof.Inferred2.LibThrdpool
