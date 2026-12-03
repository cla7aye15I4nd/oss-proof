import Curl.Code.lib.vdns.«asyn-thrdd.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/vdns/asyn-thrdd.c`: bodies that call functions

`Curl_async_thrdd_multi_set_props`, `Curl_async_thrdd_shutdown`, `async_thrdd_event`,
`async_thrdd_item_free`.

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

namespace Curl.Proof.Inferred2.LibVdnsAsynThrdd

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_async_thrdd_multi_set_props`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_thrdq_set_props`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def Curl_async_thrdd_multi_set_props_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibVdns.AsynThrdd.sourceTU_fn_Curl_async_thrdd_multi_set_props.params.map (·.ty)
  retTy := Curl.LibVdns.AsynThrdd.sourceTU_fn_Curl_async_thrdd_multi_set_props.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × BitVec 32 × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .int .u32 g.2.2.2.1, .int .u32 g.2.2.2.2.1] ∧ g.2.1 + 232 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 232) g.2.2.2.2.2.1 (.ptr (.structTy "curl_thrdq")) g.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.1, Val.int IntKind.u32 g.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.LibVdns.AsynThrdd.sourceTU_fn_Curl_async_thrdd_multi_set_props.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 232) g.2.2.2.2.2.1 (.ptr (.structTy "curl_thrdq")) g.2.2.2.2.2.2.1

theorem Curl_async_thrdd_multi_set_props_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_async_thrdd_multi_set_props" ++ prog.globalEnv).lookup "Curl_thrdq_set_props" = none)
    (hce0 : enumConst? prog.tags "Curl_thrdq_set_props" = none)
    (hcp0 : prog.fnProtos "Curl_thrdq_set_props" = some ((PCMFnSpec.handed [(.ptr (.structTy "curl_thrdq")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "curl_thrdq")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "curl_thrdq")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_thrdq_set_props" (PCMFnSpec.handed [(.ptr (.structTy "curl_thrdq")), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))), (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_multi") "resolv_thrdq" = some (232, (.ptr (.structTy "curl_thrdq")))) :
    PCMBodyValid prog cfg ext n "Curl_async_thrdd_multi_set_props" Curl.LibVdns.AsynThrdd.sourceTU_fn_Curl_async_thrdd_multi_set_props (Curl_async_thrdd_multi_set_props_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_async_thrdd_shutdown`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_async_thrdd_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_async_thrdd_shutdown_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibVdns.AsynThrdd.sourceTU_fn_Curl_async_thrdd_shutdown.params.map (·.ty)
  retTy := Curl.LibVdns.AsynThrdd.sourceTU_fn_Curl_async_thrdd_shutdown.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVdns.AsynThrdd.sourceTU_fn_Curl_async_thrdd_shutdown.retTy rv⌝

theorem Curl_async_thrdd_shutdown_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_async_thrdd_shutdown" ++ prog.globalEnv).lookup "Curl_async_thrdd_destroy" = none)
    (hce0 : enumConst? prog.tags "Curl_async_thrdd_destroy" = none)
    (hcp0 : prog.fnProtos "Curl_async_thrdd_destroy" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_resolv_async"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_resolv_async"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_resolv_async"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_async_thrdd_destroy" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_resolv_async"))] false .void P0)) :
    PCMBodyValid prog cfg ext n "Curl_async_thrdd_shutdown" Curl.LibVdns.AsynThrdd.sourceTU_fn_Curl_async_thrdd_shutdown (Curl_async_thrdd_shutdown_inferred_spec prog.tags P0) := by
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

/-- `async_thrdd_event`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_multi_wakeup_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def async_thrdd_event_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibVdns.AsynThrdd.sourceTU_fn_async_thrdd_event.params.map (·.ty)
  retTy := Curl.LibVdns.AsynThrdd.sourceTU_fn_async_thrdd_event.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVdns.AsynThrdd.sourceTU_fn_async_thrdd_event.retTy rv⌝

theorem async_thrdd_event_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "async_thrdd_event" ++ prog.globalEnv).lookup "Curl_multi_wakeup_internal" = none)
    (hce0 : enumConst? prog.tags "Curl_multi_wakeup_internal" = none)
    (hcp0 : prog.fnProtos "Curl_multi_wakeup_internal" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_multi"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_multi_wakeup_internal" (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi"))] false .void P0)) :
    PCMBodyValid prog cfg ext n "async_thrdd_event" Curl.LibVdns.AsynThrdd.sourceTU_fn_async_thrdd_event (async_thrdd_event_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `async_thrdd_item_free`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `async_thrdd_item_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def async_thrdd_item_free_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibVdns.AsynThrdd.sourceTU_fn_async_thrdd_item_free.params.map (·.ty)
  retTy := Curl.LibVdns.AsynThrdd.sourceTU_fn_async_thrdd_item_free.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibVdns.AsynThrdd.sourceTU_fn_async_thrdd_item_free.retTy rv⌝

theorem async_thrdd_item_free_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "async_thrdd_item_free" ++ prog.globalEnv).lookup "async_thrdd_item_destroy" = none)
    (hce0 : enumConst? prog.tags "async_thrdd_item_destroy" = none)
    (hcp0 : prog.fnProtos "async_thrdd_item_destroy" = some ((PCMFnSpec.handed [(.ptr (.structTy "async_thrdd_item"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "async_thrdd_item"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "async_thrdd_item"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "async_thrdd_item_destroy" (PCMFnSpec.handed [(.ptr (.structTy "async_thrdd_item"))] false .void P0)) :
    PCMBodyValid prog cfg ext n "async_thrdd_item_free" Curl.LibVdns.AsynThrdd.sourceTU_fn_async_thrdd_item_free (async_thrdd_item_free_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred2.LibVdnsAsynThrdd
