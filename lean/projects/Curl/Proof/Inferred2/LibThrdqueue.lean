import Curl.Code.lib.«thrdqueue.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/thrdqueue.c`: bodies that call functions

`thrdq_get_signals`, `thrdq_item_list_dtor`.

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

namespace Curl.Proof.Inferred2.LibThrdqueue

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `thrdq_get_signals`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_llist_count`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def thrdq_get_signals_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Thrdqueue.sourceTU_fn_thrdq_get_signals.params.map (·.ty)
  retTy := Curl.Lib.Thrdqueue.sourceTU_fn_thrdq_get_signals.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 96) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Thrdqueue.sourceTU_fn_thrdq_get_signals.retTy rv⌝

theorem thrdq_get_signals_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "thrdq_get_signals" ++ prog.globalEnv).lookup "Curl_llist_count" = none)
    (hce0 : enumConst? prog.tags "Curl_llist_count" = none)
    (hcp0 : prog.fnProtos "Curl_llist_count" = some ((PCMFnSpec.handed [(.ptr (.const_ (.structTy "Curl_llist")))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "Curl_llist")))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.structTy "Curl_llist")))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_llist_count" (PCMFnSpec.handed [(.ptr (.const_ (.structTy "Curl_llist")))] false (.typedef "size_t" (.int .u64)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "curl_thrdq") "sendq" = some (96, (.structTy "Curl_llist"))) :
    PCMBodyValid prog cfg ext n "thrdq_get_signals" Curl.Lib.Thrdqueue.sourceTU_fn_thrdq_get_signals (thrdq_get_signals_inferred_spec prog.tags P0) := by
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

/-- `thrdq_item_list_dtor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `thrdq_item_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def thrdq_item_list_dtor_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Thrdqueue.sourceTU_fn_thrdq_item_list_dtor.params.map (·.ty)
  retTy := Curl.Lib.Thrdqueue.sourceTU_fn_thrdq_item_list_dtor.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Thrdqueue.sourceTU_fn_thrdq_item_list_dtor.retTy rv⌝

theorem thrdq_item_list_dtor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "thrdq_item_list_dtor" ++ prog.globalEnv).lookup "thrdq_item_destroy" = none)
    (hce0 : enumConst? prog.tags "thrdq_item_destroy" = none)
    (hcp0 : prog.fnProtos "thrdq_item_destroy" = some ((PCMFnSpec.handed [(.ptr (.structTy "thrdq_item"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "thrdq_item"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "thrdq_item"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "thrdq_item_destroy" (PCMFnSpec.handed [(.ptr (.structTy "thrdq_item"))] false .void P0)) :
    PCMBodyValid prog cfg ext n "thrdq_item_list_dtor" Curl.Lib.Thrdqueue.sourceTU_fn_thrdq_item_list_dtor (thrdq_item_list_dtor_inferred_spec prog.tags P0) := by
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

end Curl.Proof.Inferred2.LibThrdqueue
