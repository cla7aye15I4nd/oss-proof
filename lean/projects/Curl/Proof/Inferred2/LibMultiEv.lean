import Curl.Code.lib.«multi_ev.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/multi_ev.c`: bodies that call functions

`Curl_multi_ev_assess_conn`, `Curl_multi_ev_assess_xfer`, `Curl_multi_ev_cleanup`,
`mev_sh_entry_user_count`.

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

namespace Curl.Proof.Inferred2.LibMultiEv

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `Curl_multi_ev_assess_conn`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `mev_assess`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_multi_ev_assess_conn_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.MultiEv.sourceTU_fn_Curl_multi_ev_assess_conn.params.map (·.ty)
  retTy := Curl.Lib.MultiEv.sourceTU_fn_Curl_multi_ev_assess_conn.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.MultiEv.sourceTU_fn_Curl_multi_ev_assess_conn.retTy rv⌝

theorem Curl_multi_ev_assess_conn_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_multi_ev_assess_conn" ++ prog.globalEnv).lookup "mev_assess" = none)
    (hce0 : enumConst? prog.tags "mev_assess" = none)
    (hcp0 : prog.fnProtos "mev_assess" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLMcode" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLMcode" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLMcode" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "mev_assess" (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLMcode" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "Curl_multi_ev_assess_conn" Curl.Lib.MultiEv.sourceTU_fn_Curl_multi_ev_assess_conn (Curl_multi_ev_assess_conn_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0⟩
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

/-- `Curl_multi_ev_assess_xfer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `mev_assess`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_multi_ev_assess_xfer_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.MultiEv.sourceTU_fn_Curl_multi_ev_assess_xfer.params.map (·.ty)
  retTy := Curl.Lib.MultiEv.sourceTU_fn_Curl_multi_ev_assess_xfer.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.null]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.MultiEv.sourceTU_fn_Curl_multi_ev_assess_xfer.retTy rv⌝

theorem Curl_multi_ev_assess_xfer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_multi_ev_assess_xfer" ++ prog.globalEnv).lookup "mev_assess" = none)
    (hce0 : enumConst? prog.tags "mev_assess" = none)
    (hcp0 : prog.fnProtos "mev_assess" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLMcode" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLMcode" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLMcode" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "mev_assess" (PCMFnSpec.handed [(.ptr (.structTy "Curl_multi")), (.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLMcode" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "Curl_multi_ev_assess_xfer" Curl.Lib.MultiEv.sourceTU_fn_Curl_multi_ev_assess_xfer (Curl_multi_ev_assess_xfer_inferred_spec prog.tags P0) := by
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

/-- `Curl_multi_ev_cleanup`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_hash_destroy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def Curl_multi_ev_cleanup_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.MultiEv.sourceTU_fn_Curl_multi_ev_cleanup.params.map (·.ty)
  retTy := Curl.Lib.MultiEv.sourceTU_fn_Curl_multi_ev_cleanup.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 264 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 264 + 0) : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.MultiEv.sourceTU_fn_Curl_multi_ev_cleanup.retTy rv⌝

theorem Curl_multi_ev_cleanup_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "Curl_multi_ev_cleanup" ++ prog.globalEnv).lookup "Curl_hash_destroy" = none)
    (hce0 : enumConst? prog.tags "Curl_hash_destroy" = none)
    (hcp0 : prog.fnProtos "Curl_hash_destroy" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_hash"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_hash"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_hash"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_hash_destroy" (PCMFnSpec.handed [(.ptr (.structTy "Curl_hash"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_multi") "ev" = some (264, (.structTy "curl_multi_ev")))
    (hfl1 : fieldLayout? prog.tags (.structTy "curl_multi_ev") "sh_entries" = some (0, (.structTy "Curl_hash"))) :
    PCMBodyValid prog cfg ext n "Curl_multi_ev_cleanup" Curl.Lib.MultiEv.sourceTU_fn_Curl_multi_ev_cleanup (Curl_multi_ev_cleanup_inferred_spec prog.tags P0) := by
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

/-- `mev_sh_entry_user_count`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_uint32_spbset_count`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def mev_sh_entry_user_count_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.MultiEv.sourceTU_fn_mev_sh_entry_user_count.params.map (·.ty)
  retTy := Curl.Lib.MultiEv.sourceTU_fn_mev_sh_entry_user_count.retTy
  ghost := BlockId × Nat × Frac × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.structTy "connectdata")) g.2.2.2.1 ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 0) : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.MultiEv.sourceTU_fn_mev_sh_entry_user_count.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 48) g.2.2.1 (.ptr (.structTy "connectdata")) g.2.2.2.1

theorem mev_sh_entry_user_count_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "mev_sh_entry_user_count" ++ prog.globalEnv).lookup "Curl_uint32_spbset_count" = none)
    (hce0 : enumConst? prog.tags "Curl_uint32_spbset_count" = none)
    (hcp0 : prog.fnProtos "Curl_uint32_spbset_count" = some ((PCMFnSpec.handed [(.ptr (.structTy "uint32_spbset"))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "uint32_spbset"))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "uint32_spbset"))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_uint32_spbset_count" (PCMFnSpec.handed [(.ptr (.structTy "uint32_spbset"))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "mev_sh_entry") "xfers" = some (0, (.structTy "uint32_spbset")))
    (hfl1 : fieldLayout? prog.tags (.structTy "mev_sh_entry") "conn" = some (48, (.ptr (.structTy "connectdata")))) :
    PCMBodyValid prog cfg ext n "mev_sh_entry_user_count" Curl.Lib.MultiEv.sourceTU_fn_mev_sh_entry_user_count (mev_sh_entry_user_count_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred2.LibMultiEv
