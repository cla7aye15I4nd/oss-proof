import Curl.Code.lib.«cf-https-connect.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/cf-https-connect.c`: bodies that call functions

`cf_hc_baller_connect`, `cf_hc_baller_discard`, `cf_hc_may_h3`.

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

namespace Curl.Proof.Inferred2.LibCfHttpsConnect

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cf_hc_baller_connect`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_cfchain_trc`, `Curl_conn_cf_connect`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cf_hc_baller_connect_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_baller_connect.params.map (·.ty)
  retTy := Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_baller_connect.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.typedef "CURLcode" (.int .u32)) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 8) : Int)),  g.2.2.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_baller_connect.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.typedef "CURLcode" (.int .u32))

theorem cf_hc_baller_connect_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cf_hc_baller_connect" ++ prog.globalEnv).lookup "Curl_cfchain_trc" = none)
    (hce0 : enumConst? prog.tags "Curl_cfchain_trc" = none)
    (hcp0 : prog.fnProtos "Curl_cfchain_trc" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_cfchain")), (.ptr (.const_ (.int .i8)))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_cfchain")), (.ptr (.const_ (.int .i8)))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_cfchain")), (.ptr (.const_ (.int .i8)))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_cfchain_trc" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_cfchain")), (.ptr (.const_ (.int .i8)))] false .void P0))
    (hcl1 : (prog.fnStatics "cf_hc_baller_connect" ++ prog.globalEnv).lookup "Curl_conn_cf_connect" = none)
    (hce1 : enumConst? prog.tags "Curl_conn_cf_connect" = none)
    (hcp1 : prog.fnProtos "Curl_conn_cf_connect" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "Curl_conn_cf_connect" (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfilter")), (.ptr (.structTy "Curl_easy")), (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "cf_hc_baller") "chain" = some (8, (.structTy "Curl_cfchain")))
    (hfl1 : fieldLayout? prog.tags (.structTy "cf_hc_baller") "name" = some (0, (.ptr (.const_ (.int .i8)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "cf_hc_baller") "result" = some (56, (.typedef "CURLcode" (.int .u32))))
    (hfl3 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "cf" = some (0, (.ptr (.structTy "Curl_cfilter")))) :
    PCMBodyValid prog cfg ext n "cf_hc_baller_connect" Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_baller_connect (cf_hc_baller_connect_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v0, v1, gc0, gc1⟩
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cf_hc_baller_discard`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_cfchain_cleanup`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def cf_hc_baller_discard_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_baller_discard.params.map (·.ty)
  retTy := Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_baller_discard.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 8) : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_baller_discard.retTy rv⌝

theorem cf_hc_baller_discard_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cf_hc_baller_discard" ++ prog.globalEnv).lookup "Curl_cfchain_cleanup" = none)
    (hce0 : enumConst? prog.tags "Curl_cfchain_cleanup" = none)
    (hcp0 : prog.fnProtos "Curl_cfchain_cleanup" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_cfchain")), (.ptr (.structTy "Curl_easy"))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfchain")), (.ptr (.structTy "Curl_easy"))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfchain")), (.ptr (.structTy "Curl_easy"))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_cfchain_cleanup" (PCMFnSpec.handed [(.ptr (.structTy "Curl_cfchain")), (.ptr (.structTy "Curl_easy"))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "cf_hc_baller") "chain" = some (8, (.structTy "Curl_cfchain"))) :
    PCMBodyValid prog cfg ext n "cf_hc_baller_discard" Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_baller_discard (cf_hc_baller_discard_inferred_spec prog.tags P0) := by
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

/-- `cf_hc_may_h3`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_conn_may_http3`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def cf_hc_may_h3_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_may_h3.params.map (·.ty)
  retTy := Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_may_h3.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 8 × Val × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 225 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.2.2.1 (.ptr .void) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_cfchain")) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsToRW tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 36) (.typedef "CURLcode" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsToRW tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 225) (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "connectdata")) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), g.2.2.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_may_h3.retTy rv⌝

theorem cf_hc_may_h3_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cf_hc_may_h3" ++ prog.globalEnv).lookup "Curl_conn_may_http3" = none)
    (hce0 : enumConst? prog.tags "Curl_conn_may_http3" = none)
    (hcp0 : prog.fnProtos "Curl_conn_may_http3" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_conn_may_http3" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "connectdata"))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfilter") "ctx" = some (16, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "cf_hc_ctx") "checked_h3" = some (225, (.bitField (.typedef "curl_bit" (.int .u32)) 1 1)))
    (hfl2 : fieldLayout? prog.tags (.structTy "cf_hc_ctx") "check_h3_result" = some (36, (.typedef "CURLcode" (.int .u32))))
    (hfl3 : fieldLayout? prog.tags (.structTy "Curl_cfilter") "chain" = some (24, (.ptr (.structTy "Curl_cfchain"))))
    (hfl4 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "conn" = some (8, (.ptr (.structTy "connectdata")))) :
    PCMBodyValid prog cfg ext n "cf_hc_may_h3" Curl.Lib.CfHttpsConnect.sourceTU_fn_cf_hc_may_h3 (cf_hc_may_h3_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v4, v1, v3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred2.LibCfHttpsConnect
