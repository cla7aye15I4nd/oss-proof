import Curl.Code.lib.«pop3.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/pop3.c`: bodies that call functions

`pop3_do`.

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

namespace Curl.Proof.Inferred2.LibPop3

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `pop3_do`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `pop3_parse_url_path`, `pop3_parse_custom_request`, `pop3_regular_transfer`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def pop3_do_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) {G2 : Type} (P2 : G2 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Pop3.sourceTU_fn_pop3_do.params.map (·.ty)
  retTy := Curl.Lib.Pop3.sourceTU_fn_pop3_do.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G1 × G2
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .u8) ∗
    P0 g.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P2 g.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Pop3.sourceTU_fn_pop3_do.retTy rv⌝

theorem pop3_do_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp} {G2 : Type} {P2 : G2 → List Val → PProp}
    (hcl0 : (prog.fnStatics "pop3_do" ++ prog.globalEnv).lookup "pop3_parse_url_path" = none)
    (hce0 : enumConst? prog.tags "pop3_parse_url_path" = none)
    (hcp0 : prog.fnProtos "pop3_parse_url_path" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "pop3_parse_url_path" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hcl1 : (prog.fnStatics "pop3_do" ++ prog.globalEnv).lookup "pop3_parse_custom_request" = none)
    (hce1 : enumConst? prog.tags "pop3_parse_custom_request" = none)
    (hcp1 : prog.fnProtos "pop3_parse_custom_request" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false (.typedef "CURLcode" (.int .u32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false (.typedef "CURLcode" (.int .u32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false (.typedef "CURLcode" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "pop3_parse_custom_request" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy"))] false (.typedef "CURLcode" (.int .u32)) P1))
    (hcl2 : (prog.fnStatics "pop3_do" ++ prog.globalEnv).lookup "pop3_regular_transfer" = none)
    (hce2 : enumConst? prog.tags "pop3_regular_transfer" = none)
    (hcp2 : prog.fnProtos "pop3_regular_transfer" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P2).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P2).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P2).variadic))
    (hcv2 : ∀ i, PCMFnValid prog cfg ext i "pop3_regular_transfer" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P2))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "pop3_do" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "pop3_do" Curl.Lib.Pop3.sourceTU_fn_pop3_do (pop3_do_inferred_spec prog.tags P0 P1 P2) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  have _hcv2 := hcv2 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1, gc2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred2.LibPop3
