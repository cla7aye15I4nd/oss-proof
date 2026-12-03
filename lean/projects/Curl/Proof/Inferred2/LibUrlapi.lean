import Curl.Code.lib.«urlapi.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/urlapi.c`: bodies that call functions

`host_decode`, `host_encode`.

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

namespace Curl.Proof.Inferred2.LibUrlapi

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `host_decode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_idn_decode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def host_decode_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Urlapi.sourceTU_fn_host_decode.params.map (·.ty)
  retTy := Curl.Lib.Urlapi.sourceTU_fn_host_decode.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Urlapi.sourceTU_fn_host_decode.retTy rv⌝

theorem host_decode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "host_decode" ++ prog.globalEnv).lookup "Curl_idn_decode" = none)
    (hce0 : enumConst? prog.tags "Curl_idn_decode" = none)
    (hcp0 : prog.fnProtos "Curl_idn_decode" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_idn_decode" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hen0 : enumConst? prog.tags "CURLE_OUT_OF_MEMORY" = some 27)
    (hgl0 : (prog.fnStatics "host_decode" ++ prog.globalEnv).lookup "CURLE_OUT_OF_MEMORY" = none)
    (hen1 : enumConst? prog.tags "CURLUE_OUT_OF_MEMORY" = some 7)
    (hgl1 : (prog.fnStatics "host_decode" ++ prog.globalEnv).lookup "CURLUE_OUT_OF_MEMORY" = none)
    (hen2 : enumConst? prog.tags "CURLUE_BAD_HOSTNAME" = some 21)
    (hgl2 : (prog.fnStatics "host_decode" ++ prog.globalEnv).lookup "CURLUE_BAD_HOSTNAME" = none)
    (hen3 : enumConst? prog.tags "CURLUE_OK" = some 0)
    (hgl3 : (prog.fnStatics "host_decode" ++ prog.globalEnv).lookup "CURLUE_OK" = none) :
    PCMBodyValid prog cfg ext n "host_decode" Curl.Lib.Urlapi.sourceTU_fn_host_decode (host_decode_inferred_spec prog.tags P0) := by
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

/-- `host_encode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_idn_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def host_encode_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Urlapi.sourceTU_fn_host_encode.params.map (·.ty)
  retTy := Curl.Lib.Urlapi.sourceTU_fn_host_encode.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Urlapi.sourceTU_fn_host_encode.retTy rv⌝

theorem host_encode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "host_encode" ++ prog.globalEnv).lookup "Curl_idn_encode" = none)
    (hce0 : enumConst? prog.tags "Curl_idn_encode" = none)
    (hcp0 : prog.fnProtos "Curl_idn_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_idn_encode" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.ptr (.int .i8)))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hen0 : enumConst? prog.tags "CURLE_OUT_OF_MEMORY" = some 27)
    (hgl0 : (prog.fnStatics "host_encode" ++ prog.globalEnv).lookup "CURLE_OUT_OF_MEMORY" = none)
    (hen1 : enumConst? prog.tags "CURLUE_OUT_OF_MEMORY" = some 7)
    (hgl1 : (prog.fnStatics "host_encode" ++ prog.globalEnv).lookup "CURLUE_OUT_OF_MEMORY" = none)
    (hen2 : enumConst? prog.tags "CURLUE_BAD_HOSTNAME" = some 21)
    (hgl2 : (prog.fnStatics "host_encode" ++ prog.globalEnv).lookup "CURLUE_BAD_HOSTNAME" = none)
    (hen3 : enumConst? prog.tags "CURLUE_OK" = some 0)
    (hgl3 : (prog.fnStatics "host_encode" ++ prog.globalEnv).lookup "CURLUE_OK" = none) :
    PCMBodyValid prog cfg ext n "host_encode" Curl.Lib.Urlapi.sourceTU_fn_host_encode (host_encode_inferred_spec prog.tags P0) := by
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

end Curl.Proof.Inferred2.LibUrlapi
