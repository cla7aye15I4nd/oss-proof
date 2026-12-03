import Curl.Code.lib.«cf-haproxy.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/cf-haproxy.c`: bodies that call functions

`cf_haproxy_adjust_pollset`.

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

namespace Curl.Proof.Inferred2.LibCfHaproxy

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cf_haproxy_adjust_pollset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_pollset_change`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def cf_haproxy_adjust_pollset_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.CfHaproxy.sourceTU_fn_cf_haproxy_adjust_pollset.params.map (·.ty)
  retTy := Curl.Lib.CfHaproxy.sourceTU_fn_cf_haproxy_adjust_pollset.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × BitVec 8 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_cfilter")) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.2.2.2.2.1 (.ptr (.structTy "Curl_cfchain")) (.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 32) g.2.2.2.2.2.2.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.1 + 40) g.2.2.2.2.2.2.2.2.2.2.1 (.typedef "curl_socket_t" (.int .i32)) (.int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)), Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1,  Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 2), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.CfHaproxy.sourceTU_fn_cf_haproxy_adjust_pollset.retTy rv⌝

theorem cf_haproxy_adjust_pollset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "cf_haproxy_adjust_pollset" ++ prog.globalEnv).lookup "Curl_pollset_change" = none)
    (hce0 : enumConst? prog.tags "Curl_pollset_change" = none)
    (hcp0 : prog.fnProtos "Curl_pollset_change" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_pollset_change" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.ptr (.structTy "easy_pollset")), (.typedef "curl_socket_t" (.int .i32)), (.int .i32), (.int .i32)] false (.typedef "CURLcode" (.int .u32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_cfilter") "next" = some (8, (.ptr (.structTy "Curl_cfilter"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "Curl_cfilter") "connected" = some (32, (.bitField (.typedef "curl_bit" (.int .u32)) 1 0)))
    (hfl2 : fieldLayout? prog.tags (.structTy "Curl_cfilter") "chain" = some (24, (.ptr (.structTy "Curl_cfchain"))))
    (hfl3 : fieldLayout? prog.tags (.structTy "Curl_cfchain") "sock" = some (40, (.typedef "curl_socket_t" (.int .i32))))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "cf_haproxy_adjust_pollset" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "cf_haproxy_adjust_pollset" Curl.Lib.CfHaproxy.sourceTU_fn_cf_haproxy_adjust_pollset (cf_haproxy_adjust_pollset_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, q, v2, v1, v4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

end Curl.Proof.Inferred2.LibCfHaproxy
