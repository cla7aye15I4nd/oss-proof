import Curl.Code.lib.«gopher.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/gopher.c`: bodies that call functions

`gopher_connecting`.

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

namespace Curl.Proof.Inferred2.LibGopher

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `gopher_connecting`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `Curl_conn_connect`, `Curl_conncontrol`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def gopher_connecting_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Gopher.sourceTU_fn_gopher_connecting.params.map (·.ty)
  retTy := Curl.Lib.Gopher.sourceTU_fn_gopher_connecting.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.1 (.ptr (.structTy "connectdata")) g.2.2.2.2.2.1 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.int .u8) ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 1).toNat == 0) = true then 0 else 1),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2.2 [g.2.2.2.2.2.1, Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Gopher.sourceTU_fn_gopher_connecting.retTy rv⌝

theorem gopher_connecting_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "gopher_connecting" ++ prog.globalEnv).lookup "Curl_conn_connect" = none)
    (hce0 : enumConst? prog.tags "Curl_conn_connect" = none)
    (hcp0 : prog.fnProtos "Curl_conn_connect" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "Curl_conn_connect" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), .bool, (.ptr .bool)] false (.typedef "CURLcode" (.int .u32)) P0))
    (hcl1 : (prog.fnStatics "gopher_connecting" ++ prog.globalEnv).lookup "Curl_conncontrol" = none)
    (hce1 : enumConst? prog.tags "Curl_conncontrol" = none)
    (hcp1 : prog.fnProtos "Curl_conncontrol" = some ((PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.int .i32)] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.int .i32)] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.int .i32)] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "Curl_conncontrol" (PCMFnSpec.handed [(.ptr (.structTy "connectdata")), (.int .i32)] false .void P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "Curl_easy") "conn" = some (8, (.ptr (.structTy "connectdata")))) :
    PCMBodyValid prog cfg ext n "gopher_connecting" Curl.Lib.Gopher.sourceTU_fn_gopher_connecting (gopher_connecting_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Curl.Proof.Inferred2.LibGopher
