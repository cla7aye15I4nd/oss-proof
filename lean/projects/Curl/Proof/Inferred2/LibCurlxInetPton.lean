import Curl.Code.lib.curlx.«inet_pton.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/curlx/inet_pton.c`: bodies that call functions

`curlx_inet_pton`.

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

namespace Curl.Proof.Inferred2.LibCurlxInetPton

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_inet_pton`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `inet_pton4`, `inet_pton6`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curlx_inet_pton_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibCurlx.InetPton.sourceTU_fn_curlx_inet_pton.params.map (·.ty)
  retTy := Curl.LibCurlx.InetPton.sourceTU_fn_curlx_inet_pton.retTy
  ghost := BitVec 32 × BlockId × Nat × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int)), .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.1 [Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))] ∗
    P1 g.2.2.2.2.2.2 [Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.InetPton.sourceTU_fn_curlx_inet_pton.retTy rv⌝

theorem curlx_inet_pton_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curlx_inet_pton" ++ prog.globalEnv).lookup "inet_pton4" = none)
    (hce0 : enumConst? prog.tags "inet_pton4" = none)
    (hcp0 : prog.fnProtos "inet_pton4" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.int .u8))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.int .u8))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.int .u8))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "inet_pton4" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.int .u8))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "curlx_inet_pton" ++ prog.globalEnv).lookup "inet_pton6" = none)
    (hce1 : enumConst? prog.tags "inet_pton6" = none)
    (hcp1 : prog.fnProtos "inet_pton6" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.int .u8))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.int .u8))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.int .u8))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "inet_pton6" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.int .u8))] false (.int .i32) P1)) :
    PCMBodyValid prog cfg ext n "curlx_inet_pton" Curl.LibCurlx.InetPton.sourceTU_fn_curlx_inet_pton (curlx_inet_pton_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, b2, o2, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha1
  subst _ha2
  pcm_run

end

end Curl.Proof.Inferred2.LibCurlxInetPton
