import Curl.Code.lib.curlx.«inet_ntop.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/curlx/inet_ntop.c`: bodies that call functions

`curlx_inet_ntop`.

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

namespace Curl.Proof.Inferred2.LibCurlxInetNtop

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_inet_ntop`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `inet_ntop4`, `inet_ntop6`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curlx_inet_ntop_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibCurlx.InetNtop.sourceTU_fn_curlx_inet_ntop.params.map (·.ty)
  retTy := Curl.LibCurlx.InetNtop.sourceTU_fn_curlx_inet_ntop.retTy
  ghost := BitVec 32 × BlockId × Nat × BlockId × Nat × BitVec 64 × G0 × G1
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int)), .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1] ∧ g.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2 [Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.InetNtop.sourceTU_fn_curlx_inet_ntop.retTy rv⌝

theorem curlx_inet_ntop_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curlx_inet_ntop" ++ prog.globalEnv).lookup "inet_ntop4" = none)
    (hce0 : enumConst? prog.tags "inet_ntop4" = none)
    (hcp0 : prog.fnProtos "inet_ntop4" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "inet_ntop4" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hcl1 : (prog.fnStatics "curlx_inet_ntop" ++ prog.globalEnv).lookup "inet_ntop6" = none)
    (hce1 : enumConst? prog.tags "inet_ntop6" = none)
    (hcp1 : prog.fnProtos "inet_ntop6" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "inet_ntop6" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.int .i8)), (.typedef "size_t" (.int .u64))] false (.typedef "CURLcode" (.int .u32)) P1))
    (hen0 : enumConst? prog.tags "CURLE_UNSUPPORTED_PROTOCOL" = some 1)
    (hgl0 : (prog.fnStatics "curlx_inet_ntop" ++ prog.globalEnv).lookup "CURLE_UNSUPPORTED_PROTOCOL" = none) :
    PCMBodyValid prog cfg ext n "curlx_inet_ntop" Curl.LibCurlx.InetNtop.sourceTU_fn_curlx_inet_ntop (curlx_inet_ntop_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, b2, o2, _x3, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha1
  subst _ha2
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

end Curl.Proof.Inferred2.LibCurlxInetNtop
