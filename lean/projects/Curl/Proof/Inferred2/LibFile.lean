import Curl.Code.lib.«file.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/file.c`: bodies that call functions

`file_disconnect`, `file_stat`.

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

namespace Curl.Proof.Inferred2.LibFile

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `file_disconnect`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `file_done`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def file_disconnect_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.File.sourceTU_fn_file_disconnect.params.map (·.ty)
  retTy := Curl.Lib.File.sourceTU_fn_file_disconnect.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u8 g.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 0).toInt else (↑(BitVec.ofInt 32 0).toNat : Int)),  Val.int IntKind.u8 (if ((BitVec.ofInt IntKind.i32.bits 0).toNat == 0) = true then 0 else 1)]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.File.sourceTU_fn_file_disconnect.retTy rv⌝

theorem file_disconnect_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "file_disconnect" ++ prog.globalEnv).lookup "file_done" = none)
    (hce0 : enumConst? prog.tags "file_done" = none)
    (hcp0 : prog.fnProtos "file_done" = some ((PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "CURLcode" (.int .u32)), .bool] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "CURLcode" (.int .u32)), .bool] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "CURLcode" (.int .u32)), .bool] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "file_done" (PCMFnSpec.handed [(.ptr (.structTy "Curl_easy")), (.typedef "CURLcode" (.int .u32)), .bool] false (.typedef "CURLcode" (.int .u32)) P0))
    (hen0 : enumConst? prog.tags "CURLE_OK" = some 0)
    (hgl0 : (prog.fnStatics "file_disconnect" ++ prog.globalEnv).lookup "CURLE_OK" = none) :
    PCMBodyValid prog cfg ext n "file_disconnect" Curl.Lib.File.sourceTU_fn_file_disconnect (file_disconnect_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter_ext
  rcases _g with ⟨b0, o0, b1, o1, _x2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `file_stat`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `stat`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def file_stat_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.File.sourceTU_fn_file_stat.params.map (·.ty)
  retTy := Curl.Lib.File.sourceTU_fn_file_stat.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.File.sourceTU_fn_file_stat.retTy rv⌝

theorem file_stat_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "file_stat" ++ prog.globalEnv).lookup "stat" = none)
    (hce0 : enumConst? prog.tags "stat" = none)
    (hcp0 : prog.fnProtos "stat" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.structTy "stat"))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.structTy "stat"))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.structTy "stat"))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "stat" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.ptr (.structTy "stat"))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "file_stat" Curl.Lib.File.sourceTU_fn_file_stat (file_stat_inferred_spec prog.tags P0) := by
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

end Curl.Proof.Inferred2.LibFile
