import Curl.Code.lib.«easygetopt.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/easygetopt.c`: bodies that call functions

`curl_easy_option_by_id`, `curl_easy_option_by_name`.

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

namespace Curl.Proof.Inferred2.LibEasygetopt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curl_easy_option_by_id`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `lookup`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curl_easy_option_by_id_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Easygetopt.sourceTU_fn_curl_easy_option_by_id.params.map (·.ty)
  retTy := Curl.Lib.Easygetopt.sourceTU_fn_curl_easy_option_by_id.retTy
  ghost := BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1]⌝ ∗
    P0 g.2 [Val.null, Val.int IntKind.u32 g.1]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Easygetopt.sourceTU_fn_curl_easy_option_by_id.retTy rv⌝

theorem curl_easy_option_by_id_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curl_easy_option_by_id" ++ prog.globalEnv).lookup "lookup" = none)
    (hce0 : enumConst? prog.tags "lookup" = none)
    (hcp0 : prog.fnProtos "lookup" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "CURLoption" (.int .u32))] false (.ptr (.const_ (.structTy "curl_easyoption"))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "CURLoption" (.int .u32))] false (.ptr (.const_ (.structTy "curl_easyoption"))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "CURLoption" (.int .u32))] false (.ptr (.const_ (.structTy "curl_easyoption"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "lookup" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "CURLoption" (.int .u32))] false (.ptr (.const_ (.structTy "curl_easyoption"))) P0)) :
    PCMBodyValid prog cfg ext n "curl_easy_option_by_id" Curl.Lib.Easygetopt.sourceTU_fn_curl_easy_option_by_id (curl_easy_option_by_id_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curl_easy_option_by_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `lookup`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curl_easy_option_by_name_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.Lib.Easygetopt.sourceTU_fn_curl_easy_option_by_name.params.map (·.ty)
  retTy := Curl.Lib.Easygetopt.sourceTU_fn_curl_easy_option_by_name.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt 32 10333).toInt else (↑(BitVec.ofInt 32 10333).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.Lib.Easygetopt.sourceTU_fn_curl_easy_option_by_name.retTy rv⌝

theorem curl_easy_option_by_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curl_easy_option_by_name" ++ prog.globalEnv).lookup "lookup" = none)
    (hce0 : enumConst? prog.tags "lookup" = none)
    (hcp0 : prog.fnProtos "lookup" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "CURLoption" (.int .u32))] false (.ptr (.const_ (.structTy "curl_easyoption"))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "CURLoption" (.int .u32))] false (.ptr (.const_ (.structTy "curl_easyoption"))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "CURLoption" (.int .u32))] false (.ptr (.const_ (.structTy "curl_easyoption"))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "lookup" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "CURLoption" (.int .u32))] false (.ptr (.const_ (.structTy "curl_easyoption"))) P0))
    (hen0 : enumConst? prog.tags "CURLOPT_LASTENTRY" = some 10333)
    (hgl0 : (prog.fnStatics "curl_easy_option_by_name" ++ prog.globalEnv).lookup "CURLOPT_LASTENTRY" = none) :
    PCMBodyValid prog cfg ext n "curl_easy_option_by_name" Curl.Lib.Easygetopt.sourceTU_fn_curl_easy_option_by_name (curl_easy_option_by_name_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Curl.Proof.Inferred2.LibEasygetopt
