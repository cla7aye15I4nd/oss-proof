import Nghttp3.Code.lib.«nghttp3_http.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/nghttp3_http.c`: bodies that call functions

`nghttp3_pri_parse_priority_versioned`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Nghttp3/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp3/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp3.Proof.Inferred2.LibHttp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `nghttp3_pri_parse_priority_versioned`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp3_http_parse_priority`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def nghttp3_pri_parse_priority_versioned_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp3.Lib.Http.httpTU_fn_nghttp3_pri_parse_priority_versioned.params.map (·.ty)
  retTy := Nghttp3.Lib.Http.httpTU_fn_nghttp3_pri_parse_priority_versioned.retTy
  ghost := BitVec 32 × BlockId × Nat × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int)), .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1] ∧ g.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int)), Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp3.Lib.Http.httpTU_fn_nghttp3_pri_parse_priority_versioned.retTy rv⌝

theorem nghttp3_pri_parse_priority_versioned_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "nghttp3_pri_parse_priority_versioned" ++ prog.globalEnv).lookup "nghttp3_http_parse_priority" = none)
    (hce0 : enumConst? prog.tags "nghttp3_http_parse_priority" = none)
    (hcp0 : prog.fnProtos "nghttp3_http_parse_priority" = some ((PCMFnSpec.handed [(.ptr (.typedef "nghttp3_pri" (.structTy "nghttp3_pri"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_pri" (.structTy "nghttp3_pri"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_pri" (.structTy "nghttp3_pri"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp3_http_parse_priority" (PCMFnSpec.handed [(.ptr (.typedef "nghttp3_pri" (.structTy "nghttp3_pri"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "nghttp3_pri_parse_priority_versioned" Nghttp3.Lib.Http.httpTU_fn_nghttp3_pri_parse_priority_versioned (nghttp3_pri_parse_priority_versioned_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, b2, o2, _x3, gc0⟩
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

end Nghttp3.Proof.Inferred2.LibHttp
