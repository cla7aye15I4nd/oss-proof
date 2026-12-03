import Nghttp2.Code.lib.«nghttp2_http.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/nghttp2_http.c`: bodies that call functions

`check_header_value`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Nghttp2/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Nghttp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.Inferred2.LibHttp

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `check_header_value`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `nghttp2_check_header_value`, `nghttp2_check_header_value_rfc9113`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def check_header_value_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Nghttp2.Lib.Http.httpTU_fn_check_header_value.params.map (·.ty)
  retTy := Nghttp2.Lib.Http.httpTU_fn_check_header_value.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × Val × BitVec 64 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 116 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 116) g.2.2.2.2.1 (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.1 [g.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Nghttp2.Lib.Http.httpTU_fn_check_header_value.retTy rv⌝

theorem check_header_value_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "check_header_value" ++ prog.globalEnv).lookup "nghttp2_check_header_value" = none)
    (hce0 : enumConst? prog.tags "nghttp2_check_header_value" = none)
    (hcp0 : prog.fnProtos "nghttp2_check_header_value" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_check_header_value" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P0))
    (hcl1 : (prog.fnStatics "check_header_value" ++ prog.globalEnv).lookup "nghttp2_check_header_value_rfc9113" = none)
    (hce1 : enumConst? prog.tags "nghttp2_check_header_value_rfc9113" = none)
    (hcp1 : prog.fnProtos "nghttp2_check_header_value_rfc9113" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P1).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P1).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "nghttp2_check_header_value_rfc9113" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false (.int .i32) P1))
    (hfl0 : fieldLayout? prog.tags (.structTy "nghttp2_stream") "flags" = some (116, (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "nghttp2_rcbuf") "base" = some (16, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "nghttp2_rcbuf") "len" = some (24, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "check_header_value" Nghttp2.Lib.Http.httpTU_fn_check_header_value (check_header_value_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, v2, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Nghttp2.Proof.Inferred2.LibHttp
