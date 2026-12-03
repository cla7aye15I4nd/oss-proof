import Curl.Code.lib.curlx.«base64.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/curlx/base64.c`: bodies that call functions

`curlx_base64_encode`, `curlx_base64url_encode`.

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

namespace Curl.Proof.Inferred2.LibCurlxBase64

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_base64_encode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `base64_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curlx_base64_encode_inferred_spec (_tags : TypeEnv) (b4 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Base64.sourceTU_fn_curlx_base64_encode.params.map (·.ty)
  retTy := Curl.LibCurlx.Base64.sourceTU_fn_curlx_base64_encode.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr b4 0,  ofIntCast IntKind.u8   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 61).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 61).toNat : Int)),  Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Base64.sourceTU_fn_curlx_base64_encode.retTy rv⌝

theorem curlx_base64_encode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b4 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curlx_base64_encode" ++ prog.globalEnv).lookup "base64_encode" = none)
    (hce0 : enumConst? prog.tags "base64_encode" = none)
    (hcp0 : prog.fnProtos "base64_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "base64_encode" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hgv4 : (prog.fnStatics "curlx_base64_encode" ++ prog.globalEnv).lookup "curlx_base64encdec" = some (b4, (.array (.const_ (.int .i8)) (some 65)))) :
    PCMBodyValid prog cfg ext n "curlx_base64_encode" Curl.LibCurlx.Base64.sourceTU_fn_curlx_base64_encode (curlx_base64_encode_inferred_spec prog.tags b4 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha2
  subst _ha3
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_base64url_encode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `base64_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def curlx_base64url_encode_inferred_spec (_tags : TypeEnv) (b4 : BlockId) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Base64.sourceTU_fn_curlx_base64url_encode.params.map (·.ty)
  retTy := Curl.LibCurlx.Base64.sourceTU_fn_curlx_base64url_encode.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr b4 0,  ofIntCast IntKind.u8   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int)),  Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Base64.sourceTU_fn_curlx_base64url_encode.retTy rv⌝

theorem curlx_base64url_encode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b4 : BlockId} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "curlx_base64url_encode" ++ prog.globalEnv).lookup "base64_encode" = none)
    (hce0 : enumConst? prog.tags "base64_encode" = none)
    (hcp0 : prog.fnProtos "base64_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "base64_encode" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.ptr (.ptr (.int .i8))), (.ptr (.typedef "size_t" (.int .u64)))] false (.typedef "CURLcode" (.int .u32)) P0))
    (hgv4 : (prog.fnStatics "curlx_base64url_encode" ++ prog.globalEnv).lookup "base64url" = some (b4, (.array (.const_ (.int .i8)) (some 65)))) :
    PCMBodyValid prog cfg ext n "curlx_base64url_encode" Curl.LibCurlx.Base64.sourceTU_fn_curlx_base64url_encode (curlx_base64url_encode_inferred_spec prog.tags b4 P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha2
  subst _ha3
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

end Curl.Proof.Inferred2.LibCurlxBase64
