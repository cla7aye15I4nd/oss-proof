import Libidn2.Code.lib.«punycode.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/punycode.c`: bodies that call functions

`_idn2_punycode_decode`, `_idn2_punycode_encode`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Libidn2/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Libidn2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Libidn2.Proof.Inferred2.LibPunycode

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `_idn2_punycode_decode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `idn2_punycode_decode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def _idn2_punycode_decode_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libidn2.Lib.Punycode.sourceTU_fn__idn2_punycode_decode.params.map (·.ty)
  retTy := Libidn2.Lib.Punycode.sourceTU_fn__idn2_punycode_decode.retTy
  ghost := BitVec 64 × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int)), .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int)), Val.int IntKind.u64 g.1, Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Libidn2.Lib.Punycode.sourceTU_fn__idn2_punycode_decode.retTy rv⌝

theorem _idn2_punycode_decode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "_idn2_punycode_decode" ++ prog.globalEnv).lookup "idn2_punycode_decode" = none)
    (hce0 : enumConst? prog.tags "idn2_punycode_decode" = none)
    (hcp0 : prog.fnProtos "idn2_punycode_decode" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "size_t" (.int .u64)))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "size_t" (.int .u64)))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "size_t" (.int .u64)))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "idn2_punycode_decode" (PCMFnSpec.handed [(.ptr (.const_ (.int .i8))), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "size_t" (.int .u64)))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "_idn2_punycode_decode" Libidn2.Lib.Punycode.sourceTU_fn__idn2_punycode_decode (_idn2_punycode_decode_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `_idn2_punycode_encode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `idn2_punycode_encode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def _idn2_punycode_encode_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Libidn2.Lib.Punycode.sourceTU_fn__idn2_punycode_encode.params.map (·.ty)
  retTy := Libidn2.Lib.Punycode.sourceTU_fn__idn2_punycode_encode.retTy
  ghost := BitVec 64 × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int)), .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int)), Val.int IntKind.u64 g.1, Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Libidn2.Lib.Punycode.sourceTU_fn__idn2_punycode_encode.retTy rv⌝

theorem _idn2_punycode_encode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "_idn2_punycode_encode" ++ prog.globalEnv).lookup "idn2_punycode_encode" = none)
    (hce0 : enumConst? prog.tags "idn2_punycode_encode" = none)
    (hcp0 : prog.fnProtos "idn2_punycode_encode" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "size_t" (.int .u64)), (.ptr (.int .i8)), (.ptr (.typedef "size_t" (.int .u64)))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "size_t" (.int .u64)), (.ptr (.int .i8)), (.ptr (.typedef "size_t" (.int .u64)))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "size_t" (.int .u64)), (.ptr (.int .i8)), (.ptr (.typedef "size_t" (.int .u64)))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "idn2_punycode_encode" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.typedef "size_t" (.int .u64)), (.ptr (.int .i8)), (.ptr (.typedef "size_t" (.int .u64)))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "_idn2_punycode_encode" Libidn2.Lib.Punycode.sourceTU_fn__idn2_punycode_encode (_idn2_punycode_encode_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, b2, o2, b3, o3, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha1
  subst _ha2
  subst _ha3
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

end Libidn2.Proof.Inferred2.LibPunycode
