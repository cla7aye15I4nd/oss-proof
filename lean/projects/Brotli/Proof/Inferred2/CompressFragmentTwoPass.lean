import Brotli.Code.c.enc.«compress_fragment_two_pass.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `c/enc/compress_fragment_two_pass.c`: bodies that call functions

`BrotliCompressFragmentTwoPassImpl10`, `BrotliCompressFragmentTwoPassImpl11`,
`BrotliCompressFragmentTwoPassImpl12`, `BrotliCompressFragmentTwoPassImpl13`,
`BrotliCompressFragmentTwoPassImpl14`, `BrotliCompressFragmentTwoPassImpl15`,
`BrotliCompressFragmentTwoPassImpl16`, `BrotliCompressFragmentTwoPassImpl17`,
`BrotliCompressFragmentTwoPassImpl8`, `BrotliCompressFragmentTwoPassImpl9`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Brotli/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Brotli/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Brotli.Proof.Inferred2.CompressFragmentTwoPass

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliCompressFragmentTwoPassImpl10`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliCompressFragmentTwoPassImpl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliCompressFragmentTwoPassImpl10_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl10.params.map (·.ty)
  retTy := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl10.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 10).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 10).toNat : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt    else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl10.retTy rv⌝

theorem BrotliCompressFragmentTwoPassImpl10_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliCompressFragmentTwoPassImpl10" ++ prog.globalEnv).lookup "BrotliCompressFragmentTwoPassImpl" = none)
    (hce0 : enumConst? prog.tags "BrotliCompressFragmentTwoPassImpl" = none)
    (hcp0 : prog.fnProtos "BrotliCompressFragmentTwoPassImpl" = some ((PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliCompressFragmentTwoPassImpl" (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "BrotliCompressFragmentTwoPassImpl10" Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl10 (BrotliCompressFragmentTwoPassImpl10_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, b4, o4, b5, o5, b6, o6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha4
  subst _ha5
  subst _ha6
  subst _ha7
  subst _ha8
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliCompressFragmentTwoPassImpl11`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliCompressFragmentTwoPassImpl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliCompressFragmentTwoPassImpl11_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl11.params.map (·.ty)
  retTy := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl11.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 11).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 11).toNat : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt    else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl11.retTy rv⌝

theorem BrotliCompressFragmentTwoPassImpl11_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliCompressFragmentTwoPassImpl11" ++ prog.globalEnv).lookup "BrotliCompressFragmentTwoPassImpl" = none)
    (hce0 : enumConst? prog.tags "BrotliCompressFragmentTwoPassImpl" = none)
    (hcp0 : prog.fnProtos "BrotliCompressFragmentTwoPassImpl" = some ((PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliCompressFragmentTwoPassImpl" (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "BrotliCompressFragmentTwoPassImpl11" Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl11 (BrotliCompressFragmentTwoPassImpl11_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, b4, o4, b5, o5, b6, o6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha4
  subst _ha5
  subst _ha6
  subst _ha7
  subst _ha8
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliCompressFragmentTwoPassImpl12`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliCompressFragmentTwoPassImpl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliCompressFragmentTwoPassImpl12_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl12.params.map (·.ty)
  retTy := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl12.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 12).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 12).toNat : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt    else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl12.retTy rv⌝

theorem BrotliCompressFragmentTwoPassImpl12_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliCompressFragmentTwoPassImpl12" ++ prog.globalEnv).lookup "BrotliCompressFragmentTwoPassImpl" = none)
    (hce0 : enumConst? prog.tags "BrotliCompressFragmentTwoPassImpl" = none)
    (hcp0 : prog.fnProtos "BrotliCompressFragmentTwoPassImpl" = some ((PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliCompressFragmentTwoPassImpl" (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "BrotliCompressFragmentTwoPassImpl12" Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl12 (BrotliCompressFragmentTwoPassImpl12_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, b4, o4, b5, o5, b6, o6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha4
  subst _ha5
  subst _ha6
  subst _ha7
  subst _ha8
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliCompressFragmentTwoPassImpl13`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliCompressFragmentTwoPassImpl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliCompressFragmentTwoPassImpl13_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl13.params.map (·.ty)
  retTy := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl13.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 13).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 13).toNat : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt    else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl13.retTy rv⌝

theorem BrotliCompressFragmentTwoPassImpl13_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliCompressFragmentTwoPassImpl13" ++ prog.globalEnv).lookup "BrotliCompressFragmentTwoPassImpl" = none)
    (hce0 : enumConst? prog.tags "BrotliCompressFragmentTwoPassImpl" = none)
    (hcp0 : prog.fnProtos "BrotliCompressFragmentTwoPassImpl" = some ((PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliCompressFragmentTwoPassImpl" (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "BrotliCompressFragmentTwoPassImpl13" Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl13 (BrotliCompressFragmentTwoPassImpl13_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, b4, o4, b5, o5, b6, o6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha4
  subst _ha5
  subst _ha6
  subst _ha7
  subst _ha8
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliCompressFragmentTwoPassImpl14`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliCompressFragmentTwoPassImpl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliCompressFragmentTwoPassImpl14_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl14.params.map (·.ty)
  retTy := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl14.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 14).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 14).toNat : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt    else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl14.retTy rv⌝

theorem BrotliCompressFragmentTwoPassImpl14_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliCompressFragmentTwoPassImpl14" ++ prog.globalEnv).lookup "BrotliCompressFragmentTwoPassImpl" = none)
    (hce0 : enumConst? prog.tags "BrotliCompressFragmentTwoPassImpl" = none)
    (hcp0 : prog.fnProtos "BrotliCompressFragmentTwoPassImpl" = some ((PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliCompressFragmentTwoPassImpl" (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "BrotliCompressFragmentTwoPassImpl14" Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl14 (BrotliCompressFragmentTwoPassImpl14_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, b4, o4, b5, o5, b6, o6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha4
  subst _ha5
  subst _ha6
  subst _ha7
  subst _ha8
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliCompressFragmentTwoPassImpl15`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliCompressFragmentTwoPassImpl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliCompressFragmentTwoPassImpl15_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl15.params.map (·.ty)
  retTy := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl15.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 15).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 15).toNat : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt    else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl15.retTy rv⌝

theorem BrotliCompressFragmentTwoPassImpl15_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliCompressFragmentTwoPassImpl15" ++ prog.globalEnv).lookup "BrotliCompressFragmentTwoPassImpl" = none)
    (hce0 : enumConst? prog.tags "BrotliCompressFragmentTwoPassImpl" = none)
    (hcp0 : prog.fnProtos "BrotliCompressFragmentTwoPassImpl" = some ((PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliCompressFragmentTwoPassImpl" (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "BrotliCompressFragmentTwoPassImpl15" Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl15 (BrotliCompressFragmentTwoPassImpl15_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, b4, o4, b5, o5, b6, o6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha4
  subst _ha5
  subst _ha6
  subst _ha7
  subst _ha8
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliCompressFragmentTwoPassImpl16`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliCompressFragmentTwoPassImpl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliCompressFragmentTwoPassImpl16_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl16.params.map (·.ty)
  retTy := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl16.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 16).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 16).toNat : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt    else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl16.retTy rv⌝

theorem BrotliCompressFragmentTwoPassImpl16_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliCompressFragmentTwoPassImpl16" ++ prog.globalEnv).lookup "BrotliCompressFragmentTwoPassImpl" = none)
    (hce0 : enumConst? prog.tags "BrotliCompressFragmentTwoPassImpl" = none)
    (hcp0 : prog.fnProtos "BrotliCompressFragmentTwoPassImpl" = some ((PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliCompressFragmentTwoPassImpl" (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "BrotliCompressFragmentTwoPassImpl16" Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl16 (BrotliCompressFragmentTwoPassImpl16_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, b4, o4, b5, o5, b6, o6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha4
  subst _ha5
  subst _ha6
  subst _ha7
  subst _ha8
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliCompressFragmentTwoPassImpl17`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliCompressFragmentTwoPassImpl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliCompressFragmentTwoPassImpl17_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl17.params.map (·.ty)
  retTy := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl17.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 17).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 17).toNat : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 6).toInt    else (↑(BitVec.ofInt IntKind.i32.bits 6).toNat : Int))),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl17.retTy rv⌝

theorem BrotliCompressFragmentTwoPassImpl17_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliCompressFragmentTwoPassImpl17" ++ prog.globalEnv).lookup "BrotliCompressFragmentTwoPassImpl" = none)
    (hce0 : enumConst? prog.tags "BrotliCompressFragmentTwoPassImpl" = none)
    (hcp0 : prog.fnProtos "BrotliCompressFragmentTwoPassImpl" = some ((PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliCompressFragmentTwoPassImpl" (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "BrotliCompressFragmentTwoPassImpl17" Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl17 (BrotliCompressFragmentTwoPassImpl17_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, b4, o4, b5, o5, b6, o6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha4
  subst _ha5
  subst _ha6
  subst _ha7
  subst _ha8
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliCompressFragmentTwoPassImpl8`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliCompressFragmentTwoPassImpl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliCompressFragmentTwoPassImpl8_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl8.params.map (·.ty)
  retTy := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl8.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 8).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 8).toNat : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt    else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl8.retTy rv⌝

theorem BrotliCompressFragmentTwoPassImpl8_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliCompressFragmentTwoPassImpl8" ++ prog.globalEnv).lookup "BrotliCompressFragmentTwoPassImpl" = none)
    (hce0 : enumConst? prog.tags "BrotliCompressFragmentTwoPassImpl" = none)
    (hcp0 : prog.fnProtos "BrotliCompressFragmentTwoPassImpl" = some ((PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliCompressFragmentTwoPassImpl" (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "BrotliCompressFragmentTwoPassImpl8" Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl8 (BrotliCompressFragmentTwoPassImpl8_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, b4, o4, b5, o5, b6, o6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha4
  subst _ha5
  subst _ha6
  subst _ha7
  subst _ha8
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliCompressFragmentTwoPassImpl9`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliCompressFragmentTwoPassImpl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliCompressFragmentTwoPassImpl9_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl9.params.map (·.ty)
  retTy := Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl9.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 9).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 9).toNat : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits    (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 4).toInt    else (↑(BitVec.ofInt IntKind.i32.bits 4).toNat : Int))),  Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl9.retTy rv⌝

theorem BrotliCompressFragmentTwoPassImpl9_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliCompressFragmentTwoPassImpl9" ++ prog.globalEnv).lookup "BrotliCompressFragmentTwoPassImpl" = none)
    (hce0 : enumConst? prog.tags "BrotliCompressFragmentTwoPassImpl" = none)
    (hcp0 : prog.fnProtos "BrotliCompressFragmentTwoPassImpl" = some ((PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliCompressFragmentTwoPassImpl" (PCMFnSpec.handed [(.ptr (.typedef "BrotliTwoPassArena" (.structTy "BrotliTwoPassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "BrotliCompressFragmentTwoPassImpl9" Brotli.CompressFragmentTwoPass.sourceTU_fn_BrotliCompressFragmentTwoPassImpl9 (BrotliCompressFragmentTwoPassImpl9_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, b4, o4, b5, o5, b6, o6, b7, o7, b8, o8, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha4
  subst _ha5
  subst _ha6
  subst _ha7
  subst _ha8
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

end Brotli.Proof.Inferred2.CompressFragmentTwoPass
