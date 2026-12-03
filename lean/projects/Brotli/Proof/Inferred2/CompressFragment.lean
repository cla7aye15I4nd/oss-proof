import Brotli.Code.c.enc.«compress_fragment.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `c/enc/compress_fragment.c`: bodies that call functions

`BrotliCompressFragmentFastImpl11`, `BrotliCompressFragmentFastImpl13`,
`BrotliCompressFragmentFastImpl15`, `BrotliCompressFragmentFastImpl9`, `IsMatch`.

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

namespace Brotli.Proof.Inferred2.CompressFragment

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliCompressFragmentFastImpl11`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliCompressFragmentFastImpl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliCompressFragmentFastImpl11_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.CompressFragment.sourceTU_fn_BrotliCompressFragmentFastImpl11.params.map (·.ty)
  retTy := Brotli.CompressFragment.sourceTU_fn_BrotliCompressFragmentFastImpl11.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 11).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 11).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.CompressFragment.sourceTU_fn_BrotliCompressFragmentFastImpl11.retTy rv⌝

theorem BrotliCompressFragmentFastImpl11_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliCompressFragmentFastImpl11" ++ prog.globalEnv).lookup "BrotliCompressFragmentFastImpl" = none)
    (hce0 : enumConst? prog.tags "BrotliCompressFragmentFastImpl" = none)
    (hcp0 : prog.fnProtos "BrotliCompressFragmentFastImpl" = some ((PCMFnSpec.handed [(.ptr (.typedef "BrotliOnePassArena" (.structTy "BrotliOnePassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BrotliOnePassArena" (.structTy "BrotliOnePassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BrotliOnePassArena" (.structTy "BrotliOnePassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliCompressFragmentFastImpl" (PCMFnSpec.handed [(.ptr (.typedef "BrotliOnePassArena" (.structTy "BrotliOnePassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "BrotliCompressFragmentFastImpl11" Brotli.CompressFragment.sourceTU_fn_BrotliCompressFragmentFastImpl11 (BrotliCompressFragmentFastImpl11_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, b4, o4, b5, o5, b6, o6, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  subst _ha4
  subst _ha5
  subst _ha6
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

/-- `BrotliCompressFragmentFastImpl13`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliCompressFragmentFastImpl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliCompressFragmentFastImpl13_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.CompressFragment.sourceTU_fn_BrotliCompressFragmentFastImpl13.params.map (·.ty)
  retTy := Brotli.CompressFragment.sourceTU_fn_BrotliCompressFragmentFastImpl13.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 13).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 13).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.CompressFragment.sourceTU_fn_BrotliCompressFragmentFastImpl13.retTy rv⌝

theorem BrotliCompressFragmentFastImpl13_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliCompressFragmentFastImpl13" ++ prog.globalEnv).lookup "BrotliCompressFragmentFastImpl" = none)
    (hce0 : enumConst? prog.tags "BrotliCompressFragmentFastImpl" = none)
    (hcp0 : prog.fnProtos "BrotliCompressFragmentFastImpl" = some ((PCMFnSpec.handed [(.ptr (.typedef "BrotliOnePassArena" (.structTy "BrotliOnePassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BrotliOnePassArena" (.structTy "BrotliOnePassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BrotliOnePassArena" (.structTy "BrotliOnePassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliCompressFragmentFastImpl" (PCMFnSpec.handed [(.ptr (.typedef "BrotliOnePassArena" (.structTy "BrotliOnePassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "BrotliCompressFragmentFastImpl13" Brotli.CompressFragment.sourceTU_fn_BrotliCompressFragmentFastImpl13 (BrotliCompressFragmentFastImpl13_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, b4, o4, b5, o5, b6, o6, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  subst _ha4
  subst _ha5
  subst _ha6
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

/-- `BrotliCompressFragmentFastImpl15`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliCompressFragmentFastImpl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliCompressFragmentFastImpl15_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.CompressFragment.sourceTU_fn_BrotliCompressFragmentFastImpl15.params.map (·.ty)
  retTy := Brotli.CompressFragment.sourceTU_fn_BrotliCompressFragmentFastImpl15.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 15).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 15).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.CompressFragment.sourceTU_fn_BrotliCompressFragmentFastImpl15.retTy rv⌝

theorem BrotliCompressFragmentFastImpl15_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliCompressFragmentFastImpl15" ++ prog.globalEnv).lookup "BrotliCompressFragmentFastImpl" = none)
    (hce0 : enumConst? prog.tags "BrotliCompressFragmentFastImpl" = none)
    (hcp0 : prog.fnProtos "BrotliCompressFragmentFastImpl" = some ((PCMFnSpec.handed [(.ptr (.typedef "BrotliOnePassArena" (.structTy "BrotliOnePassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BrotliOnePassArena" (.structTy "BrotliOnePassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BrotliOnePassArena" (.structTy "BrotliOnePassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliCompressFragmentFastImpl" (PCMFnSpec.handed [(.ptr (.typedef "BrotliOnePassArena" (.structTy "BrotliOnePassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "BrotliCompressFragmentFastImpl15" Brotli.CompressFragment.sourceTU_fn_BrotliCompressFragmentFastImpl15 (BrotliCompressFragmentFastImpl15_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, b4, o4, b5, o5, b6, o6, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  subst _ha4
  subst _ha5
  subst _ha6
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

/-- `BrotliCompressFragmentFastImpl9`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliCompressFragmentFastImpl`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliCompressFragmentFastImpl9_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.CompressFragment.sourceTU_fn_BrotliCompressFragmentFastImpl9.params.map (·.ty)
  retTy := Brotli.CompressFragment.sourceTU_fn_BrotliCompressFragmentFastImpl9.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BitVec 32 × BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .int .i32 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.int IntKind.i32 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 9).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 9).toNat : Int)),  Val.ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.CompressFragment.sourceTU_fn_BrotliCompressFragmentFastImpl9.retTy rv⌝

theorem BrotliCompressFragmentFastImpl9_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliCompressFragmentFastImpl9" ++ prog.globalEnv).lookup "BrotliCompressFragmentFastImpl" = none)
    (hce0 : enumConst? prog.tags "BrotliCompressFragmentFastImpl" = none)
    (hcp0 : prog.fnProtos "BrotliCompressFragmentFastImpl" = some ((PCMFnSpec.handed [(.ptr (.typedef "BrotliOnePassArena" (.structTy "BrotliOnePassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BrotliOnePassArena" (.structTy "BrotliOnePassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BrotliOnePassArena" (.structTy "BrotliOnePassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliCompressFragmentFastImpl" (PCMFnSpec.handed [(.ptr (.typedef "BrotliOnePassArena" (.structTy "BrotliOnePassArena"))), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64)), (.int .i32), (.ptr (.int .i32)), (.typedef "size_t" (.int .u64)), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "BrotliCompressFragmentFastImpl9" Brotli.CompressFragment.sourceTU_fn_BrotliCompressFragmentFastImpl9 (BrotliCompressFragmentFastImpl9_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, _x3, b4, o4, b5, o5, b6, o6, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  subst _ha4
  subst _ha5
  subst _ha6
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

/-- `IsMatch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliUnalignedRead32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def IsMatch_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.CompressFragment.sourceTU_fn_IsMatch.params.map (·.ty)
  retTy := Brotli.CompressFragment.sourceTU_fn_IsMatch.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 8 × BitVec 8 × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 4 < ptrDiffLimit ∧ g.2.2.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.CompressFragment.sourceTU_fn_IsMatch.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.int .u8) (.int .u8 g.2.2.2.2.2.2.1)

theorem IsMatch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "IsMatch" ++ prog.globalEnv).lookup "BrotliUnalignedRead32" = none)
    (hce0 : enumConst? prog.tags "BrotliUnalignedRead32" = none)
    (hcp0 : prog.fnProtos "BrotliUnalignedRead32" = some ((PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliUnalignedRead32" (PCMFnSpec.handed [(.ptr (.const_ .void))] false (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) P0)) :
    PCMBodyValid prog cfg ext n "IsMatch" Brotli.CompressFragment.sourceTU_fn_IsMatch (IsMatch_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Brotli.Proof.Inferred2.CompressFragment
