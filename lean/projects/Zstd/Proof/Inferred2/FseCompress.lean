import Zstd.Code.lib.compress.«fse_compress.c»
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/compress/fse_compress.c`: bodies that call functions

`FSE_compress_usingCTable`, `FSE_minTableLog`, `FSE_optimalTableLog`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. Of a callee whose specification was inferred before
(`Zstd/Proof/Inferred/`) the theorem assumes that it meets that specification (`hcv…`), and
the body's precondition owns the cells that specification asks for. A callee without one is
handed a precondition (`PCMFnSpec.handed`): the theorem holds for every precondition `P…` of
it, assumes that the callee is safe under `P…` and returns a canonical result, and the body's
precondition owns `P…` at the arguments of each call, next to the cells the body touches
itself. In both cases the program is assumed to declare the callee with the type the theorem
names (`hcp…`). The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred2.FseCompress

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `FSE_compress_usingCTable`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `FSE_compress_usingCTable_generic`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def FSE_compress_usingCTable_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.FseCompress.sourceTU_fn_FSE_compress_usingCTable.params.map (·.ty)
  retTy := Zstd.FseCompress.sourceTU_fn_FSE_compress_usingCTable.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BlockId × Nat × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 1).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 1).toNat : Int))] ∗
    P0 g.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int)),  Val.int IntKind.u64 g.2.2.2.2.2.1, Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int)),  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 0).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.FseCompress.sourceTU_fn_FSE_compress_usingCTable.retTy rv⌝

theorem FSE_compress_usingCTable_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "FSE_compress_usingCTable" ++ prog.globalEnv).lookup "FSE_compress_usingCTable_generic" = none)
    (hce0 : enumConst? prog.tags "FSE_compress_usingCTable_generic" = none)
    (hcp0 : prog.fnProtos "FSE_compress_usingCTable_generic" = some ((PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.const_ (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.const_ (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.const_ (.int .u32))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "FSE_compress_usingCTable_generic" (PCMFnSpec.handed [(.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.ptr (.const_ (.typedef "FSE_CTable" (.int .u32)))), (.const_ (.int .u32))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "FSE_compress_usingCTable" Zstd.FseCompress.sourceTU_fn_FSE_compress_usingCTable (FSE_compress_usingCTable_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, _x3, b4, o4, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha2
  subst _ha4
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha3 with _ _hb3
  replace _hb3 := _hb3.symm
  subst _hb3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `FSE_minTableLog`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_highbit32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def FSE_minTableLog_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.FseCompress.sourceTU_fn_FSE_minTableLog.params.map (·.ty)
  retTy := Zstd.FseCompress.sourceTU_fn_FSE_minTableLog.retTy
  ghost := BitVec 64 × BitVec 32 × G0 × G0
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u32 g.2.1]⌝ ∗
    P0 g.2.2.1 [Val.int IntKind.u32   (BitVec.ofInt IntKind.u32.bits (if IntKind.u64.signed = true then g.1.toInt else (↑g.1.toNat : Int)))] ∗
    P0 g.2.2.2 [Val.int IntKind.u32 g.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.FseCompress.sourceTU_fn_FSE_minTableLog.retTy rv⌝

theorem FSE_minTableLog_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "FSE_minTableLog" ++ prog.globalEnv).lookup "ZSTD_highbit32" = none)
    (hce0 : enumConst? prog.tags "ZSTD_highbit32" = none)
    (hcp0 : prog.fnProtos "ZSTD_highbit32" = some ((PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0).retTy, (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0).paramTys, (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_highbit32" (PCMFnSpec.handed [(.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))] false (.int .u32) P0)) :
    PCMBodyValid prog cfg ext n "FSE_minTableLog" Zstd.FseCompress.sourceTU_fn_FSE_minTableLog (FSE_minTableLog_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, _x1, gc0, gc1⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `FSE_optimalTableLog`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `FSE_optimalTableLog_internal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def FSE_optimalTableLog_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.FseCompress.sourceTU_fn_FSE_optimalTableLog.params.map (·.ty)
  retTy := Zstd.FseCompress.sourceTU_fn_FSE_optimalTableLog.retTy
  ghost := BitVec 32 × BitVec 64 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u64 g.2.1, .int .u32 g.2.2.1]⌝ ∗
    P0 g.2.2.2 [Val.int IntKind.u32 g.1, Val.int IntKind.u64 g.2.1, Val.int IntKind.u32 g.2.2.1,  ofIntCast IntKind.u32   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 2).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 2).toNat : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.FseCompress.sourceTU_fn_FSE_optimalTableLog.retTy rv⌝

theorem FSE_optimalTableLog_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "FSE_optimalTableLog" ++ prog.globalEnv).lookup "FSE_optimalTableLog_internal" = none)
    (hce0 : enumConst? prog.tags "FSE_optimalTableLog_internal" = none)
    (hcp0 : prog.fnProtos "FSE_optimalTableLog_internal" = some ((PCMFnSpec.handed [(.int .u32), (.typedef "size_t" (.int .u64)), (.int .u32), (.int .u32)] false (.int .u32) P0).retTy, (PCMFnSpec.handed [(.int .u32), (.typedef "size_t" (.int .u64)), (.int .u32), (.int .u32)] false (.int .u32) P0).paramTys, (PCMFnSpec.handed [(.int .u32), (.typedef "size_t" (.int .u64)), (.int .u32), (.int .u32)] false (.int .u32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "FSE_optimalTableLog_internal" (PCMFnSpec.handed [(.int .u32), (.typedef "size_t" (.int .u64)), (.int .u32), (.int .u32)] false (.int .u32) P0)) :
    PCMBodyValid prog cfg ext n "FSE_optimalTableLog" Zstd.FseCompress.sourceTU_fn_FSE_optimalTableLog (FSE_optimalTableLog_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, _x1, _x2, gc0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

end Zstd.Proof.Inferred2.FseCompress
