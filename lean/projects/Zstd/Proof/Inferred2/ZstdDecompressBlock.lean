import Zstd.Code.lib.decompress.«zstd_decompress_block.c»
import Zstd.Proof.Inferred.EntropyCommon
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `lib/decompress/zstd_decompress_block.c`: bodies that call functions

`ZSTD_buildFSETable`, `ZSTD_buildFSETable_body_bmi2`, `ZSTD_buildFSETable_body_default`,
`ZSTD_decompressBlock`, `ZSTD_decompressSequencesLong_bmi2`,
`ZSTD_decompressSequencesLong_default`, `ZSTD_decompressSequencesSplitLitBuffer_bmi2`,
`ZSTD_decompressSequencesSplitLitBuffer_default`, `ZSTD_decompressSequences_bmi2`,
`ZSTD_decompressSequences_default`, `ZSTD_maxShortOffset`, `ZSTD_totalHistorySize`.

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

namespace Zstd.Proof.Inferred2.ZstdDecompressBlock

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_buildFSETable`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_buildFSETable_body_bmi2`, `ZSTD_buildFSETable_body_default`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_buildFSETable_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_buildFSETable.params.map (·.ty)
  retTy := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_buildFSETable.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 64 × BitVec 32 × G0 × G1
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1] ∗
    P1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_buildFSETable.retTy rv⌝

theorem ZSTD_buildFSETable_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_buildFSETable" ++ prog.globalEnv).lookup "ZSTD_buildFSETable_body_bmi2" = none)
    (hce0 : enumConst? prog.tags "ZSTD_buildFSETable_body_bmi2" = none)
    (hcp0 : prog.fnProtos "ZSTD_buildFSETable_body_bmi2" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_seqSymbol" (.anonStruct [("nextState", (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("nbAdditionalBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("nbBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("baseValue", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.const_ (.int .i16))), (.int .u32), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.const_ (.typedef "U8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.int .u32), (.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_seqSymbol" (.anonStruct [("nextState", (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("nbAdditionalBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("nbBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("baseValue", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.const_ (.int .i16))), (.int .u32), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.const_ (.typedef "U8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.int .u32), (.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_seqSymbol" (.anonStruct [("nextState", (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("nbAdditionalBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("nbBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("baseValue", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.const_ (.int .i16))), (.int .u32), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.const_ (.typedef "U8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.int .u32), (.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_buildFSETable_body_bmi2" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_seqSymbol" (.anonStruct [("nextState", (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("nbAdditionalBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("nbBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("baseValue", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.const_ (.int .i16))), (.int .u32), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.const_ (.typedef "U8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.int .u32), (.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0))
    (hcl1 : (prog.fnStatics "ZSTD_buildFSETable" ++ prog.globalEnv).lookup "ZSTD_buildFSETable_body_default" = none)
    (hce1 : enumConst? prog.tags "ZSTD_buildFSETable_body_default" = none)
    (hcp1 : prog.fnProtos "ZSTD_buildFSETable_body_default" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_seqSymbol" (.anonStruct [("nextState", (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("nbAdditionalBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("nbBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("baseValue", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.const_ (.int .i16))), (.int .u32), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.const_ (.typedef "U8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.int .u32), (.ptr .void), (.typedef "size_t" (.int .u64))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_seqSymbol" (.anonStruct [("nextState", (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("nbAdditionalBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("nbBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("baseValue", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.const_ (.int .i16))), (.int .u32), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.const_ (.typedef "U8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.int .u32), (.ptr .void), (.typedef "size_t" (.int .u64))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_seqSymbol" (.anonStruct [("nextState", (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("nbAdditionalBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("nbBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("baseValue", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.const_ (.int .i16))), (.int .u32), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.const_ (.typedef "U8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.int .u32), (.ptr .void), (.typedef "size_t" (.int .u64))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_buildFSETable_body_default" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_seqSymbol" (.anonStruct [("nextState", (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("nbAdditionalBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("nbBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("baseValue", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.const_ (.int .i16))), (.int .u32), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.const_ (.typedef "U8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.int .u32), (.ptr .void), (.typedef "size_t" (.int .u64))] false .void P1)) :
    PCMBodyValid prog cfg ext n "ZSTD_buildFSETable" Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_buildFSETable (ZSTD_buildFSETable_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, b4, o4, _x5, b6, o6, _x7, _x8, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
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
  subst _ha3
  subst _ha4
  subst _ha6
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha7 with _ _hb7
  replace _hb7 := _hb7.symm
  subst _hb7
  injection _ha8 with _ _hb8
  replace _hb8 := _hb8.symm
  subst _hb8
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_buildFSETable_body_bmi2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_buildFSETable_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_buildFSETable_body_bmi2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_buildFSETable_body_bmi2.params.map (·.ty)
  retTy := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_buildFSETable_body_bmi2.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_buildFSETable_body_bmi2.retTy rv⌝

theorem ZSTD_buildFSETable_body_bmi2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_buildFSETable_body_bmi2" ++ prog.globalEnv).lookup "ZSTD_buildFSETable_body" = none)
    (hce0 : enumConst? prog.tags "ZSTD_buildFSETable_body" = none)
    (hcp0 : prog.fnProtos "ZSTD_buildFSETable_body" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_seqSymbol" (.anonStruct [("nextState", (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("nbAdditionalBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("nbBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("baseValue", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.const_ (.int .i16))), (.int .u32), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.const_ (.typedef "U8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.int .u32), (.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_seqSymbol" (.anonStruct [("nextState", (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("nbAdditionalBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("nbBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("baseValue", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.const_ (.int .i16))), (.int .u32), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.const_ (.typedef "U8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.int .u32), (.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_seqSymbol" (.anonStruct [("nextState", (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("nbAdditionalBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("nbBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("baseValue", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.const_ (.int .i16))), (.int .u32), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.const_ (.typedef "U8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.int .u32), (.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_buildFSETable_body" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_seqSymbol" (.anonStruct [("nextState", (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("nbAdditionalBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("nbBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("baseValue", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.const_ (.int .i16))), (.int .u32), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.const_ (.typedef "U8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.int .u32), (.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_buildFSETable_body_bmi2" Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_buildFSETable_body_bmi2 (ZSTD_buildFSETable_body_bmi2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, b4, o4, _x5, b6, o6, _x7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha3
  subst _ha4
  subst _ha6
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha7 with _ _hb7
  replace _hb7 := _hb7.symm
  subst _hb7
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_buildFSETable_body_default`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_buildFSETable_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_buildFSETable_body_default_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_buildFSETable_body_default.params.map (·.ty)
  retTy := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_buildFSETable_body_default.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.1 : Int)), .int .u32 g.2.2.2.2.2.2.2.2.2.1, .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_buildFSETable_body_default.retTy rv⌝

theorem ZSTD_buildFSETable_body_default_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_buildFSETable_body_default" ++ prog.globalEnv).lookup "ZSTD_buildFSETable_body" = none)
    (hce0 : enumConst? prog.tags "ZSTD_buildFSETable_body" = none)
    (hcp0 : prog.fnProtos "ZSTD_buildFSETable_body" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_seqSymbol" (.anonStruct [("nextState", (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("nbAdditionalBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("nbBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("baseValue", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.const_ (.int .i16))), (.int .u32), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.const_ (.typedef "U8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.int .u32), (.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_seqSymbol" (.anonStruct [("nextState", (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("nbAdditionalBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("nbBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("baseValue", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.const_ (.int .i16))), (.int .u32), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.const_ (.typedef "U8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.int .u32), (.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_seqSymbol" (.anonStruct [("nextState", (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("nbAdditionalBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("nbBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("baseValue", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.const_ (.int .i16))), (.int .u32), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.const_ (.typedef "U8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.int .u32), (.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_buildFSETable_body" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_seqSymbol" (.anonStruct [("nextState", (.typedef "U16" (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))), ("nbAdditionalBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("nbBits", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("baseValue", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))]))), (.ptr (.const_ (.int .i16))), (.int .u32), (.ptr (.const_ (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))), (.ptr (.const_ (.typedef "U8" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), (.int .u32), (.ptr .void), (.typedef "size_t" (.int .u64))] false .void P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_buildFSETable_body_default" Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_buildFSETable_body_default (ZSTD_buildFSETable_body_default_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, b4, o4, _x5, b6, o6, _x7, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  subst _ha1
  subst _ha3
  subst _ha4
  subst _ha6
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha7 with _ _hb7
  replace _hb7 := _hb7.symm
  subst _hb7
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_decompressBlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_decompressBlock_deprecated`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_decompressBlock_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressBlock.params.map (·.ty)
  retTy := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressBlock.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressBlock.retTy rv⌝

theorem ZSTD_decompressBlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_decompressBlock" ++ prog.globalEnv).lookup "ZSTD_decompressBlock_deprecated" = none)
    (hce0 : enumConst? prog.tags "ZSTD_decompressBlock_deprecated" = none)
    (hcp0 : prog.fnProtos "ZSTD_decompressBlock_deprecated" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_decompressBlock_deprecated" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_decompressBlock" Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressBlock (ZSTD_decompressBlock_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 _
  subst _ha0
  subst _ha1
  subst _ha3
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_decompressSequencesLong_bmi2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_decompressSequencesLong_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_decompressSequencesLong_bmi2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequencesLong_bmi2.params.map (·.ty)
  retTy := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequencesLong_bmi2.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequencesLong_bmi2.retTy rv⌝

theorem ZSTD_decompressSequencesLong_bmi2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_decompressSequencesLong_bmi2" ++ prog.globalEnv).lookup "ZSTD_decompressSequencesLong_body" = none)
    (hce0 : enumConst? prog.tags "ZSTD_decompressSequencesLong_body" = none)
    (hcp0 : prog.fnProtos "ZSTD_decompressSequencesLong_body" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_decompressSequencesLong_body" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_decompressSequencesLong_bmi2" Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequencesLong_bmi2 (ZSTD_decompressSequencesLong_bmi2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, _x5, _x6, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  subst _ha3
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_decompressSequencesLong_default`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_decompressSequencesLong_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_decompressSequencesLong_default_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequencesLong_default.params.map (·.ty)
  retTy := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequencesLong_default.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequencesLong_default.retTy rv⌝

theorem ZSTD_decompressSequencesLong_default_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_decompressSequencesLong_default" ++ prog.globalEnv).lookup "ZSTD_decompressSequencesLong_body" = none)
    (hce0 : enumConst? prog.tags "ZSTD_decompressSequencesLong_body" = none)
    (hcp0 : prog.fnProtos "ZSTD_decompressSequencesLong_body" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_decompressSequencesLong_body" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_decompressSequencesLong_default" Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequencesLong_default (ZSTD_decompressSequencesLong_default_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, _x5, _x6, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  subst _ha3
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_decompressSequencesSplitLitBuffer_bmi2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_decompressSequences_bodySplitLitBuffer`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_decompressSequencesSplitLitBuffer_bmi2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequencesSplitLitBuffer_bmi2.params.map (·.ty)
  retTy := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequencesSplitLitBuffer_bmi2.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequencesSplitLitBuffer_bmi2.retTy rv⌝

theorem ZSTD_decompressSequencesSplitLitBuffer_bmi2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_decompressSequencesSplitLitBuffer_bmi2" ++ prog.globalEnv).lookup "ZSTD_decompressSequences_bodySplitLitBuffer" = none)
    (hce0 : enumConst? prog.tags "ZSTD_decompressSequences_bodySplitLitBuffer" = none)
    (hcp0 : prog.fnProtos "ZSTD_decompressSequences_bodySplitLitBuffer" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_decompressSequences_bodySplitLitBuffer" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_decompressSequencesSplitLitBuffer_bmi2" Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequencesSplitLitBuffer_bmi2 (ZSTD_decompressSequencesSplitLitBuffer_bmi2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, _x5, _x6, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  subst _ha3
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_decompressSequencesSplitLitBuffer_default`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_decompressSequences_bodySplitLitBuffer`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_decompressSequencesSplitLitBuffer_default_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequencesSplitLitBuffer_default.params.map (·.ty)
  retTy := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequencesSplitLitBuffer_default.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequencesSplitLitBuffer_default.retTy rv⌝

theorem ZSTD_decompressSequencesSplitLitBuffer_default_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_decompressSequencesSplitLitBuffer_default" ++ prog.globalEnv).lookup "ZSTD_decompressSequences_bodySplitLitBuffer" = none)
    (hce0 : enumConst? prog.tags "ZSTD_decompressSequences_bodySplitLitBuffer" = none)
    (hcp0 : prog.fnProtos "ZSTD_decompressSequences_bodySplitLitBuffer" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_decompressSequences_bodySplitLitBuffer" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_decompressSequencesSplitLitBuffer_default" Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequencesSplitLitBuffer_default (ZSTD_decompressSequencesSplitLitBuffer_default_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, _x5, _x6, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  subst _ha3
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_decompressSequences_bmi2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_decompressSequences_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_decompressSequences_bmi2_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequences_bmi2.params.map (·.ty)
  retTy := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequences_bmi2.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequences_bmi2.retTy rv⌝

theorem ZSTD_decompressSequences_bmi2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_decompressSequences_bmi2" ++ prog.globalEnv).lookup "ZSTD_decompressSequences_body" = none)
    (hce0 : enumConst? prog.tags "ZSTD_decompressSequences_body" = none)
    (hcp0 : prog.fnProtos "ZSTD_decompressSequences_body" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_decompressSequences_body" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_decompressSequences_bmi2" Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequences_bmi2 (ZSTD_decompressSequences_bmi2_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, _x5, _x6, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  subst _ha3
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_decompressSequences_default`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_decompressSequences_body`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_decompressSequences_default_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequences_default.params.map (·.ty)
  retTy := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequences_default.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockId × Nat × BitVec 64 × BitVec 32 × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1, .ptr g.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2.1, .int .u32 g.2.2.2.2.2.2.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.1,  Val.ptr g.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.1 : Int)), Val.int IntKind.u64 g.2.2.2.2.2.2.2.1, Val.int IntKind.i32 g.2.2.2.2.2.2.2.2.1, Val.int IntKind.u32 g.2.2.2.2.2.2.2.2.2.1]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequences_default.retTy rv⌝

theorem ZSTD_decompressSequences_default_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_decompressSequences_default" ++ prog.globalEnv).lookup "ZSTD_decompressSequences_body" = none)
    (hce0 : enumConst? prog.tags "ZSTD_decompressSequences_body" = none)
    (hcp0 : prog.fnProtos "ZSTD_decompressSequences_body" = some ((PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_decompressSequences_body" (PCMFnSpec.handed [(.ptr (.typedef "ZSTD_DCtx" (.structTy "ZSTD_DCtx_s"))), (.ptr .void), (.typedef "size_t" (.int .u64)), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64)), (.int .i32), (.const_ (.typedef "ZSTD_longOffset_e" (.int .u32)))] false (.typedef "size_t" (.int .u64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_decompressSequences_default" Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_decompressSequences_default (ZSTD_decompressSequences_default_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, b3, o3, _x4, _x5, _x6, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 _
  subst _ha0
  subst _ha1
  subst _ha3
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  injection _ha4 with _ _hb4
  replace _hb4 := _hb4.symm
  subst _hb4
  injection _ha5 with _ _hb5
  replace _hb5 := _hb5.symm
  subst _hb5
  injection _ha6 with _ _hb6
  replace _hb6 := _hb6.symm
  subst _hb6
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_maxShortOffset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `MEM_64bits`, `MEM_32bits`: the theorem assumes that each meets its own inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_maxShortOffset_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_maxShortOffset.params.map (·.ty)
  retTy := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_maxShortOffset.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_maxShortOffset.retTy rv⌝

theorem ZSTD_maxShortOffset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "ZSTD_maxShortOffset" ++ prog.globalEnv).lookup "MEM_64bits" = none)
    (hce0 : enumConst? prog.tags "MEM_64bits" = none)
    (hcp0 : prog.fnProtos "MEM_64bits" = some ((Zstd.Proof.Inferred.EntropyCommon.MEM_64bits_inferred_spec prog.tags).retTy, (Zstd.Proof.Inferred.EntropyCommon.MEM_64bits_inferred_spec prog.tags).paramTys, (Zstd.Proof.Inferred.EntropyCommon.MEM_64bits_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "MEM_64bits" (Zstd.Proof.Inferred.EntropyCommon.MEM_64bits_inferred_spec prog.tags))
    (hcl1 : (prog.fnStatics "ZSTD_maxShortOffset" ++ prog.globalEnv).lookup "MEM_32bits" = none)
    (hce1 : enumConst? prog.tags "MEM_32bits" = none)
    (hcp1 : prog.fnProtos "MEM_32bits" = some ((Zstd.Proof.Inferred.EntropyCommon.MEM_32bits_inferred_spec prog.tags).retTy, (Zstd.Proof.Inferred.EntropyCommon.MEM_32bits_inferred_spec prog.tags).paramTys, (Zstd.Proof.Inferred.EntropyCommon.MEM_32bits_inferred_spec prog.tags).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "MEM_32bits" (Zstd.Proof.Inferred.EntropyCommon.MEM_32bits_inferred_spec prog.tags)) :
    PCMBodyValid prog cfg ext n "ZSTD_maxShortOffset" Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_maxShortOffset (ZSTD_maxShortOffset_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_totalHistorySize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ZSTD_wrappedPtrDiff`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_totalHistorySize_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_totalHistorySize.params.map (·.ty)
  retTy := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_totalHistorySize.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_totalHistorySize.retTy rv⌝

theorem ZSTD_totalHistorySize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ZSTD_totalHistorySize" ++ prog.globalEnv).lookup "ZSTD_wrappedPtrDiff" = none)
    (hce0 : enumConst? prog.tags "ZSTD_wrappedPtrDiff" = none)
    (hcp0 : prog.fnProtos "ZSTD_wrappedPtrDiff" = some ((PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.const_ (.int .u8)))] false (.typedef "ptrdiff_t" (.int .i64)) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.const_ (.int .u8)))] false (.typedef "ptrdiff_t" (.int .i64)) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.const_ (.int .u8)))] false (.typedef "ptrdiff_t" (.int .i64)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ZSTD_wrappedPtrDiff" (PCMFnSpec.handed [(.ptr (.const_ (.int .u8))), (.ptr (.const_ (.int .u8)))] false (.typedef "ptrdiff_t" (.int .i64)) P0)) :
    PCMBodyValid prog cfg ext n "ZSTD_totalHistorySize" Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_totalHistorySize (ZSTD_totalHistorySize_inferred_spec prog.tags P0) := by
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

end Zstd.Proof.Inferred2.ZstdDecompressBlock
