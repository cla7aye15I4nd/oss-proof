import Brotli.Code.c.enc.«brotli_bit_stream.c»
import SepLogic.PCM.AutoSegment

/-!
# `c/enc/brotli_bit_stream.c`: bodies proved under an inferred footprint

`BrotliWriteBitsPrepareStorage`, `InitBlockTypeCodeCalculator`, `InitHuffmanTree`,
`JumpToByteBoundary`, `NextBlockTypeCode`, `SortHuffmanTree`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Brotli/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Brotli.Proof.Inferred.BrotliBitStream

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliWriteBitsPrepareStorage`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliWriteBitsPrepareStorage_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BrotliBitStream.sourceTU_fn_BrotliWriteBitsPrepareStorage.params.map (·.ty)
  retTy := Brotli.BrotliBitStream.sourceTU_fn_BrotliWriteBitsPrepareStorage.retTy
  ghost := BitVec 64 × BlockId × Nat × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit ∧ g.2.2.2.1.perm = .rw ∧ (((↑g.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 8 < g.2.2.2.2.length)⌝ ∗
    BlockInfo g.2.1 g.2.2.2.1 ∗
    BytesAt g.2.1 g.2.2.1 Frac.full g.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BrotliBitStream.sourceTU_fn_BrotliWriteBitsPrepareStorage.retTy rv⌝

theorem BrotliWriteBitsPrepareStorage_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BrotliWriteBitsPrepareStorage" Brotli.BrotliBitStream.sourceTU_fn_BrotliWriteBitsPrepareStorage (BrotliWriteBitsPrepareStorage_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `InitBlockTypeCodeCalculator`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def InitBlockTypeCodeCalculator_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BrotliBitStream.sourceTU_fn_InitBlockTypeCodeCalculator.params.map (·.ty)
  retTy := Brotli.BrotliBitStream.sourceTU_fn_InitBlockTypeCodeCalculator.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BrotliBitStream.sourceTU_fn_InitBlockTypeCodeCalculator.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "size_t" (.int .u64))

theorem InitBlockTypeCodeCalculator_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BlockTypeCodeCalculator") "last_type" = some (0, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BlockTypeCodeCalculator") "second_last_type" = some (8, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "InitBlockTypeCodeCalculator" Brotli.BrotliBitStream.sourceTU_fn_InitBlockTypeCodeCalculator (InitBlockTypeCodeCalculator_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `InitHuffmanTree`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def InitHuffmanTree_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BrotliBitStream.sourceTU_fn_InitHuffmanTree.params.map (·.ty)
  retTy := Brotli.BrotliBitStream.sourceTU_fn_InitHuffmanTree.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 16 × BitVec 16
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .int .i16 g.2.2.2.1, .int .i16 g.2.2.2.2] ∧ g.2.1 + 6 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.typedef "int16_t" (.typedef "__int16_t" (.int .i16))) ∗
    PointsToAny tags g.1 (g.2.1 + 6) (.typedef "int16_t" (.typedef "__int16_t" (.int .i16)))
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BrotliBitStream.sourceTU_fn_InitHuffmanTree.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.typedef "int16_t" (.typedef "__int16_t" (.int .i16))) ∗
    PointsToAny tags g.1 (g.2.1 + 6) (.typedef "int16_t" (.typedef "__int16_t" (.int .i16)))

theorem InitHuffmanTree_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "HuffmanTree") "total_count_" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "HuffmanTree") "index_left_" = some (4, (.typedef "int16_t" (.typedef "__int16_t" (.int .i16)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "HuffmanTree") "index_right_or_value_" = some (6, (.typedef "int16_t" (.typedef "__int16_t" (.int .i16))))) :
    PCMBodyValid prog cfg ext n "InitHuffmanTree" Brotli.BrotliBitStream.sourceTU_fn_InitHuffmanTree (InitHuffmanTree_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `JumpToByteBoundary`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def JumpToByteBoundary_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BrotliBitStream.sourceTU_fn_JumpToByteBoundary.params.map (·.ty)
  retTy := Brotli.BrotliBitStream.sourceTU_fn_JumpToByteBoundary.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × BlockMeta × List UInt8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1.perm = .rw ∧ (((↑(((↑(((↑((↑g.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) +               (↑((↑7 : Int) % (↑18446744073709551616 : Int)).toNat : Int)) %              (↑18446744073709551616 : Int)).toNat :           Int) %          (↑18446744073709551616 : Int)).toNat &&&        ((↑(~~~BitVec.ofInt 32 (↑7 : Int)).toNat : Int) % (↑18446744073709551616 : Int)).toNat) :      Int) %     (↑18446744073709551616 : Int)).toNat /   8 <  g.2.2.2.2.2.2.length)⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    BlockInfo g.2.2.1 g.2.2.2.2.2.1 ∗
    BytesAt g.2.2.1 g.2.2.2.1 Frac.full g.2.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BrotliBitStream.sourceTU_fn_JumpToByteBoundary.retTy rv⌝

theorem JumpToByteBoundary_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "JumpToByteBoundary" Brotli.BrotliBitStream.sourceTU_fn_JumpToByteBoundary (JumpToByteBoundary_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, bi0, bs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `NextBlockTypeCode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def NextBlockTypeCode_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BrotliBitStream.sourceTU_fn_NextBlockTypeCode.params.map (·.ty)
  retTy := Brotli.BrotliBitStream.sourceTU_fn_NextBlockTypeCode.retTy
  ghost := BlockId × Nat × BitVec 8 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u8 g.2.2.1] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BrotliBitStream.sourceTU_fn_NextBlockTypeCode.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64))

theorem NextBlockTypeCode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BlockTypeCodeCalculator") "last_type" = some (0, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BlockTypeCodeCalculator") "second_last_type" = some (8, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "NextBlockTypeCode" Brotli.BrotliBitStream.sourceTU_fn_NextBlockTypeCode (NextBlockTypeCode_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SortHuffmanTree`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SortHuffmanTree_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BrotliBitStream.sourceTU_fn_SortHuffmanTree.params.map (·.ty)
  retTy := Brotli.BrotliBitStream.sourceTU_fn_SortHuffmanTree.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BrotliBitStream.sourceTU_fn_SortHuffmanTree.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2.2)

theorem SortHuffmanTree_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "HuffmanTree") "total_count_" = some (0, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "SortHuffmanTree" Brotli.BrotliBitStream.sourceTU_fn_SortHuffmanTree (SortHuffmanTree_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Brotli.Proof.Inferred.BrotliBitStream
