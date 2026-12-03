import Brotli.Code.c.enc.«brotli_bit_stream.c»
import Brotli.Proof.Inferred.BrotliBitStream
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `c/enc/brotli_bit_stream.c`: bodies that call functions

`BuildAndStoreBlockSwitchEntropyCodes`, `CleanupBlockEncoder`, `InitBlockEncoder`,
`StoreStaticCodeLengthCode`, `StoreStaticCommandHuffmanTree`, `StoreStaticDistanceHuffmanTree`.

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

namespace Brotli.Proof.Inferred2.BrotliBitStream

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BuildAndStoreBlockSwitchEntropyCodes`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BuildAndStoreBlockSplitCode`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BuildAndStoreBlockSwitchEntropyCodes_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BrotliBitStream.sourceTU_fn_BuildAndStoreBlockSwitchEntropyCodes.params.map (·.ty)
  retTy := Brotli.BrotliBitStream.sourceTU_fn_BuildAndStoreBlockSwitchEntropyCodes.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × Val × Val × BitVec 64 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2.2.2.2.2.2.2 [g.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1, Val.int IntKind.u64 g.2.2.2.2.2.2.2.2.2.1, Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)),  Val.ptr g.1 (Int64.ofInt (↑(g.2.1 + 40) : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int)),  Val.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.2.2.1 : Int))]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BrotliBitStream.sourceTU_fn_BuildAndStoreBlockSwitchEntropyCodes.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.2.2.1)

theorem BuildAndStoreBlockSwitchEntropyCodes_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BuildAndStoreBlockSwitchEntropyCodes" ++ prog.globalEnv).lookup "BuildAndStoreBlockSplitCode" = none)
    (hce0 : enumConst? prog.tags "BuildAndStoreBlockSplitCode" = none)
    (hcp0 : prog.fnProtos "BuildAndStoreBlockSplitCode" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.ptr (.typedef "HuffmanTree" (.structTy "HuffmanTree"))), (.ptr (.typedef "BlockSplitCode" (.structTy "BlockSplitCode"))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.ptr (.typedef "HuffmanTree" (.structTy "HuffmanTree"))), (.ptr (.typedef "BlockSplitCode" (.structTy "BlockSplitCode"))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.ptr (.typedef "HuffmanTree" (.structTy "HuffmanTree"))), (.ptr (.typedef "BlockSplitCode" (.structTy "BlockSplitCode"))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BuildAndStoreBlockSplitCode" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))), (.const_ (.typedef "size_t" (.int .u64))), (.const_ (.typedef "size_t" (.int .u64))), (.ptr (.typedef "HuffmanTree" (.structTy "HuffmanTree"))), (.ptr (.typedef "BlockSplitCode" (.structTy "BlockSplitCode"))), (.ptr (.typedef "size_t" (.int .u64))), (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "BlockEncoder") "block_types_" = some (16, (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BlockEncoder") "block_lengths_" = some (24, (.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "BlockEncoder") "num_blocks_" = some (32, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "BlockEncoder") "num_block_types_" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl4 : fieldLayout? prog.tags (.structTy "BlockEncoder") "block_split_code_" = some (40, (.typedef "BlockSplitCode" (.structTy "BlockSplitCode")))) :
    PCMBodyValid prog cfg ext n "BuildAndStoreBlockSwitchEntropyCodes" Brotli.BrotliBitStream.sourceTU_fn_BuildAndStoreBlockSwitchEntropyCodes (BuildAndStoreBlockSwitchEntropyCodes_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v3, v0, v1, v2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `CleanupBlockEncoder`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliFree`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def CleanupBlockEncoder_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BrotliBitStream.sourceTU_fn_CleanupBlockEncoder.params.map (·.ty)
  retTy := Brotli.BrotliBitStream.sourceTU_fn_CleanupBlockEncoder.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val × Val × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 944 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 936) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.1 ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 944) (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) g.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.1 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.1] ∗
    P0 g.2.2.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), g.2.2.2.2.2.1]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BrotliBitStream.sourceTU_fn_CleanupBlockEncoder.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 936) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 944) (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))

theorem CleanupBlockEncoder_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "CleanupBlockEncoder" ++ prog.globalEnv).lookup "BrotliFree" = none)
    (hce0 : enumConst? prog.tags "BrotliFree" = none)
    (hcp0 : prog.fnProtos "BrotliFree" = some ((PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).retTy, (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliFree" (PCMFnSpec.handed [(.ptr (.typedef "MemoryManager" (.structTy "MemoryManager"))), (.ptr .void)] false .void P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "BlockEncoder") "depths_" = some (936, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BlockEncoder") "bits_" = some (944, (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))))) :
    PCMBodyValid prog cfg ext n "CleanupBlockEncoder" Brotli.BrotliBitStream.sourceTU_fn_CleanupBlockEncoder (CleanupBlockEncoder_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0, v1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `InitBlockEncoder`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `InitBlockTypeCodeCalculator`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def InitBlockEncoder_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BrotliBitStream.sourceTU_fn_InitBlockEncoder.params.map (·.ty)
  retTy := Brotli.BrotliBitStream.sourceTU_fn_InitBlockEncoder.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.2.2.2.2.1] ∧ g.2.1 + 944 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 912) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 920) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 928) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 936) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) ∗
    PointsToAny tags g.1 (g.2.1 + 944) (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BrotliBitStream.sourceTU_fn_InitBlockEncoder.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 912) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 920) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 928) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 936) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) ∗
    PointsToAny tags g.1 (g.2.1 + 944) (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))) ∗
    PointsTo tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.2)

theorem InitBlockEncoder_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "InitBlockEncoder" ++ prog.globalEnv).lookup "InitBlockTypeCodeCalculator" = none)
    (hce0 : enumConst? prog.tags "InitBlockTypeCodeCalculator" = none)
    (hcp0 : prog.fnProtos "InitBlockTypeCodeCalculator" = some ((Brotli.Proof.Inferred.BrotliBitStream.InitBlockTypeCodeCalculator_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BrotliBitStream.InitBlockTypeCodeCalculator_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BrotliBitStream.InitBlockTypeCodeCalculator_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "InitBlockTypeCodeCalculator" (Brotli.Proof.Inferred.BrotliBitStream.InitBlockTypeCodeCalculator_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "BlockEncoder") "histogram_length_" = some (0, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BlockEncoder") "num_block_types_" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "BlockEncoder") "block_types_" = some (16, (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "BlockEncoder") "block_lengths_" = some (24, (.ptr (.const_ (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "BlockEncoder") "num_blocks_" = some (32, (.typedef "size_t" (.int .u64))))
    (hfl5 : fieldLayout? prog.tags (.structTy "BlockEncoder") "block_split_code_" = some (40, (.typedef "BlockSplitCode" (.structTy "BlockSplitCode"))))
    (hfl6 : fieldLayout? prog.tags (.structTy "BlockSplitCode") "type_code_calculator" = some (0, (.typedef "BlockTypeCodeCalculator" (.structTy "BlockTypeCodeCalculator"))))
    (hfl7 : fieldLayout? prog.tags (.structTy "BlockEncoder") "block_ix_" = some (912, (.typedef "size_t" (.int .u64))))
    (hfl8 : fieldLayout? prog.tags (.structTy "BlockEncoder") "block_len_" = some (920, (.typedef "size_t" (.int .u64))))
    (hfl9 : fieldLayout? prog.tags (.structTy "BlockEncoder") "entropy_ix_" = some (928, (.typedef "size_t" (.int .u64))))
    (hfl10 : fieldLayout? prog.tags (.structTy "BlockEncoder") "depths_" = some (936, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl11 : fieldLayout? prog.tags (.structTy "BlockEncoder") "bits_" = some (944, (.ptr (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))))) :
    PCMBodyValid prog cfg ext n "InitBlockEncoder" Brotli.BrotliBitStream.sourceTU_fn_InitBlockEncoder (InitBlockEncoder_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3, b4, o4, _x5, q, v12⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 _
  subst _ha0
  subst _ha3
  subst _ha4
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreStaticCodeLengthCode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliWriteBits`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreStaticCodeLengthCode_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BrotliBitStream.sourceTU_fn_StoreStaticCodeLengthCode.params.map (·.ty)
  retTy := Brotli.BrotliBitStream.sourceTU_fn_StoreStaticCodeLengthCode.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 40).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 40).toNat : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits     (if IntKind.u64.signed = true then      (if (BinOp.shl == BinOp.shl) = true then        BitVec.ofInt IntKind.u64.bits          (if IntKind.u64.signed = true then           (BitVec.ofInt IntKind.u64.bits             (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 255).toInt             else (↑(BitVec.ofInt IntKind.u32.bits 255).toNat : Int))).toInt          else           (↑(BitVec.ofInt IntKind.u64.bits               (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 255).toInt               else (↑(BitVec.ofInt IntKind.u32.bits 255).toNat : Int))).toNat :            Int)) <<<         (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int)).toNat       else        BitVec.ofInt IntKind.u64.bits          (if IntKind.u64.signed = true then           (BitVec.ofInt IntKind.u64.bits             (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 255).toInt             else (↑(BitVec.ofInt IntKind.u32.bits 255).toNat : Int))).toInt          else           (↑(BitVec.ofInt IntKind.u64.bits               (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 255).toInt               else (↑(BitVec.ofInt IntKind.u32.bits 255).toNat : Int))).toNat :            Int)) >>>         (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int)).toNat).toInt     else      (↑(if (BinOp.shl == BinOp.shl) = true then          BitVec.ofInt IntKind.u64.bits            (if IntKind.u64.signed = true then             (BitVec.ofInt IntKind.u64.bits               (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 255).toInt               else (↑(BitVec.ofInt IntKind.u32.bits 255).toNat : Int))).toInt            else             (↑(BitVec.ofInt IntKind.u64.bits                 (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 255).toInt                 else (↑(BitVec.ofInt IntKind.u32.bits 255).toNat : Int))).toNat :              Int)) <<<           (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int)).toNat         else          BitVec.ofInt IntKind.u64.bits            (if IntKind.u64.signed = true then             (BitVec.ofInt IntKind.u64.bits               (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 255).toInt               else (↑(BitVec.ofInt IntKind.u32.bits 255).toNat : Int))).toInt            else             (↑(BitVec.ofInt IntKind.u64.bits                 (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 255).toInt                 else (↑(BitVec.ofInt IntKind.u32.bits 255).toNat : Int))).toNat :              Int)) >>>           (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int)).toNat).toNat :       Int)) |||    BitVec.ofInt IntKind.u64.bits     (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 1431655764).toInt     else (↑(BitVec.ofInt IntKind.u32.bits 1431655764).toNat : Int))),  Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BrotliBitStream.sourceTU_fn_StoreStaticCodeLengthCode.retTy rv⌝

theorem StoreStaticCodeLengthCode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "StoreStaticCodeLengthCode" ++ prog.globalEnv).lookup "BrotliWriteBits" = none)
    (hce0 : enumConst? prog.tags "BrotliWriteBits" = none)
    (hcp0 : prog.fnProtos "BrotliWriteBits" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "size_t" (.int .u64)))), (.typedef "restrict" (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "size_t" (.int .u64)))), (.typedef "restrict" (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "size_t" (.int .u64)))), (.typedef "restrict" (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliWriteBits" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "size_t" (.int .u64)))), (.typedef "restrict" (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "StoreStaticCodeLengthCode" Brotli.BrotliBitStream.sourceTU_fn_StoreStaticCodeLengthCode (StoreStaticCodeLengthCode_inferred_spec prog.tags P0) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreStaticCommandHuffmanTree`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliWriteBits`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreStaticCommandHuffmanTree_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BrotliBitStream.sourceTU_fn_StoreStaticCommandHuffmanTree.params.map (·.ty)
  retTy := Brotli.BrotliBitStream.sourceTU_fn_StoreStaticCommandHuffmanTree.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.1 [ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 56).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 56).toNat : Int)),  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits     (if IntKind.u64.signed = true then      (if (BinOp.shl == BinOp.shl) = true then        BitVec.ofInt IntKind.u64.bits          (if IntKind.u64.signed = true then           (BitVec.ofInt IntKind.u64.bits             (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 9593412).toInt             else (↑(BitVec.ofInt IntKind.u32.bits 9593412).toNat : Int))).toInt          else           (↑(BitVec.ofInt IntKind.u64.bits               (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 9593412).toInt               else (↑(BitVec.ofInt IntKind.u32.bits 9593412).toNat : Int))).toNat :            Int)) <<<         (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int)).toNat       else        BitVec.ofInt IntKind.u64.bits          (if IntKind.u64.signed = true then           (BitVec.ofInt IntKind.u64.bits             (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 9593412).toInt             else (↑(BitVec.ofInt IntKind.u32.bits 9593412).toNat : Int))).toInt          else           (↑(BitVec.ofInt IntKind.u64.bits               (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 9593412).toInt               else (↑(BitVec.ofInt IntKind.u32.bits 9593412).toNat : Int))).toNat :            Int)) >>>         (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt          else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int)).toNat).toInt     else      (↑(if (BinOp.shl == BinOp.shl) = true then          BitVec.ofInt IntKind.u64.bits            (if IntKind.u64.signed = true then             (BitVec.ofInt IntKind.u64.bits               (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 9593412).toInt               else (↑(BitVec.ofInt IntKind.u32.bits 9593412).toNat : Int))).toInt            else             (↑(BitVec.ofInt IntKind.u64.bits                 (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 9593412).toInt                 else (↑(BitVec.ofInt IntKind.u32.bits 9593412).toNat : Int))).toNat :              Int)) <<<           (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int)).toNat         else          BitVec.ofInt IntKind.u64.bits            (if IntKind.u64.signed = true then             (BitVec.ofInt IntKind.u64.bits               (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 9593412).toInt               else (↑(BitVec.ofInt IntKind.u32.bits 9593412).toNat : Int))).toInt            else             (↑(BitVec.ofInt IntKind.u64.bits                 (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 9593412).toInt                 else (↑(BitVec.ofInt IntKind.u32.bits 9593412).toNat : Int))).toNat :              Int)) >>>           (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 32).toInt            else (↑(BitVec.ofInt IntKind.i32.bits 32).toNat : Int)).toNat).toNat :       Int)) |||    BitVec.ofInt IntKind.u64.bits     (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 372273155).toInt     else (↑(BitVec.ofInt IntKind.u32.bits 372273155).toNat : Int))),  Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))] ∗
    P0 g.2.2.2.2.2 [ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 3).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 3).toNat : Int)),  ofIntCast IntKind.u64   (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 0).toInt   else (↑(BitVec.ofInt IntKind.u32.bits 0).toNat : Int)),  Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BrotliBitStream.sourceTU_fn_StoreStaticCommandHuffmanTree.retTy rv⌝

theorem StoreStaticCommandHuffmanTree_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "StoreStaticCommandHuffmanTree" ++ prog.globalEnv).lookup "BrotliWriteBits" = none)
    (hce0 : enumConst? prog.tags "BrotliWriteBits" = none)
    (hcp0 : prog.fnProtos "BrotliWriteBits" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "size_t" (.int .u64)))), (.typedef "restrict" (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "size_t" (.int .u64)))), (.typedef "restrict" (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "size_t" (.int .u64)))), (.typedef "restrict" (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliWriteBits" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "size_t" (.int .u64)))), (.typedef "restrict" (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "StoreStaticCommandHuffmanTree" Brotli.BrotliBitStream.sourceTU_fn_StoreStaticCommandHuffmanTree (StoreStaticCommandHuffmanTree_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `StoreStaticDistanceHuffmanTree`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliWriteBits`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def StoreStaticDistanceHuffmanTree_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.BrotliBitStream.sourceTU_fn_StoreStaticDistanceHuffmanTree.params.map (·.ty)
  retTy := Brotli.BrotliBitStream.sourceTU_fn_StoreStaticDistanceHuffmanTree.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [ofIntCast IntKind.u64   (if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 28).toInt   else (↑(BitVec.ofInt IntKind.i32.bits 28).toNat : Int)),  ofIntCast IntKind.u64   (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits 57269251).toInt   else (↑(BitVec.ofInt IntKind.u32.bits 57269251).toNat : Int)),  Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.BrotliBitStream.sourceTU_fn_StoreStaticDistanceHuffmanTree.retTy rv⌝

theorem StoreStaticDistanceHuffmanTree_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "StoreStaticDistanceHuffmanTree" ++ prog.globalEnv).lookup "BrotliWriteBits" = none)
    (hce0 : enumConst? prog.tags "BrotliWriteBits" = none)
    (hcp0 : prog.fnProtos "BrotliWriteBits" = some ((PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "size_t" (.int .u64)))), (.typedef "restrict" (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false .void P0).retTy, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "size_t" (.int .u64)))), (.typedef "restrict" (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false .void P0).paramTys, (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "size_t" (.int .u64)))), (.typedef "restrict" (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false .void P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliWriteBits" (PCMFnSpec.handed [(.typedef "size_t" (.int .u64)), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.typedef "restrict" (.ptr (.typedef "size_t" (.int .u64)))), (.typedef "restrict" (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))] false .void P0)) :
    PCMBodyValid prog cfg ext n "StoreStaticDistanceHuffmanTree" Brotli.BrotliBitStream.sourceTU_fn_StoreStaticDistanceHuffmanTree (StoreStaticDistanceHuffmanTree_inferred_spec prog.tags P0) := by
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

end Brotli.Proof.Inferred2.BrotliBitStream
