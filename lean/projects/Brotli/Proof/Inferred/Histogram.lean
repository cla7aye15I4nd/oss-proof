import Brotli.Code.c.enc.«histogram.c»
import SepLogic.PCM.AutoSegment

/-!
# `c/enc/histogram.c`: bodies proved under an inferred footprint

`BlockSplitIteratorNext`, `InitBlockSplitIterator`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Brotli/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Brotli.Proof.Inferred.Histogram

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BlockSplitIteratorNext`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
An array the body indexes with a value is owned as a whole, from the pointer on: `BytesAt`
(with the `BlockInfo` of its block) for byte elements, `ArrayAt` for wider ones; its length is
the length of its contents.
The pure part ends with the 2 conditions under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without them, and a caller has to establish them.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BlockSplitIteratorNext_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Histogram.sourceTU_fn_BlockSplitIteratorNext.params.map (·.ty)
  retTy := Brotli.Histogram.sourceTU_fn_BlockSplitIteratorNext.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BlockMeta × List UInt8 × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ ((((↑((↑g.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) + (↑1 : Int)) %    (↑18446744073709551616 : Int)).toNat <  g.2.2.2.2.2.2.2.2.2.2.2.2.1.length) ∧ ((((↑((↑g.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) + (↑1 : Int)) %     (↑18446744073709551616 : Int)).toNat <   g.2.2.2.2.2.2.2.2.2.2.2.2.1.length →  (((↑((↑g.2.2.2.2.2.2.2.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) + (↑1 : Int)) %     (↑18446744073709551616 : Int)).toNat <   g.2.2.2.2.2.2.2.2.2.2.2.2.2.length)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "BlockSplit" (.structTy "BlockSplit")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsToRW tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "size_t" (.int .u64)) ∗
    PointsToRW tags g.1 (g.2.1 + 24) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    BlockInfo g.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    BytesAt g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.1 (.int .u32) g.2.2.2.2.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Histogram.sourceTU_fn_BlockSplitIteratorNext.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.2.2.2.2.1 (.ptr (.const_ (.typedef "BlockSplit" (.structTy "BlockSplit")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "size_t" (.int .u64)) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.2.2.2.2.1 (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int))) ∗
    BlockInfo g.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    BytesAt g.2.2.2.2.1 g.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.1 ∗
    ArrayAt tags g.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.1 (.int .u32) g.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem BlockSplitIteratorNext_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BlockSplitIterator") "length_" = some (24, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BlockSplitIterator") "idx_" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "BlockSplitIterator") "type_" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "BlockSplitIterator") "split_" = some (0, (.ptr (.const_ (.typedef "BlockSplit" (.structTy "BlockSplit"))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "BlockSplit") "types" = some (16, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl5 : fieldLayout? prog.tags (.structTy "BlockSplit") "lengths" = some (24, (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "BlockSplitIteratorNext" Brotli.Histogram.sourceTU_fn_BlockSplitIteratorNext (BlockSplitIteratorNext_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, q, v1, v0, bi0, bs0, vs1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hreq0 _hreq1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `InitBlockSplitIterator`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def InitBlockSplitIterator_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Histogram.sourceTU_fn_InitBlockSplitIterator.params.map (·.ty)
  retTy := Brotli.Histogram.sourceTU_fn_InitBlockSplitIterator.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.const_ (.typedef "BlockSplit" (.structTy "BlockSplit")))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "size_t" (.int .u64)) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Histogram.sourceTU_fn_InitBlockSplitIterator.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.const_ (.typedef "BlockSplit" (.structTy "BlockSplit")))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "size_t" (.int .u64)) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.2.2.1 (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2)

theorem InitBlockSplitIterator_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BlockSplitIterator") "split_" = some (0, (.ptr (.const_ (.typedef "BlockSplit" (.structTy "BlockSplit"))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BlockSplitIterator") "idx_" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "BlockSplitIterator") "type_" = some (16, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "BlockSplitIterator") "length_" = some (24, (.typedef "size_t" (.int .u64))))
    (hfl4 : fieldLayout? prog.tags (.structTy "BlockSplit") "lengths" = some (24, (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "InitBlockSplitIterator" Brotli.Histogram.sourceTU_fn_InitBlockSplitIterator (InitBlockSplitIterator_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v5⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Brotli.Proof.Inferred.Histogram
