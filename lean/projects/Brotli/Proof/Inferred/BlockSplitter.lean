import Brotli.Code.c.enc.«block_splitter.c»
import SepLogic.PCM.AutoSegment

/-!
# `c/enc/block_splitter.c`: bodies proved under an inferred footprint

`BrotliInitBlockSplit`, `MyRand`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Brotli/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Brotli.Proof.Inferred.BlockSplitter

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliInitBlockSplit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BrotliInitBlockSplit_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BlockSplitter.sourceTU_fn_BrotliInitBlockSplit.params.map (·.ty)
  retTy := Brotli.BlockSplitter.sourceTU_fn_BrotliInitBlockSplit.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 40 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 16) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) ∗
    PointsToAny tags g.1 (g.2 + 24) (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) ∗
    PointsToAny tags g.1 (g.2 + 32) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 40) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BlockSplitter.sourceTU_fn_BrotliInitBlockSplit.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 16) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) ∗
    PointsToAny tags g.1 (g.2 + 24) (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) ∗
    PointsToAny tags g.1 (g.2 + 32) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 40) (.typedef "size_t" (.int .u64))

theorem BrotliInitBlockSplit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BlockSplit") "num_types" = some (0, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BlockSplit") "num_blocks" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "BlockSplit") "types" = some (16, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "BlockSplit") "lengths" = some (24, (.ptr (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "BlockSplit") "types_alloc_size" = some (32, (.typedef "size_t" (.int .u64))))
    (hfl5 : fieldLayout? prog.tags (.structTy "BlockSplit") "lengths_alloc_size" = some (40, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "BrotliInitBlockSplit" Brotli.BlockSplitter.sourceTU_fn_BrotliInitBlockSplit (BrotliInitBlockSplit_inferred_spec prog.tags) := by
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

/-- `MyRand`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def MyRand_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.BlockSplitter.sourceTU_fn_MyRand.params.map (·.ty)
  retTy := Brotli.BlockSplitter.sourceTU_fn_MyRand.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.BlockSplitter.sourceTU_fn_MyRand.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))

theorem MyRand_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "MyRand" Brotli.BlockSplitter.sourceTU_fn_MyRand (MyRand_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Brotli.Proof.Inferred.BlockSplitter
