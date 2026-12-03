import Zstd.Code.lib.decompress.«zstd_decompress_block.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/decompress/zstd_decompress_block.c`: bodies proved under an inferred footprint

`ZSTD_blockSizeMax`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred.ZstdDecompressBlock

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_blockSizeMax`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_blockSizeMax_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_blockSizeMax.params.map (·.ty)
  retTy := Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_blockSizeMax.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 30176 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 29944) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 30176) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_blockSizeMax.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 29944) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 30176) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)

theorem ZSTD_blockSizeMax_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_DCtx_s") "isFrameDecompression" = some (30176, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ZSTD_DCtx_s") "fParams" = some (29928, (.typedef "ZSTD_FrameHeader" (.anonStruct [("frameContentSize", (.typedef "unsigned long long" (.int .u64))), ("windowSize", (.typedef "unsigned long long" (.int .u64))), ("blockSizeMax", (.int .u32)), ("frameType", (.typedef "ZSTD_FrameType_e" (.int .u32))), ("headerSize", (.int .u32)), ("dictID", (.int .u32)), ("checksumFlag", (.int .u32)), ("_reserved1", (.int .u32)), ("_reserved2", (.int .u32))]))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("frameContentSize", (.typedef "unsigned long long" (.int .u64))), ("windowSize", (.typedef "unsigned long long" (.int .u64))), ("blockSizeMax", (.int .u32)), ("frameType", (.typedef "ZSTD_FrameType_e" (.int .u32))), ("headerSize", (.int .u32)), ("dictID", (.int .u32)), ("checksumFlag", (.int .u32)), ("_reserved1", (.int .u32)), ("_reserved2", (.int .u32))]) "blockSizeMax" = some (16, (.int .u32))) :
    PCMBodyValid prog cfg ext n "ZSTD_blockSizeMax" Zstd.ZstdDecompressBlock.sourceTU_fn_ZSTD_blockSizeMax (ZSTD_blockSizeMax_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Zstd.Proof.Inferred.ZstdDecompressBlock
