import Zstd.Code.lib.compress.«zstd_compress_superblock.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/compress/zstd_compress_superblock.c`: bodies proved under an inferred footprint

`ZSTD_needSequenceEntropyTables`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred.ZstdCompressSuperblock

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_needSequenceEntropyTables`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_needSequenceEntropyTables_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompressSuperblock.sourceTU_fn_ZSTD_needSequenceEntropyTables.params.map (·.ty)
  retTy := Zstd.ZstdCompressSuperblock.sourceTU_fn_ZSTD_needSequenceEntropyTables.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "SymbolEncodingType_e" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "SymbolEncodingType_e" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "SymbolEncodingType_e" (.int .u32)) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompressSuperblock.sourceTU_fn_ZSTD_needSequenceEntropyTables.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "SymbolEncodingType_e" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "SymbolEncodingType_e" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "SymbolEncodingType_e" (.int .u32)) (.int .u32 g.2.2.2.2.2)

theorem ZSTD_needSequenceEntropyTables_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("llType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("ofType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("mlType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("fseTablesBuffer", (.array (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (some 133))), ("fseTablesSize", (.typedef "size_t" (.int .u64))), ("lastCountSize", (.typedef "size_t" (.int .u64)))]) "llType" = some (0, (.typedef "SymbolEncodingType_e" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("llType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("ofType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("mlType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("fseTablesBuffer", (.array (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (some 133))), ("fseTablesSize", (.typedef "size_t" (.int .u64))), ("lastCountSize", (.typedef "size_t" (.int .u64)))]) "mlType" = some (8, (.typedef "SymbolEncodingType_e" (.int .u32))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("llType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("ofType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("mlType", (.typedef "SymbolEncodingType_e" (.int .u32))), ("fseTablesBuffer", (.array (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (some 133))), ("fseTablesSize", (.typedef "size_t" (.int .u64))), ("lastCountSize", (.typedef "size_t" (.int .u64)))]) "ofType" = some (4, (.typedef "SymbolEncodingType_e" (.int .u32))))
    (hen0 : enumConst? prog.tags "set_compressed" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_needSequenceEntropyTables" ++ prog.globalEnv).lookup "set_compressed" = none)
    (hen1 : enumConst? prog.tags "set_rle" = some 1)
    (hgl1 : (prog.fnStatics "ZSTD_needSequenceEntropyTables" ++ prog.globalEnv).lookup "set_rle" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_needSequenceEntropyTables" Zstd.ZstdCompressSuperblock.sourceTU_fn_ZSTD_needSequenceEntropyTables (ZSTD_needSequenceEntropyTables_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v2, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Zstd.Proof.Inferred.ZstdCompressSuperblock
