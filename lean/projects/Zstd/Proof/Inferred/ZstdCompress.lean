import Zstd.Code.lib.compress.«zstd_compress.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/compress/zstd_compress.c`: bodies proved under an inferred footprint

`ZSTD_CCtx_get_bmi2`, `ZSTD_CDictIndicesAreTagged`, `ZSTD_CStreamInSize`,
`ZSTD_blockState_confirmRepcodesAndEntropyTables`, `ZSTD_comparePackedTags`, `ZSTD_cwksp_align`,
`ZSTD_cwksp_alloc_size`, `ZSTD_cwksp_assert_internal_consistency`, `ZSTD_cwksp_reserve_failed`,
`ZSTD_cwksp_slack_space_required`, `ZSTD_cycleLog`, `ZSTD_dedicatedDictSearch_isSupported`,
`ZSTD_defaultCLevel`, `ZSTD_finalizeOffBase`, `ZSTD_getCParamRowSize`,
`ZSTD_getDictID_fromCDict`, `ZSTD_getSeqStore`, `ZSTD_index_overlap_check`,
`ZSTD_isUpdateAuthorized`, `ZSTD_literalsCompressionIsDisabled`, `ZSTD_maxCLevel`,
`ZSTD_maxNbSeq`, `ZSTD_minCLevel`, `ZSTD_nextInputSizeHint`, `ZSTD_overrideCParams`,
`ZSTD_resolveBlockSplitterMode`, `ZSTD_resolveEnableLdm`, `ZSTD_resolveExternalRepcodeSearch`,
`ZSTD_resolveExternalSequenceValidation`, `ZSTD_resolveMaxBlockSize`,
`ZSTD_resolveRepcodeToRawOffset`, `ZSTD_rollingHash_rotate`, `ZSTD_rowMatchFinderSupported`,
`ZSTD_sequenceBound`, `ZSTD_shouldAttachDict`, `ZSTD_sizeof_mtctx`, `ZSTD_toFlushNow`,
`ZSTD_updateRep`, `ZSTD_validateSeqStore`, `ZSTD_writeTaggedIndex`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred.ZstdCompress

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_CCtx_get_bmi2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_CCtx_get_bmi2_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_get_bmi2.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_get_bmi2.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_get_bmi2.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem ZSTD_CCtx_get_bmi2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_CCtx_s") "bmi2" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ZSTD_CCtx_get_bmi2" Zstd.ZstdCompress.sourceTU_fn_ZSTD_CCtx_get_bmi2 (ZSTD_CCtx_get_bmi2_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_CDictIndicesAreTagged`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_CDictIndicesAreTagged_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CDictIndicesAreTagged.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CDictIndicesAreTagged.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_CDictIndicesAreTagged.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2)

theorem ZSTD_CDictIndicesAreTagged_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "strategy" = some (24, (.typedef "ZSTD_strategy" (.int .u32))))
    (hen0 : enumConst? prog.tags "ZSTD_fast" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_CDictIndicesAreTagged" ++ prog.globalEnv).lookup "ZSTD_fast" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dfast" = some 2)
    (hgl1 : (prog.fnStatics "ZSTD_CDictIndicesAreTagged" ++ prog.globalEnv).lookup "ZSTD_dfast" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_CDictIndicesAreTagged" Zstd.ZstdCompress.sourceTU_fn_ZSTD_CDictIndicesAreTagged (ZSTD_CDictIndicesAreTagged_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_CStreamInSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_CStreamInSize_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CStreamInSize.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_CStreamInSize.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_CStreamInSize.retTy rv⌝

theorem ZSTD_CStreamInSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_CStreamInSize" Zstd.ZstdCompress.sourceTU_fn_ZSTD_CStreamInSize (ZSTD_CStreamInSize_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_blockState_confirmRepcodesAndEntropyTables`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_blockState_confirmRepcodesAndEntropyTables_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_blockState_confirmRepcodesAndEntropyTables.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_blockState_confirmRepcodesAndEntropyTables.retTy
  ghost := BlockId × Nat × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.ptr (.typedef "ZSTD_compressedBlockState_t" (.anonStruct [("entropy", (.typedef "ZSTD_entropyCTables_t" (.anonStruct [("huf", (.typedef "ZSTD_hufCTables_t" (.anonStruct [("CTable", (.array (.typedef "HUF_CElt" (.typedef "size_t" (.int .u64))) (some 257))), ("repeatMode", (.typedef "HUF_repeat" (.int .u32)))]))), ("fse", (.typedef "ZSTD_fseCTables_t" (.anonStruct [("offcodeCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 193))), ("matchlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 363))), ("litlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 329))), ("offcode_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("matchlength_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("litlength_repeatMode", (.typedef "FSE_repeat" (.int .u32)))])))]))), ("rep", (.array (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 3)))]))) g.2.2.1 ∗
    PointsToRW tags g.1 (g.2.1 + 8) (.ptr (.typedef "ZSTD_compressedBlockState_t" (.anonStruct [("entropy", (.typedef "ZSTD_entropyCTables_t" (.anonStruct [("huf", (.typedef "ZSTD_hufCTables_t" (.anonStruct [("CTable", (.array (.typedef "HUF_CElt" (.typedef "size_t" (.int .u64))) (some 257))), ("repeatMode", (.typedef "HUF_repeat" (.int .u32)))]))), ("fse", (.typedef "ZSTD_fseCTables_t" (.anonStruct [("offcodeCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 193))), ("matchlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 363))), ("litlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 329))), ("offcode_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("matchlength_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("litlength_repeatMode", (.typedef "FSE_repeat" (.int .u32)))])))]))), ("rep", (.array (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 3)))]))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_blockState_confirmRepcodesAndEntropyTables.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.ptr (.typedef "ZSTD_compressedBlockState_t" (.anonStruct [("entropy", (.typedef "ZSTD_entropyCTables_t" (.anonStruct [("huf", (.typedef "ZSTD_hufCTables_t" (.anonStruct [("CTable", (.array (.typedef "HUF_CElt" (.typedef "size_t" (.int .u64))) (some 257))), ("repeatMode", (.typedef "HUF_repeat" (.int .u32)))]))), ("fse", (.typedef "ZSTD_fseCTables_t" (.anonStruct [("offcodeCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 193))), ("matchlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 363))), ("litlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 329))), ("offcode_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("matchlength_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("litlength_repeatMode", (.typedef "FSE_repeat" (.int .u32)))])))]))), ("rep", (.array (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 3)))]))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.ptr (.typedef "ZSTD_compressedBlockState_t" (.anonStruct [("entropy", (.typedef "ZSTD_entropyCTables_t" (.anonStruct [("huf", (.typedef "ZSTD_hufCTables_t" (.anonStruct [("CTable", (.array (.typedef "HUF_CElt" (.typedef "size_t" (.int .u64))) (some 257))), ("repeatMode", (.typedef "HUF_repeat" (.int .u32)))]))), ("fse", (.typedef "ZSTD_fseCTables_t" (.anonStruct [("offcodeCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 193))), ("matchlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 363))), ("litlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 329))), ("offcode_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("matchlength_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("litlength_repeatMode", (.typedef "FSE_repeat" (.int .u32)))])))]))), ("rep", (.array (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 3)))])))

theorem ZSTD_blockState_confirmRepcodesAndEntropyTables_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("prevCBlock", (.ptr (.typedef "ZSTD_compressedBlockState_t" (.anonStruct [("entropy", (.typedef "ZSTD_entropyCTables_t" (.anonStruct [("huf", (.typedef "ZSTD_hufCTables_t" (.anonStruct [("CTable", (.array (.typedef "HUF_CElt" (.typedef "size_t" (.int .u64))) (some 257))), ("repeatMode", (.typedef "HUF_repeat" (.int .u32)))]))), ("fse", (.typedef "ZSTD_fseCTables_t" (.anonStruct [("offcodeCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 193))), ("matchlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 363))), ("litlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 329))), ("offcode_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("matchlength_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("litlength_repeatMode", (.typedef "FSE_repeat" (.int .u32)))])))]))), ("rep", (.array (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 3)))])))), ("nextCBlock", (.ptr (.typedef "ZSTD_compressedBlockState_t" (.anonStruct [("entropy", (.typedef "ZSTD_entropyCTables_t" (.anonStruct [("huf", (.typedef "ZSTD_hufCTables_t" (.anonStruct [("CTable", (.array (.typedef "HUF_CElt" (.typedef "size_t" (.int .u64))) (some 257))), ("repeatMode", (.typedef "HUF_repeat" (.int .u32)))]))), ("fse", (.typedef "ZSTD_fseCTables_t" (.anonStruct [("offcodeCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 193))), ("matchlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 363))), ("litlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 329))), ("offcode_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("matchlength_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("litlength_repeatMode", (.typedef "FSE_repeat" (.int .u32)))])))]))), ("rep", (.array (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 3)))])))), ("matchState", (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t")))]) "prevCBlock" = some (0, (.ptr (.typedef "ZSTD_compressedBlockState_t" (.anonStruct [("entropy", (.typedef "ZSTD_entropyCTables_t" (.anonStruct [("huf", (.typedef "ZSTD_hufCTables_t" (.anonStruct [("CTable", (.array (.typedef "HUF_CElt" (.typedef "size_t" (.int .u64))) (some 257))), ("repeatMode", (.typedef "HUF_repeat" (.int .u32)))]))), ("fse", (.typedef "ZSTD_fseCTables_t" (.anonStruct [("offcodeCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 193))), ("matchlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 363))), ("litlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 329))), ("offcode_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("matchlength_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("litlength_repeatMode", (.typedef "FSE_repeat" (.int .u32)))])))]))), ("rep", (.array (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 3)))])))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("prevCBlock", (.ptr (.typedef "ZSTD_compressedBlockState_t" (.anonStruct [("entropy", (.typedef "ZSTD_entropyCTables_t" (.anonStruct [("huf", (.typedef "ZSTD_hufCTables_t" (.anonStruct [("CTable", (.array (.typedef "HUF_CElt" (.typedef "size_t" (.int .u64))) (some 257))), ("repeatMode", (.typedef "HUF_repeat" (.int .u32)))]))), ("fse", (.typedef "ZSTD_fseCTables_t" (.anonStruct [("offcodeCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 193))), ("matchlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 363))), ("litlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 329))), ("offcode_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("matchlength_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("litlength_repeatMode", (.typedef "FSE_repeat" (.int .u32)))])))]))), ("rep", (.array (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 3)))])))), ("nextCBlock", (.ptr (.typedef "ZSTD_compressedBlockState_t" (.anonStruct [("entropy", (.typedef "ZSTD_entropyCTables_t" (.anonStruct [("huf", (.typedef "ZSTD_hufCTables_t" (.anonStruct [("CTable", (.array (.typedef "HUF_CElt" (.typedef "size_t" (.int .u64))) (some 257))), ("repeatMode", (.typedef "HUF_repeat" (.int .u32)))]))), ("fse", (.typedef "ZSTD_fseCTables_t" (.anonStruct [("offcodeCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 193))), ("matchlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 363))), ("litlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 329))), ("offcode_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("matchlength_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("litlength_repeatMode", (.typedef "FSE_repeat" (.int .u32)))])))]))), ("rep", (.array (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 3)))])))), ("matchState", (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t")))]) "nextCBlock" = some (8, (.ptr (.typedef "ZSTD_compressedBlockState_t" (.anonStruct [("entropy", (.typedef "ZSTD_entropyCTables_t" (.anonStruct [("huf", (.typedef "ZSTD_hufCTables_t" (.anonStruct [("CTable", (.array (.typedef "HUF_CElt" (.typedef "size_t" (.int .u64))) (some 257))), ("repeatMode", (.typedef "HUF_repeat" (.int .u32)))]))), ("fse", (.typedef "ZSTD_fseCTables_t" (.anonStruct [("offcodeCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 193))), ("matchlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 363))), ("litlengthCTable", (.array (.typedef "FSE_CTable" (.int .u32)) (some 329))), ("offcode_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("matchlength_repeatMode", (.typedef "FSE_repeat" (.int .u32))), ("litlength_repeatMode", (.typedef "FSE_repeat" (.int .u32)))])))]))), ("rep", (.array (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (some 3)))]))))) :
    PCMBodyValid prog cfg ext n "ZSTD_blockState_confirmRepcodesAndEntropyTables" Zstd.ZstdCompress.sourceTU_fn_ZSTD_blockState_confirmRepcodesAndEntropyTables (ZSTD_blockState_confirmRepcodesAndEntropyTables_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_comparePackedTags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_comparePackedTags_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_comparePackedTags.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_comparePackedTags.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_comparePackedTags.retTy rv⌝

theorem ZSTD_comparePackedTags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_comparePackedTags" Zstd.ZstdCompress.sourceTU_fn_ZSTD_comparePackedTags (ZSTD_comparePackedTags_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_cwksp_align`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_cwksp_align_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_align.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_align.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_align.retTy rv⌝

theorem ZSTD_cwksp_align_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_cwksp_align" Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_align (ZSTD_cwksp_align_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_cwksp_alloc_size`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_cwksp_alloc_size_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_alloc_size.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_alloc_size.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_alloc_size.retTy rv⌝

theorem ZSTD_cwksp_alloc_size_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_cwksp_alloc_size" Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_alloc_size (ZSTD_cwksp_alloc_size_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_cwksp_assert_internal_consistency`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_cwksp_assert_internal_consistency_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_assert_internal_consistency.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_assert_internal_consistency.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_assert_internal_consistency.retTy rv⌝

theorem ZSTD_cwksp_assert_internal_consistency_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_cwksp_assert_internal_consistency" Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_assert_internal_consistency (ZSTD_cwksp_assert_internal_consistency_inferred_spec prog.tags) := by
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

/-- `ZSTD_cwksp_reserve_failed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_cwksp_reserve_failed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_reserve_failed.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_reserve_failed.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_reserve_failed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (.int .u8 g.2.2.2)

theorem ZSTD_cwksp_reserve_failed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("workspace", (.ptr .void)), ("workspaceEnd", (.ptr .void)), ("objectEnd", (.ptr .void)), ("tableEnd", (.ptr .void)), ("tableValidEnd", (.ptr .void)), ("allocStart", (.ptr .void)), ("initOnceStart", (.ptr .void)), ("allocFailed", (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), ("workspaceOversizedDuration", (.int .i32)), ("phase", (.typedef "ZSTD_cwksp_alloc_phase_e" (.int .u32))), ("isStatic", (.typedef "ZSTD_cwksp_static_alloc_e" (.int .u32)))]) "allocFailed" = some (56, (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))) :
    PCMBodyValid prog cfg ext n "ZSTD_cwksp_reserve_failed" Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_reserve_failed (ZSTD_cwksp_reserve_failed_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_cwksp_slack_space_required`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_cwksp_slack_space_required_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_slack_space_required.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_slack_space_required.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_slack_space_required.retTy rv⌝

theorem ZSTD_cwksp_slack_space_required_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_cwksp_slack_space_required" Zstd.ZstdCompress.sourceTU_fn_ZSTD_cwksp_slack_space_required (ZSTD_cwksp_slack_space_required_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_cycleLog`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_cycleLog_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cycleLog.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_cycleLog.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_cycleLog.retTy rv⌝

theorem ZSTD_cycleLog_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "ZSTD_btlazy2" = some 6)
    (hgl0 : (prog.fnStatics "ZSTD_cycleLog" ++ prog.globalEnv).lookup "ZSTD_btlazy2" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_cycleLog" Zstd.ZstdCompress.sourceTU_fn_ZSTD_cycleLog (ZSTD_cycleLog_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_dedicatedDictSearch_isSupported`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_dedicatedDictSearch_isSupported_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_dedicatedDictSearch_isSupported.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_dedicatedDictSearch_isSupported.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_dedicatedDictSearch_isSupported.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2.2.2)

theorem ZSTD_dedicatedDictSearch_isSupported_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "strategy" = some (24, (.typedef "ZSTD_strategy" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "hashLog" = some (8, (.int .u32)))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "chainLog" = some (4, (.int .u32)))
    (hen0 : enumConst? prog.tags "ZSTD_greedy" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_dedicatedDictSearch_isSupported" ++ prog.globalEnv).lookup "ZSTD_greedy" = none)
    (hen1 : enumConst? prog.tags "ZSTD_lazy2" = some 5)
    (hgl1 : (prog.fnStatics "ZSTD_dedicatedDictSearch_isSupported" ++ prog.globalEnv).lookup "ZSTD_lazy2" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_dedicatedDictSearch_isSupported" Zstd.ZstdCompress.sourceTU_fn_ZSTD_dedicatedDictSearch_isSupported (ZSTD_dedicatedDictSearch_isSupported_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v2, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_defaultCLevel`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_defaultCLevel_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_defaultCLevel.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_defaultCLevel.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_defaultCLevel.retTy rv⌝

theorem ZSTD_defaultCLevel_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_defaultCLevel" Zstd.ZstdCompress.sourceTU_fn_ZSTD_defaultCLevel (ZSTD_defaultCLevel_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_finalizeOffBase`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_finalizeOffBase_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_finalizeOffBase.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_finalizeOffBase.retTy
  ghost := BitVec 32 × BlockId × Nat × BitVec 32 × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int)), .int .u32 g.2.2.2.1] ∧ g.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.1 (g.2.2.1 + 0) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 4) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 8) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_finalizeOffBase.retTy rv⌝ ∗
    PointsTo tags g.2.1 (g.2.2.1 + 0) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 4) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 8) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2)

theorem ZSTD_finalizeOffBase_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_finalizeOffBase" Zstd.ZstdCompress.sourceTU_fn_ZSTD_finalizeOffBase (ZSTD_finalizeOffBase_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, _x2, q, v2, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_getCParamRowSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_getCParamRowSize_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_getCParamRowSize.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_getCParamRowSize.retTy
  ghost := BitVec 64 × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2.1, .int .u32 g.2.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_getCParamRowSize.retTy rv⌝

theorem ZSTD_getCParamRowSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_getCParamRowSize" Zstd.ZstdCompress.sourceTU_fn_ZSTD_getCParamRowSize (ZSTD_getCParamRowSize_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_getDictID_fromCDict`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_getDictID_fromCDict_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_getDictID_fromCDict.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_getDictID_fromCDict.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 6064 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 6064) g.2.2.1 (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_getDictID_fromCDict.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 6064) g.2.2.1 (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2)

theorem ZSTD_getDictID_fromCDict_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_CDict_s") "dictID" = some (6064, (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "ZSTD_getDictID_fromCDict" Zstd.ZstdCompress.sourceTU_fn_ZSTD_getDictID_fromCDict (ZSTD_getDictID_fromCDict_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_getSeqStore`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_getSeqStore_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_getSeqStore.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_getSeqStore.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_getSeqStore.retTy rv⌝

theorem ZSTD_getSeqStore_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_CCtx_s") "seqStore" = some (976, (.typedef "SeqStore_t" (.anonStruct [("sequencesStart", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("sequences", (.ptr (.typedef "SeqDef" (.structTy "SeqDef_s")))), ("litStart", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("lit", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("llCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("mlCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("ofCode", (.ptr (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("maxNbSeq", (.typedef "size_t" (.int .u64))), ("maxNbLit", (.typedef "size_t" (.int .u64))), ("longLengthType", (.typedef "ZSTD_longLengthType_e" (.int .u32))), ("longLengthPos", (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))])))) :
    PCMBodyValid prog cfg ext n "ZSTD_getSeqStore" Zstd.ZstdCompress.sourceTU_fn_ZSTD_getSeqStore (ZSTD_getSeqStore_inferred_spec prog.tags) := by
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

/-- `ZSTD_index_overlap_check`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_index_overlap_check_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_index_overlap_check.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_index_overlap_check.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_index_overlap_check.retTy rv⌝

theorem ZSTD_index_overlap_check_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_index_overlap_check" Zstd.ZstdCompress.sourceTU_fn_ZSTD_index_overlap_check (ZSTD_index_overlap_check_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_isUpdateAuthorized`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_isUpdateAuthorized_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_isUpdateAuthorized.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_isUpdateAuthorized.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_isUpdateAuthorized.retTy rv⌝

theorem ZSTD_isUpdateAuthorized_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_isUpdateAuthorized" Zstd.ZstdCompress.sourceTU_fn_ZSTD_isUpdateAuthorized (ZSTD_isUpdateAuthorized_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_literalsCompressionIsDisabled`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_literalsCompressionIsDisabled_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_literalsCompressionIsDisabled.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_literalsCompressionIsDisabled.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 72 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 28) g.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.typedef "ZSTD_ParamSwitch_e" (.int .u32)) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_literalsCompressionIsDisabled.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 28) g.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 72) g.2.2.1 (.typedef "ZSTD_ParamSwitch_e" (.int .u32)) (.int .u32 g.2.2.2.2.2)

theorem ZSTD_literalsCompressionIsDisabled_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_CCtx_params_s") "literalCompressionMode" = some (72, (.typedef "ZSTD_ParamSwitch_e" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ZSTD_CCtx_params_s") "cParams" = some (4, (.typedef "ZSTD_compressionParameters" (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "strategy" = some (24, (.typedef "ZSTD_strategy" (.int .u32))))
    (hfl3 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "targetLength" = some (20, (.int .u32)))
    (hen0 : enumConst? prog.tags "ZSTD_fast" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_literalsCompressionIsDisabled" ++ prog.globalEnv).lookup "ZSTD_fast" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_literalsCompressionIsDisabled" Zstd.ZstdCompress.sourceTU_fn_ZSTD_literalsCompressionIsDisabled (ZSTD_literalsCompressionIsDisabled_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v2, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_maxCLevel`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_maxCLevel_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_maxCLevel.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_maxCLevel.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_maxCLevel.retTy rv⌝

theorem ZSTD_maxCLevel_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_maxCLevel" Zstd.ZstdCompress.sourceTU_fn_ZSTD_maxCLevel (ZSTD_maxCLevel_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_maxNbSeq`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_maxNbSeq_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_maxNbSeq.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_maxNbSeq.retTy
  ghost := BitVec 64 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u32 g.2.1, .int .i32 g.2.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_maxNbSeq.retTy rv⌝

theorem ZSTD_maxNbSeq_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_maxNbSeq" Zstd.ZstdCompress.sourceTU_fn_ZSTD_maxNbSeq (ZSTD_maxNbSeq_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_minCLevel`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_minCLevel_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_minCLevel.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_minCLevel.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_minCLevel.retTy rv⌝

theorem ZSTD_minCLevel_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_minCLevel" Zstd.ZstdCompress.sourceTU_fn_ZSTD_minCLevel (ZSTD_minCLevel_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_nextInputSizeHint`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_nextInputSizeHint_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_nextInputSizeHint.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_nextInputSizeHint.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 3672 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 364) g.2.2.1 (.typedef "ZSTD_bufferMode_e" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 776) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3592) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3600) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3672) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_nextInputSizeHint.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 364) g.2.2.1 (.typedef "ZSTD_bufferMode_e" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 776) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3592) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3600) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 3672) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2)

theorem ZSTD_nextInputSizeHint_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_CCtx_s") "appliedParams" = some (240, (.typedef "ZSTD_CCtx_params" (.structTy "ZSTD_CCtx_params_s"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ZSTD_CCtx_params_s") "inBufferMode" = some (124, (.typedef "ZSTD_bufferMode_e" (.int .u32))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ZSTD_CCtx_s") "blockSizeMax" = some (776, (.typedef "size_t" (.int .u64))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ZSTD_CCtx_s") "stableIn_notConsumed" = some (3672, (.typedef "size_t" (.int .u64))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ZSTD_CCtx_s") "inBuffTarget" = some (3600, (.typedef "size_t" (.int .u64))))
    (hfl5 : fieldLayout? prog.tags (.structTy "ZSTD_CCtx_s") "inBuffPos" = some (3592, (.typedef "size_t" (.int .u64))))
    (hen0 : enumConst? prog.tags "ZSTD_bm_stable" = some 1)
    (hgl0 : (prog.fnStatics "ZSTD_nextInputSizeHint" ++ prog.globalEnv).lookup "ZSTD_bm_stable" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_nextInputSizeHint" Zstd.ZstdCompress.sourceTU_fn_ZSTD_nextInputSizeHint (ZSTD_nextInputSizeHint_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v4, v3, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_overrideCParams`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_overrideCParams_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_overrideCParams.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_overrideCParams.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "ZSTD_strategy" (.int .u32)) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 12) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 20) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_overrideCParams.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 12) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 20) (.int .u32) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "ZSTD_strategy" (.int .u32)) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 12) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 20) g.2.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.2.2.2.2.2)

theorem ZSTD_overrideCParams_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "windowLog" = some (0, (.int .u32)))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "hashLog" = some (8, (.int .u32)))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "chainLog" = some (4, (.int .u32)))
    (hfl3 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "searchLog" = some (12, (.int .u32)))
    (hfl4 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "minMatch" = some (16, (.int .u32)))
    (hfl5 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "targetLength" = some (20, (.int .u32)))
    (hfl6 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "strategy" = some (24, (.typedef "ZSTD_strategy" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "ZSTD_overrideCParams" Zstd.ZstdCompress.sourceTU_fn_ZSTD_overrideCParams (ZSTD_overrideCParams_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v4, v2, v6, v8, v10, v12⟩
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

/-- `ZSTD_resolveBlockSplitterMode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_resolveBlockSplitterMode_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveBlockSplitterMode.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveBlockSplitterMode.retTy
  ghost := BitVec 32 × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.1 (g.2.2.1 + 0) g.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 24) g.2.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveBlockSplitterMode.retTy rv⌝ ∗
    PointsTo tags g.2.1 (g.2.2.1 + 0) g.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 24) g.2.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2.2.2)

theorem ZSTD_resolveBlockSplitterMode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "strategy" = some (24, (.typedef "ZSTD_strategy" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "windowLog" = some (0, (.int .u32)))
    (hen0 : enumConst? prog.tags "ZSTD_ps_auto" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_resolveBlockSplitterMode" ++ prog.globalEnv).lookup "ZSTD_ps_auto" = none)
    (hen1 : enumConst? prog.tags "ZSTD_btopt" = some 7)
    (hgl1 : (prog.fnStatics "ZSTD_resolveBlockSplitterMode" ++ prog.globalEnv).lookup "ZSTD_btopt" = none)
    (hen2 : enumConst? prog.tags "ZSTD_ps_disable" = some 2)
    (hgl2 : (prog.fnStatics "ZSTD_resolveBlockSplitterMode" ++ prog.globalEnv).lookup "ZSTD_ps_disable" = none)
    (hen3 : enumConst? prog.tags "ZSTD_ps_enable" = some 1)
    (hgl3 : (prog.fnStatics "ZSTD_resolveBlockSplitterMode" ++ prog.globalEnv).lookup "ZSTD_ps_enable" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_resolveBlockSplitterMode" Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveBlockSplitterMode (ZSTD_resolveBlockSplitterMode_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_resolveEnableLdm`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_resolveEnableLdm_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveEnableLdm.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveEnableLdm.retTy
  ghost := BitVec 32 × BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.1 (g.2.2.1 + 0) g.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 24) g.2.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveEnableLdm.retTy rv⌝ ∗
    PointsTo tags g.2.1 (g.2.2.1 + 0) g.2.2.2.1 (.int .u32) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 24) g.2.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2.2.2)

theorem ZSTD_resolveEnableLdm_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "strategy" = some (24, (.typedef "ZSTD_strategy" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "windowLog" = some (0, (.int .u32)))
    (hen0 : enumConst? prog.tags "ZSTD_ps_auto" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_resolveEnableLdm" ++ prog.globalEnv).lookup "ZSTD_ps_auto" = none)
    (hen1 : enumConst? prog.tags "ZSTD_btopt" = some 7)
    (hgl1 : (prog.fnStatics "ZSTD_resolveEnableLdm" ++ prog.globalEnv).lookup "ZSTD_btopt" = none)
    (hen2 : enumConst? prog.tags "ZSTD_ps_disable" = some 2)
    (hgl2 : (prog.fnStatics "ZSTD_resolveEnableLdm" ++ prog.globalEnv).lookup "ZSTD_ps_disable" = none)
    (hen3 : enumConst? prog.tags "ZSTD_ps_enable" = some 1)
    (hgl3 : (prog.fnStatics "ZSTD_resolveEnableLdm" ++ prog.globalEnv).lookup "ZSTD_ps_enable" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_resolveEnableLdm" Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveEnableLdm (ZSTD_resolveEnableLdm_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_resolveExternalRepcodeSearch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_resolveExternalRepcodeSearch_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveExternalRepcodeSearch.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveExternalRepcodeSearch.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .i32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveExternalRepcodeSearch.retTy rv⌝

theorem ZSTD_resolveExternalRepcodeSearch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "ZSTD_ps_auto" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_resolveExternalRepcodeSearch" ++ prog.globalEnv).lookup "ZSTD_ps_auto" = none)
    (hen1 : enumConst? prog.tags "ZSTD_ps_disable" = some 2)
    (hgl1 : (prog.fnStatics "ZSTD_resolveExternalRepcodeSearch" ++ prog.globalEnv).lookup "ZSTD_ps_disable" = none)
    (hen2 : enumConst? prog.tags "ZSTD_ps_enable" = some 1)
    (hgl2 : (prog.fnStatics "ZSTD_resolveExternalRepcodeSearch" ++ prog.globalEnv).lookup "ZSTD_ps_enable" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_resolveExternalRepcodeSearch" Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveExternalRepcodeSearch (ZSTD_resolveExternalRepcodeSearch_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_resolveExternalSequenceValidation`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_resolveExternalSequenceValidation_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveExternalSequenceValidation.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveExternalSequenceValidation.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveExternalSequenceValidation.retTy rv⌝

theorem ZSTD_resolveExternalSequenceValidation_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_resolveExternalSequenceValidation" Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveExternalSequenceValidation (ZSTD_resolveExternalSequenceValidation_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_resolveMaxBlockSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_resolveMaxBlockSize_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveMaxBlockSize.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveMaxBlockSize.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveMaxBlockSize.retTy rv⌝

theorem ZSTD_resolveMaxBlockSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_resolveMaxBlockSize" Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveMaxBlockSize (ZSTD_resolveMaxBlockSize_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_resolveRepcodeToRawOffset`: footprint inferred by `pcm_infer_fn`.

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
def ZSTD_resolveRepcodeToRawOffset_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveRepcodeToRawOffset.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveRepcodeToRawOffset.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × Frac × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .int .u32 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ (0 < g.2.2.2.2.2.length) ∧ (¬(↑((↑(((↑((↑(((↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) - (↑1 : Int)) % (↑4294967296 : Int)).toNat :                  Int) %                 (↑4294967296 : Int)).toNat :              Int) +             (↑((↑g.2.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int)) %            (↑4294967296 : Int)).toNat :         Int) %        (↑4294967296 : Int)).toNat :     Int) =    (↑3 : Int) →  (((↑((↑(((↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) - (↑1 : Int)) % (↑4294967296 : Int)).toNat : Int) %          (↑4294967296 : Int)).toNat :       Int) +      (↑((↑g.2.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int)) %     (↑4294967296 : Int)).toNat <   g.2.2.2.2.2.length)⌝ ∗
    ArrayAt tags g.1 g.2.1 g.2.2.2.2.1 (.int .u32) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveRepcodeToRawOffset.retTy rv⌝ ∗
    ArrayAt tags g.1 g.2.1 g.2.2.2.2.1 (.int .u32) g.2.2.2.2.2

theorem ZSTD_resolveRepcodeToRawOffset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_resolveRepcodeToRawOffset" Zstd.ZstdCompress.sourceTU_fn_ZSTD_resolveRepcodeToRawOffset (ZSTD_resolveRepcodeToRawOffset_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, q, vs0⟩
  have ⟨⟨heq, _hlim0, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0 _hreq1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_rollingHash_rotate`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_rollingHash_rotate_inferred_spec (tags : TypeEnv) (b4 : BlockId) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_rollingHash_rotate.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_rollingHash_rotate.retTy
  ghost := BitVec 64 × BitVec 8 × BitVec 8 × BitVec 64 × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u8 g.2.1, .int .u8 g.2.2.1, .int .u64 g.2.2.2.1]⌝ ∗
    PointsTo tags b4 0 g.2.2.2.2.1 (.const_ (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_rollingHash_rotate.retTy rv⌝ ∗
    PointsTo tags b4 0 g.2.2.2.2.1 (.const_ (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) (.int .u64 g.2.2.2.2.2)

theorem ZSTD_rollingHash_rotate_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b4 : BlockId}
    (hgv4 : (prog.fnStatics "ZSTD_rollingHash_rotate" ++ prog.globalEnv).lookup "prime8bytes" = some (b4, (.const_ (.typedef "U64" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))))) :
    PCMBodyValid prog cfg ext n "ZSTD_rollingHash_rotate" Zstd.ZstdCompress.sourceTU_fn_ZSTD_rollingHash_rotate (ZSTD_rollingHash_rotate_inferred_spec prog.tags b4) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1, _x2, _x3, q, v0⟩
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_rowMatchFinderSupported`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_rowMatchFinderSupported_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_rowMatchFinderSupported.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_rowMatchFinderSupported.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_rowMatchFinderSupported.retTy rv⌝

theorem ZSTD_rowMatchFinderSupported_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "ZSTD_greedy" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_rowMatchFinderSupported" ++ prog.globalEnv).lookup "ZSTD_greedy" = none)
    (hen1 : enumConst? prog.tags "ZSTD_lazy2" = some 5)
    (hgl1 : (prog.fnStatics "ZSTD_rowMatchFinderSupported" ++ prog.globalEnv).lookup "ZSTD_lazy2" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_rowMatchFinderSupported" Zstd.ZstdCompress.sourceTU_fn_ZSTD_rowMatchFinderSupported (ZSTD_rowMatchFinderSupported_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_sequenceBound`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_sequenceBound_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_sequenceBound.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_sequenceBound.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_sequenceBound.retTy rv⌝

theorem ZSTD_sequenceBound_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_sequenceBound" Zstd.ZstdCompress.sourceTU_fn_ZSTD_sequenceBound (ZSTD_sequenceBound_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_shouldAttachDict`: footprint inferred by `pcm_infer_fn`.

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
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_shouldAttachDict_inferred_spec (tags : TypeEnv) (b3 : BlockId) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_shouldAttachDict.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_shouldAttachDict.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 64 × Frac × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .u64 g.2.2.2.2.1] ∧ g.2.1 + 384 < ptrDiffLimit ∧ g.2.2.2.1 + 68 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.length = 10 ∧ (g.2.2.2.2.2.2.2.1.toNat < g.2.2.2.2.2.2.2.2.2.2.length)⌝ ∗
    PointsTo tags g.1 (g.2.1 + 244) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 384) g.2.2.2.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 68) g.2.2.2.2.2.1 (.typedef "ZSTD_dictAttachPref_e" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.2.2.2.1) ∗
    ArrayAt tags b3 0 g.2.2.2.2.2.1 (.int .u64) g.2.2.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_shouldAttachDict.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 244) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 384) g.2.2.2.2.2.1 (.typedef "ZSTD_strategy" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 68) g.2.2.2.2.2.1 (.typedef "ZSTD_dictAttachPref_e" (.int .u32)) (.int .u32 g.2.2.2.2.2.2.2.2.2.1) ∗
    ArrayAt tags b3 0 g.2.2.2.2.2.1 (.int .u64) g.2.2.2.2.2.2.2.2.2.2

theorem ZSTD_shouldAttachDict_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b3 : BlockId}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_CDict_s") "matchState" = some (104, (.typedef "ZSTD_MatchState_t" (.structTy "ZSTD_MatchState_t"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ZSTD_MatchState_t") "cParams" = some (256, (.typedef "ZSTD_compressionParameters" (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("windowLog", (.int .u32)), ("chainLog", (.int .u32)), ("hashLog", (.int .u32)), ("searchLog", (.int .u32)), ("minMatch", (.int .u32)), ("targetLength", (.int .u32)), ("strategy", (.typedef "ZSTD_strategy" (.int .u32)))]) "strategy" = some (24, (.typedef "ZSTD_strategy" (.int .u32))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ZSTD_MatchState_t") "dedicatedDictSearch" = some (140, (.int .i32)))
    (hfl4 : fieldLayout? prog.tags (.structTy "ZSTD_CCtx_params_s") "attachDictPref" = some (68, (.typedef "ZSTD_dictAttachPref_e" (.int .u32))))
    (hfl5 : fieldLayout? prog.tags (.structTy "ZSTD_CCtx_params_s") "forceWindow" = some (48, (.int .i32)))
    (hen0 : enumConst? prog.tags "ZSTD_dictForceCopy" = some 2)
    (hgl0 : (prog.fnStatics "ZSTD_shouldAttachDict" ++ prog.globalEnv).lookup "ZSTD_dictForceCopy" = none)
    (hen1 : enumConst? prog.tags "ZSTD_dictForceAttach" = some 1)
    (hgl1 : (prog.fnStatics "ZSTD_shouldAttachDict" ++ prog.globalEnv).lookup "ZSTD_dictForceAttach" = none)
    (hgv3 : (prog.fnStatics "ZSTD_shouldAttachDict" ++ prog.globalEnv).lookup "attachDictSizeCutoffs" = some (b3, (.array (.const_ (.typedef "size_t" (.int .u64))) (some 10)))) :
    PCMBodyValid prog cfg ext n "ZSTD_shouldAttachDict" Zstd.ZstdCompress.sourceTU_fn_ZSTD_shouldAttachDict (ZSTD_shouldAttachDict_inferred_spec prog.tags b3) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2, q, v1, v0, v3, v2, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_sizeof_mtctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_sizeof_mtctx_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_sizeof_mtctx.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_sizeof_mtctx.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_sizeof_mtctx.retTy rv⌝

theorem ZSTD_sizeof_mtctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_sizeof_mtctx" Zstd.ZstdCompress.sourceTU_fn_ZSTD_sizeof_mtctx (ZSTD_sizeof_mtctx_inferred_spec prog.tags) := by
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

/-- `ZSTD_toFlushNow`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_toFlushNow_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_toFlushNow.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_toFlushNow.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_toFlushNow.retTy rv⌝

theorem ZSTD_toFlushNow_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_toFlushNow" Zstd.ZstdCompress.sourceTU_fn_ZSTD_toFlushNow (ZSTD_toFlushNow_inferred_spec prog.tags) := by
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

/-- `ZSTD_updateRep`: footprint inferred by `pcm_infer_fn`.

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
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_updateRep_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_updateRep.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_updateRep.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .int .u32 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1.perm = .rw ∧ (2 < g.2.2.2.2.2.length) ∧ (¬(↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) > (↑3 : Int) →  (↑((↑(((↑((↑(((↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) - (↑1 : Int)) % (↑4294967296 : Int)).toNat :                  Int) %                 (↑4294967296 : Int)).toNat :              Int) +             (↑((↑g.2.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int)) %            (↑4294967296 : Int)).toNat :         Int) %        (↑4294967296 : Int)).toNat :     Int) >    (↑0 : Int) →   ¬(↑((↑(((↑((↑(((↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) - (↑1 : Int)) %                       (↑4294967296 : Int)).toNat :                    Int) %                   (↑4294967296 : Int)).toNat :                Int) +               (↑((↑g.2.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int)) %              (↑4294967296 : Int)).toNat :           Int) %          (↑4294967296 : Int)).toNat :       Int) =      (↑3 : Int) →    (((↑((↑(((↑((↑g.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int) - (↑1 : Int)) % (↑4294967296 : Int)).toNat :             Int) %            (↑4294967296 : Int)).toNat :         Int) +        (↑((↑g.2.2.2.1.toNat : Int) % (↑4294967296 : Int)).toNat : Int)) %       (↑4294967296 : Int)).toNat <     g.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.1 g.2.2.2.2.1 ∗
    ArrayAt tags g.1 g.2.1 Frac.full (.int .u32) g.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_updateRep.retTy rv⌝

theorem ZSTD_updateRep_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_updateRep" Zstd.ZstdCompress.sourceTU_fn_ZSTD_updateRep (ZSTD_updateRep_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0, _hreq1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0 _hreq1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_validateSeqStore`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_validateSeqStore_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_validateSeqStore.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_validateSeqStore.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_validateSeqStore.retTy rv⌝

theorem ZSTD_validateSeqStore_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_validateSeqStore" Zstd.ZstdCompress.sourceTU_fn_ZSTD_validateSeqStore (ZSTD_validateSeqStore_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `ZSTD_writeTaggedIndex`: footprint inferred by `pcm_infer_fn`.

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
def ZSTD_writeTaggedIndex_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdCompress.sourceTU_fn_ZSTD_writeTaggedIndex.params.map (·.ty)
  retTy := Zstd.ZstdCompress.sourceTU_fn_ZSTD_writeTaggedIndex.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 32 × BlockMeta × List Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u32 g.2.2.2.1] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1.perm = .rw ∧ (((↑g.2.2.1.toNat : Int) % (↑18446744073709551616 : Int)).toNat / 256 < g.2.2.2.2.2.length)⌝ ∗
    BlockInfo g.1 g.2.2.2.2.1 ∗
    ArrayAt tags g.1 g.2.1 Frac.full (.int .u32) g.2.2.2.2.2
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdCompress.sourceTU_fn_ZSTD_writeTaggedIndex.retTy rv⌝

theorem ZSTD_writeTaggedIndex_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_writeTaggedIndex" Zstd.ZstdCompress.sourceTU_fn_ZSTD_writeTaggedIndex (ZSTD_writeTaggedIndex_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, bi0, vs0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  injection _ha2 with _ _hb2
  replace _hb2 := _hb2.symm
  subst _hb2
  pcm_run

end

end Zstd.Proof.Inferred.ZstdCompress
