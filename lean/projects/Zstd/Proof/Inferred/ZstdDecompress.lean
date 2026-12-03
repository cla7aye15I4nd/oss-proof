import Zstd.Code.lib.decompress.«zstd_decompress.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/decompress/zstd_decompress.c`: bodies proved under an inferred footprint

`ZSTD_DCtx_isOverflow`, `ZSTD_DCtx_isOversizedTooLong`, `ZSTD_DStreamInSize`,
`ZSTD_DStreamOutSize`, `ZSTD_estimateDCtxSize`, `ZSTD_isSkipFrame`, `ZSTD_nextInputType`,
`ZSTD_nextSrcSizeToDecompress`, `ZSTD_nextSrcSizeToDecompressWithInputSize`,
`ZSTD_startingInputLength`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred.ZstdDecompress

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_DCtx_isOverflow`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_DCtx_isOverflow_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_isOverflow.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_isOverflow.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1] ∧ g.2.1 + 30280 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 30248) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 30280) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_isOverflow.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 30248) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 30280) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2)

theorem ZSTD_DCtx_isOverflow_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_DCtx_s") "inBuffSize" = some (30248, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ZSTD_DCtx_s") "outBuffSize" = some (30280, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ZSTD_DCtx_isOverflow" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_isOverflow (ZSTD_DCtx_isOverflow_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_DCtx_isOversizedTooLong`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_DCtx_isOversizedTooLong_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_isOversizedTooLong.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_isOversizedTooLong.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 95960 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 95960) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_isOversizedTooLong.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 95960) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ZSTD_DCtx_isOversizedTooLong_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_DCtx_s") "oversizedDuration" = some (95960, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ZSTD_DCtx_isOversizedTooLong" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DCtx_isOversizedTooLong (ZSTD_DCtx_isOversizedTooLong_inferred_spec prog.tags) := by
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

/-- `ZSTD_DStreamInSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_DStreamInSize_inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DStreamInSize.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DStreamInSize.retTy
  ghost := Frac × BitVec 64
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 0 g.1 (.const_ (.typedef "size_t" (.int .u64))) (.int .u64 g.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DStreamInSize.retTy rv⌝ ∗
    PointsTo tags b0 0 g.1 (.const_ (.typedef "size_t" (.int .u64))) (.int .u64 g.2)

theorem ZSTD_DStreamInSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ZSTD_DStreamInSize" ++ prog.globalEnv).lookup "ZSTD_blockHeaderSize" = some (b0, (.const_ (.typedef "size_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "ZSTD_DStreamInSize" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DStreamInSize (ZSTD_DStreamInSize_inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_DStreamOutSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_DStreamOutSize_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DStreamOutSize.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DStreamOutSize.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DStreamOutSize.retTy rv⌝

theorem ZSTD_DStreamOutSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_DStreamOutSize" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_DStreamOutSize (ZSTD_DStreamOutSize_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_estimateDCtxSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_estimateDCtxSize_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_estimateDCtxSize.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_estimateDCtxSize.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_estimateDCtxSize.retTy rv⌝

theorem ZSTD_estimateDCtxSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_estimateDCtxSize" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_estimateDCtxSize (ZSTD_estimateDCtxSize_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_isSkipFrame`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_isSkipFrame_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_isSkipFrame.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_isSkipFrame.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 29996 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 29996) g.2.2.1 (.typedef "ZSTD_dStage" (.int .u32)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_isSkipFrame.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 29996) g.2.2.1 (.typedef "ZSTD_dStage" (.int .u32)) (.int .u32 g.2.2.2)

theorem ZSTD_isSkipFrame_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_DCtx_s") "stage" = some (29996, (.typedef "ZSTD_dStage" (.int .u32))))
    (hen0 : enumConst? prog.tags "ZSTDds_skipFrame" = some 7)
    (hgl0 : (prog.fnStatics "ZSTD_isSkipFrame" ++ prog.globalEnv).lookup "ZSTDds_skipFrame" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_isSkipFrame" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_isSkipFrame (ZSTD_isSkipFrame_inferred_spec prog.tags) := by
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

/-- `ZSTD_nextInputType`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_nextInputType_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_nextInputType.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_nextInputType.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 29996 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 29996) g.2.2.1 (.typedef "ZSTD_dStage" (.int .u32)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_nextInputType.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 29996) g.2.2.1 (.typedef "ZSTD_dStage" (.int .u32)) (.int .u32 g.2.2.2)

theorem ZSTD_nextInputType_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_DCtx_s") "stage" = some (29996, (.typedef "ZSTD_dStage" (.int .u32))))
    (hen0 : enumConst? prog.tags "ZSTDnit_frameHeader" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_nextInputType" ++ prog.globalEnv).lookup "ZSTDnit_frameHeader" = none)
    (hen1 : enumConst? prog.tags "ZSTDnit_blockHeader" = some 1)
    (hgl1 : (prog.fnStatics "ZSTD_nextInputType" ++ prog.globalEnv).lookup "ZSTDnit_blockHeader" = none)
    (hen2 : enumConst? prog.tags "ZSTDnit_block" = some 2)
    (hgl2 : (prog.fnStatics "ZSTD_nextInputType" ++ prog.globalEnv).lookup "ZSTDnit_block" = none)
    (hen3 : enumConst? prog.tags "ZSTDnit_lastBlock" = some 3)
    (hgl3 : (prog.fnStatics "ZSTD_nextInputType" ++ prog.globalEnv).lookup "ZSTDnit_lastBlock" = none)
    (hen4 : enumConst? prog.tags "ZSTDnit_checksum" = some 4)
    (hgl4 : (prog.fnStatics "ZSTD_nextInputType" ++ prog.globalEnv).lookup "ZSTDnit_checksum" = none)
    (hen5 : enumConst? prog.tags "ZSTDnit_skippableFrame" = some 5)
    (hgl5 : (prog.fnStatics "ZSTD_nextInputType" ++ prog.globalEnv).lookup "ZSTDnit_skippableFrame" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_nextInputType" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_nextInputType (ZSTD_nextInputType_inferred_spec prog.tags) := by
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

/-- `ZSTD_nextSrcSizeToDecompress`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_nextSrcSizeToDecompress_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_nextSrcSizeToDecompress.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_nextSrcSizeToDecompress.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 29920 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 29920) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_nextSrcSizeToDecompress.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 29920) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ZSTD_nextSrcSizeToDecompress_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_DCtx_s") "expected" = some (29920, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ZSTD_nextSrcSizeToDecompress" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_nextSrcSizeToDecompress (ZSTD_nextSrcSizeToDecompress_inferred_spec prog.tags) := by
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

/-- `ZSTD_nextSrcSizeToDecompressWithInputSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_nextSrcSizeToDecompressWithInputSize_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_nextSrcSizeToDecompressWithInputSize.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_nextSrcSizeToDecompressWithInputSize.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 64 × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 29996 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 29920) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 29992) g.2.2.2.1 (.typedef "blockType_e" (.int .u32)) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 29996) g.2.2.2.1 (.typedef "ZSTD_dStage" (.int .u32)) (.int .u32 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_nextSrcSizeToDecompressWithInputSize.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 29920) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 29992) g.2.2.2.1 (.typedef "blockType_e" (.int .u32)) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 29996) g.2.2.2.1 (.typedef "ZSTD_dStage" (.int .u32)) (.int .u32 g.2.2.2.2.2.2)

theorem ZSTD_nextSrcSizeToDecompressWithInputSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_DCtx_s") "stage" = some (29996, (.typedef "ZSTD_dStage" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ZSTD_DCtx_s") "bType" = some (29992, (.typedef "blockType_e" (.int .u32))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ZSTD_DCtx_s") "expected" = some (29920, (.typedef "size_t" (.int .u64))))
    (hen0 : enumConst? prog.tags "ZSTDds_decompressBlock" = some 3)
    (hgl0 : (prog.fnStatics "ZSTD_nextSrcSizeToDecompressWithInputSize" ++ prog.globalEnv).lookup "ZSTDds_decompressBlock" = none)
    (hen1 : enumConst? prog.tags "bt_raw" = some 0)
    (hgl1 : (prog.fnStatics "ZSTD_nextSrcSizeToDecompressWithInputSize" ++ prog.globalEnv).lookup "bt_raw" = none)
    (hen2 : enumConst? prog.tags "ZSTDds_decompressLastBlock" = some 4)
    (hgl2 : (prog.fnStatics "ZSTD_nextSrcSizeToDecompressWithInputSize" ++ prog.globalEnv).lookup "ZSTDds_decompressLastBlock" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_nextSrcSizeToDecompressWithInputSize" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_nextSrcSizeToDecompressWithInputSize (ZSTD_nextSrcSizeToDecompressWithInputSize_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v2, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_startingInputLength`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_startingInputLength_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_startingInputLength.params.map (·.ty)
  retTy := Zstd.ZstdDecompress.sourceTU_fn_ZSTD_startingInputLength.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdDecompress.sourceTU_fn_ZSTD_startingInputLength.retTy rv⌝

theorem ZSTD_startingInputLength_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "ZSTD_f_zstd1" = some 0)
    (hgl0 : (prog.fnStatics "ZSTD_startingInputLength" ++ prog.globalEnv).lookup "ZSTD_f_zstd1" = none) :
    PCMBodyValid prog cfg ext n "ZSTD_startingInputLength" Zstd.ZstdDecompress.sourceTU_fn_ZSTD_startingInputLength (ZSTD_startingInputLength_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Zstd.Proof.Inferred.ZstdDecompress
