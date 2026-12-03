import Zstd.Code.lib.compress.«zstdmt_compress.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/compress/zstdmt_compress.c`: bodies proved under an inferred footprint

`ZSTDMT_isFrameEnded`, `ZSTDMT_nextInputSizeHint`, `ZSTDMT_overlapLog_default`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred.ZstdmtCompress

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTDMT_isFrameEnded`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTDMT_isFrameEnded_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_isFrameEnded.params.map (·.ty)
  retTy := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_isFrameEnded.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2876 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2876) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_isFrameEnded.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2876) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)

theorem ZSTDMT_isFrameEnded_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTDMT_CCtx_s") "frameEnded" = some (2876, (.int .u32))) :
    PCMBodyValid prog cfg ext n "ZSTDMT_isFrameEnded" Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_isFrameEnded (ZSTDMT_isFrameEnded_inferred_spec prog.tags) := by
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

/-- `ZSTDMT_nextInputSizeHint`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTDMT_nextInputSizeHint_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_nextInputSizeHint.params.map (·.ty)
  retTy := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_nextInputSizeHint.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 320 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 264) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 320) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_nextInputSizeHint.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 264) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 320) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)

theorem ZSTDMT_nextInputSizeHint_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTDMT_CCtx_s") "targetSectionSize" = some (264, (.typedef "size_t" (.int .u64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ZSTDMT_CCtx_s") "inBuff" = some (288, (.typedef "InBuff_t" (.anonStruct [("prefix", (.typedef "Range" (.typedef "ZSTDMT_Range" (.anonStruct [("start", (.ptr (.const_ .void))), ("size", (.typedef "size_t" (.int .u64)))])))), ("buffer", (.typedef "Buffer" (.structTy "buffer_s"))), ("filled", (.typedef "size_t" (.int .u64)))]))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("prefix", (.typedef "Range" (.typedef "ZSTDMT_Range" (.anonStruct [("start", (.ptr (.const_ .void))), ("size", (.typedef "size_t" (.int .u64)))])))), ("buffer", (.typedef "Buffer" (.structTy "buffer_s"))), ("filled", (.typedef "size_t" (.int .u64)))]) "filled" = some (32, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ZSTDMT_nextInputSizeHint" Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_nextInputSizeHint (ZSTDMT_nextInputSizeHint_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTDMT_overlapLog_default`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTDMT_overlapLog_default_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_overlapLog_default.params.map (·.ty)
  retTy := Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_overlapLog_default.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_overlapLog_default.retTy rv⌝

theorem ZSTDMT_overlapLog_default_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTDMT_overlapLog_default" Zstd.ZstdmtCompress.sourceTU_fn_ZSTDMT_overlapLog_default (ZSTDMT_overlapLog_default_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Zstd.Proof.Inferred.ZstdmtCompress
