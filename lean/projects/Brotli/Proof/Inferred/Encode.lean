import Brotli.Code.c.enc.«encode.c»
import SepLogic.PCM.AutoSegment

/-!
# `c/enc/encode.c`: bodies proved under an inferred footprint

`BrotliEncoderHasMoreOutput`, `BrotliEncoderMaxCompressedSize`, `BrotliEncoderVersion`,
`RingBufferInit`, `UnprocessedInputSize`, `WrapPosition`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Brotli/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Brotli.Proof.Inferred.Encode

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliEncoderHasMoreOutput`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BrotliEncoderHasMoreOutput_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Encode.sourceTU_fn_BrotliEncoderHasMoreOutput.params.map (·.ty)
  retTy := Brotli.Encode.sourceTU_fn_BrotliEncoderHasMoreOutput.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 7872 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 7872) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Encode.sourceTU_fn_BrotliEncoderHasMoreOutput.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 7872) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem BrotliEncoderHasMoreOutput_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliEncoderStateStruct") "available_out_" = some (7872, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "BrotliEncoderHasMoreOutput" Brotli.Encode.sourceTU_fn_BrotliEncoderHasMoreOutput (BrotliEncoderHasMoreOutput_inferred_spec prog.tags) := by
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

/-- `BrotliEncoderMaxCompressedSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliEncoderMaxCompressedSize_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Encode.sourceTU_fn_BrotliEncoderMaxCompressedSize.params.map (·.ty)
  retTy := Brotli.Encode.sourceTU_fn_BrotliEncoderMaxCompressedSize.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Encode.sourceTU_fn_BrotliEncoderMaxCompressedSize.retTy rv⌝

theorem BrotliEncoderMaxCompressedSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BrotliEncoderMaxCompressedSize" Brotli.Encode.sourceTU_fn_BrotliEncoderMaxCompressedSize (BrotliEncoderMaxCompressedSize_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliEncoderVersion`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliEncoderVersion_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Encode.sourceTU_fn_BrotliEncoderVersion.params.map (·.ty)
  retTy := Brotli.Encode.sourceTU_fn_BrotliEncoderVersion.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Encode.sourceTU_fn_BrotliEncoderVersion.retTy rv⌝

theorem BrotliEncoderVersion_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BrotliEncoderVersion" Brotli.Encode.sourceTU_fn_BrotliEncoderVersion (BrotliEncoderVersion_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `RingBufferInit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def RingBufferInit_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Encode.sourceTU_fn_RingBufferInit.params.map (·.ty)
  retTy := Brotli.Encode.sourceTU_fn_RingBufferInit.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 32 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2 + 20) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2 + 24) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) ∗
    PointsToAny tags g.1 (g.2 + 32) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Encode.sourceTU_fn_RingBufferInit.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2 + 20) (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) ∗
    PointsToAny tags g.1 (g.2 + 24) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) ∗
    PointsToAny tags g.1 (g.2 + 32) (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))

theorem RingBufferInit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "RingBuffer") "cur_size_" = some (16, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "RingBuffer") "pos_" = some (20, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "RingBuffer") "data_" = some (24, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "RingBuffer") "buffer_" = some (32, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))) :
    PCMBodyValid prog cfg ext n "RingBufferInit" Brotli.Encode.sourceTU_fn_RingBufferInit (RingBufferInit_inferred_spec prog.tags) := by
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

/-- `UnprocessedInputSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UnprocessedInputSize_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Encode.sourceTU_fn_UnprocessedInputSize.params.map (·.ty)
  retTy := Brotli.Encode.sourceTU_fn_UnprocessedInputSize.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 2448 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2352) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2448) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Encode.sourceTU_fn_UnprocessedInputSize.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 2352) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 2448) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)

theorem UnprocessedInputSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliEncoderStateStruct") "input_pos_" = some (2352, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliEncoderStateStruct") "last_processed_pos_" = some (2448, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "UnprocessedInputSize" Brotli.Encode.sourceTU_fn_UnprocessedInputSize (UnprocessedInputSize_inferred_spec prog.tags) := by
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

/-- `WrapPosition`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def WrapPosition_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Encode.sourceTU_fn_WrapPosition.params.map (·.ty)
  retTy := Brotli.Encode.sourceTU_fn_WrapPosition.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Encode.sourceTU_fn_WrapPosition.retTy rv⌝

theorem WrapPosition_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "WrapPosition" Brotli.Encode.sourceTU_fn_WrapPosition (WrapPosition_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Brotli.Proof.Inferred.Encode
