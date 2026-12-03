import Brotli.Code.c.dec.«decode.c»
import SepLogic.PCM.AutoSegment

/-!
# `c/dec/decode.c`: bodies proved under an inferred footprint

`BrotliDecoderErrorString`, `BrotliDecoderGetErrorCode`, `BrotliDecoderSetMetadataCallbacks`,
`BrotliDecoderSetParameter`, `BrotliDecoderVersion`, `GetCompoundDictionarySize`,
`SaveErrorCode`, `UnwrittenBytes`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Brotli/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Brotli.Proof.Inferred.Decode

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliDecoderErrorString`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliDecoderErrorString_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_BrotliDecoderErrorString.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_BrotliDecoderErrorString.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_BrotliDecoderErrorString.retTy rv⌝

theorem BrotliDecoderErrorString_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BrotliDecoderErrorString" Brotli.Decode.sourceTU_fn_BrotliDecoderErrorString (BrotliDecoderErrorString_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliDecoderGetErrorCode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BrotliDecoderGetErrorCode_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_BrotliDecoderGetErrorCode.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_BrotliDecoderGetErrorCode.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_BrotliDecoderGetErrorCode.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem BrotliDecoderGetErrorCode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "error_code" = some (128, (.int .i32))) :
    PCMBodyValid prog cfg ext n "BrotliDecoderGetErrorCode" Brotli.Decode.sourceTU_fn_BrotliDecoderGetErrorCode (BrotliDecoderGetErrorCode_inferred_spec prog.tags) := by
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

/-- `BrotliDecoderSetMetadataCallbacks`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BrotliDecoderSetMetadataCallbacks_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_BrotliDecoderSetMetadataCallbacks.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_BrotliDecoderSetMetadataCallbacks.retTy
  ghost := BlockId × Nat × Val × Val × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, g.2.2.2.1, .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2 : Int))] ∧ g.2.1 + 736 < ptrDiffLimit ∧ g.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 720) (.typedef "brotli_decoder_metadata_start_func" (.fnPtr .void [(.ptr .void), (.typedef "size_t" (.int .u64))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 728) (.typedef "brotli_decoder_metadata_chunk_func" (.fnPtr .void [(.ptr .void), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 736) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_BrotliDecoderSetMetadataCallbacks.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 720) (.typedef "brotli_decoder_metadata_start_func" (.fnPtr .void [(.ptr .void), (.typedef "size_t" (.int .u64))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 728) (.typedef "brotli_decoder_metadata_chunk_func" (.fnPtr .void [(.ptr .void), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false)) ∗
    PointsToAny tags g.1 (g.2.1 + 736) (.ptr .void)

theorem BrotliDecoderSetMetadataCallbacks_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "metadata_start_func" = some (720, (.typedef "brotli_decoder_metadata_start_func" (.fnPtr .void [(.ptr .void), (.typedef "size_t" (.int .u64))] false))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "metadata_chunk_func" = some (728, (.typedef "brotli_decoder_metadata_chunk_func" (.fnPtr .void [(.ptr .void), (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))), (.typedef "size_t" (.int .u64))] false))))
    (hfl2 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "metadata_callback_opaque" = some (736, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "BrotliDecoderSetMetadataCallbacks" Brotli.Decode.sourceTU_fn_BrotliDecoderSetMetadataCallbacks (BrotliDecoderSetMetadataCallbacks_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, b3, o3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 _
  subst _ha0
  subst _ha3
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliDecoderSetParameter`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BrotliDecoderSetParameter_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_BrotliDecoderSetParameter.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_BrotliDecoderSetParameter.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × Frac × BitVec 32 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1, .int .u32 g.2.2.2.1] ∧ g.2.1 + 772 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "BrotliRunningState" (.int .u32)) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 772) (.int .u8) (.int .u8 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_BrotliDecoderSetParameter.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "BrotliRunningState" (.int .u32)) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsToAny tags g.1 (g.2.1 + 772) (.int .u8)

theorem BrotliDecoderSetParameter_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "state" = some (0, (.typedef "BrotliRunningState" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "canny_ringbuffer_allocation" = some (772, (.bitField (.int .u32) 1 4)))
    (hfl2 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "large_window" = some (772, (.bitField (.int .u32) 1 5)))
    (hen0 : enumConst? prog.tags "BROTLI_STATE_UNINITED" = some 0)
    (hgl0 : (prog.fnStatics "BrotliDecoderSetParameter" ++ prog.globalEnv).lookup "BROTLI_STATE_UNINITED" = none) :
    PCMBodyValid prog cfg ext n "BrotliDecoderSetParameter" Brotli.Decode.sourceTU_fn_BrotliDecoderSetParameter (BrotliDecoderSetParameter_inferred_spec prog.tags) := by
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

/-- `BrotliDecoderVersion`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliDecoderVersion_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_BrotliDecoderVersion.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_BrotliDecoderVersion.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_BrotliDecoderVersion.retTy rv⌝

theorem BrotliDecoderVersion_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BrotliDecoderVersion" Brotli.Decode.sourceTU_fn_BrotliDecoderVersion (BrotliDecoderVersion_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `GetCompoundDictionarySize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def GetCompoundDictionarySize_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_GetCompoundDictionarySize.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_GetCompoundDictionarySize.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 808 < ptrDiffLimit ∧ g.2.2.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 808) g.2.2.2.2.1 (.ptr (.typedef "BrotliDecoderCompoundDictionary" (.structTy "BrotliDecoderCompoundDictionary"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_GetCompoundDictionarySize.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 808) g.2.2.2.2.1 (.ptr (.typedef "BrotliDecoderCompoundDictionary" (.structTy "BrotliDecoderCompoundDictionary"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 4) g.2.2.2.2.1 (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))) (.int .u32 g.2.2.2.2.2)

theorem GetCompoundDictionarySize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "compound_dictionary" = some (808, (.ptr (.typedef "BrotliDecoderCompoundDictionary" (.structTy "BrotliDecoderCompoundDictionary")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliDecoderCompoundDictionary") "total_size" = some (4, (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) :
    PCMBodyValid prog cfg ext n "GetCompoundDictionarySize" Brotli.Decode.sourceTU_fn_GetCompoundDictionarySize (GetCompoundDictionarySize_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SaveErrorCode`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def SaveErrorCode_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_SaveErrorCode.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_SaveErrorCode.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × Frac × Val × Val × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .u64 g.2.2.2.1] ∧ g.2.1 + 744 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.1 (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.2.1 ∗
    PointsToRW tags g.1 (g.2.1 + 80) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.int .i32) ∗
    PointsToRW tags g.1 (g.2.1 + 744) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_SaveErrorCode.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.2.2.1 (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.1 (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))) g.2.2.2.2.2.2.1 ∗
    PointsToAny tags g.1 (g.2.1 + 80) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 128) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 744) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem SaveErrorCode_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "error_code" = some (128, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "used_input" = some (744, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "buffer_length" = some (80, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "br" = some (8, (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]))))
    (hfl4 : fieldLayout? prog.tags (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]) "next_in" = some (16, (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))))
    (hfl5 : fieldLayout? prog.tags (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]) "last_in" = some (32, (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))))
    (hen0 : enumConst? prog.tags "BROTLI_DECODER_RESULT_SUCCESS" = some 1)
    (hgl0 : (prog.fnStatics "SaveErrorCode" ++ prog.globalEnv).lookup "BROTLI_DECODER_RESULT_SUCCESS" = none)
    (hen1 : enumConst? prog.tags "BROTLI_DECODER_RESULT_NEEDS_MORE_INPUT" = some 2)
    (hgl1 : (prog.fnStatics "SaveErrorCode" ++ prog.globalEnv).lookup "BROTLI_DECODER_RESULT_NEEDS_MORE_INPUT" = none)
    (hen2 : enumConst? prog.tags "BROTLI_DECODER_RESULT_NEEDS_MORE_OUTPUT" = some 3)
    (hgl2 : (prog.fnStatics "SaveErrorCode" ++ prog.globalEnv).lookup "BROTLI_DECODER_RESULT_NEEDS_MORE_OUTPUT" = none)
    (hen3 : enumConst? prog.tags "BROTLI_DECODER_RESULT_ERROR" = some 0)
    (hgl3 : (prog.fnStatics "SaveErrorCode" ++ prog.globalEnv).lookup "BROTLI_DECODER_RESULT_ERROR" = none) :
    PCMBodyValid prog cfg ext n "SaveErrorCode" Brotli.Decode.sourceTU_fn_SaveErrorCode (SaveErrorCode_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, q, v3, v4, v2, v1⟩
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

/-- `UnwrittenBytes`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def UnwrittenBytes_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_UnwrittenBytes.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_UnwrittenBytes.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32 × BitVec 32 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 432 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 100) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 424) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 432) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_UnwrittenBytes.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 100) g.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 424) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 432) g.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2)

theorem UnwrittenBytes_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "pos" = some (88, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "rb_roundtrips" = some (424, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "ringbuffer_size" = some (100, (.int .i32)))
    (hfl3 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "partial_pos_out" = some (432, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "UnwrittenBytes" Brotli.Decode.sourceTU_fn_UnwrittenBytes (UnwrittenBytes_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0, v2, v1, v3⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Brotli.Proof.Inferred.Decode
