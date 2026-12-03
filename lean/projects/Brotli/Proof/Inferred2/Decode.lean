import Brotli.Code.c.dec.«decode.c»
import Brotli.Proof.Inferred.BitReader
import Brotli.Proof.Inferred.Decode
import SepLogic.PCM.AutoSegment
import SepLogic.PCM.Handed

/-!
# `c/dec/decode.c`: bodies that call functions

`BrotliDecoderHasMoreOutput`, `BrotliDecoderIsFinished`, `BrotliDecoderIsUsed`,
`CheckInputAmount`, `DecodeCommandBlockSwitch`, `DecodeCommandBlockSwitchInternal`,
`DecodeDistanceBlockSwitch`, `DecodeLiteralBlockSwitch`, `DecodeLiteralBlockSwitchInternal`,
`ProcessCommands`, `ReadCommand`, `ReadDistance`, `SafeDecodeCommandBlockSwitch`,
`SafeDecodeDistanceBlockSwitch`, `SafeDecodeLiteralBlockSwitch`, `SafeProcessCommands`,
`SafeReadBits`, `SafeReadBits32`, `SafeReadCommand`, `SafeReadDistance`, `WrapRingBuffer`.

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

namespace Brotli.Proof.Inferred2.Decode

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliDecoderHasMoreOutput`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `UnwrittenBytes`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BrotliDecoderHasMoreOutput_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_BrotliDecoderHasMoreOutput.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_BrotliDecoderHasMoreOutput.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × Val × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 432 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 100) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 424) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 432) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_BrotliDecoderHasMoreOutput.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 100) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 424) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 432) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.2)

theorem BrotliDecoderHasMoreOutput_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "BrotliDecoderHasMoreOutput" ++ prog.globalEnv).lookup "UnwrittenBytes" = none)
    (hce0 : enumConst? prog.tags "UnwrittenBytes" = none)
    (hcp0 : prog.fnProtos "UnwrittenBytes" = some ((Brotli.Proof.Inferred.Decode.UnwrittenBytes_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.Decode.UnwrittenBytes_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.Decode.UnwrittenBytes_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "UnwrittenBytes" (Brotli.Proof.Inferred.Decode.UnwrittenBytes_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "error_code" = some (128, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "ringbuffer" = some (136, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))) :
    PCMBodyValid prog cfg ext n "BrotliDecoderHasMoreOutput" Brotli.Decode.sourceTU_fn_BrotliDecoderHasMoreOutput (BrotliDecoderHasMoreOutput_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v2, v3, v0, v1, v4, v5⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliDecoderIsFinished`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliDecoderHasMoreOutput`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliDecoderIsFinished_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_BrotliDecoderIsFinished.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_BrotliDecoderIsFinished.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "BrotliRunningState" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    P0 g.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_BrotliDecoderIsFinished.retTy rv⌝

theorem BrotliDecoderIsFinished_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "BrotliDecoderIsFinished" ++ prog.globalEnv).lookup "BrotliDecoderHasMoreOutput" = none)
    (hce0 : enumConst? prog.tags "BrotliDecoderHasMoreOutput" = none)
    (hcp0 : prog.fnProtos "BrotliDecoderHasMoreOutput" = some ((PCMFnSpec.handed [(.ptr (.const_ (.typedef "BrotliDecoderState" (.structTy "BrotliDecoderStateStruct"))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BrotliDecoderState" (.structTy "BrotliDecoderStateStruct"))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BrotliDecoderState" (.structTy "BrotliDecoderStateStruct"))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliDecoderHasMoreOutput" (PCMFnSpec.handed [(.ptr (.const_ (.typedef "BrotliDecoderState" (.structTy "BrotliDecoderStateStruct"))))] false (.int .i32) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "state" = some (0, (.typedef "BrotliRunningState" (.int .u32))))
    (hen0 : enumConst? prog.tags "BROTLI_STATE_DONE" = some 26)
    (hgl0 : (prog.fnStatics "BrotliDecoderIsFinished" ++ prog.globalEnv).lookup "BROTLI_STATE_DONE" = none) :
    PCMBodyValid prog cfg ext n "BrotliDecoderIsFinished" Brotli.Decode.sourceTU_fn_BrotliDecoderIsFinished (BrotliDecoderIsFinished_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliDecoderIsUsed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The body calls `BrotliGetAvailableBits`: the theorem assumes that it meets its inferred
specification (`hcv…`), and the cells that specification asks for are owned here.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BrotliDecoderIsUsed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_BrotliDecoderIsUsed.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_BrotliDecoderIsUsed.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "BrotliRunningState" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_BrotliDecoderIsUsed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "BrotliRunningState" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2)

theorem BrotliDecoderIsUsed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hcl0 : (prog.fnStatics "BrotliDecoderIsUsed" ++ prog.globalEnv).lookup "BrotliGetAvailableBits" = none)
    (hce0 : enumConst? prog.tags "BrotliGetAvailableBits" = none)
    (hcp0 : prog.fnProtos "BrotliGetAvailableBits" = some ((Brotli.Proof.Inferred.BitReader.BrotliGetAvailableBits_inferred_spec prog.tags).retTy, (Brotli.Proof.Inferred.BitReader.BrotliGetAvailableBits_inferred_spec prog.tags).paramTys, (Brotli.Proof.Inferred.BitReader.BrotliGetAvailableBits_inferred_spec prog.tags).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliGetAvailableBits" (Brotli.Proof.Inferred.BitReader.BrotliGetAvailableBits_inferred_spec prog.tags))
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "state" = some (0, (.typedef "BrotliRunningState" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "br" = some (8, (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]))))
    (hen0 : enumConst? prog.tags "BROTLI_STATE_UNINITED" = some 0)
    (hgl0 : (prog.fnStatics "BrotliDecoderIsUsed" ++ prog.globalEnv).lookup "BROTLI_STATE_UNINITED" = none) :
    PCMBodyValid prog cfg ext n "BrotliDecoderIsUsed" Brotli.Decode.sourceTU_fn_BrotliDecoderIsUsed (BrotliDecoderIsUsed_inferred_spec prog.tags) := by
  have _hcv0 := hcv0 n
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

/-- `CheckInputAmount`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliCheckInputAmount`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def CheckInputAmount_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_CheckInputAmount.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_CheckInputAmount.retTy
  ghost := BitVec 32 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2 [Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_CheckInputAmount.retTy rv⌝

theorem CheckInputAmount_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "CheckInputAmount" ++ prog.globalEnv).lookup "BrotliCheckInputAmount" = none)
    (hce0 : enumConst? prog.tags "BrotliCheckInputAmount" = none)
    (hcp0 : prog.fnProtos "BrotliCheckInputAmount" = some ((PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliCheckInputAmount" (PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]))))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "CheckInputAmount" Brotli.Decode.sourceTU_fn_CheckInputAmount (CheckInputAmount_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DecodeCommandBlockSwitch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `DecodeCommandBlockSwitchInternal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def DecodeCommandBlockSwitch_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_DecodeCommandBlockSwitch.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_DecodeCommandBlockSwitch.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_DecodeCommandBlockSwitch.retTy rv⌝

theorem DecodeCommandBlockSwitch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "DecodeCommandBlockSwitch" ++ prog.globalEnv).lookup "DecodeCommandBlockSwitchInternal" = none)
    (hce0 : enumConst? prog.tags "DecodeCommandBlockSwitchInternal" = none)
    (hcp0 : prog.fnProtos "DecodeCommandBlockSwitchInternal" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "DecodeCommandBlockSwitchInternal" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "DecodeCommandBlockSwitch" Brotli.Decode.sourceTU_fn_DecodeCommandBlockSwitch (DecodeCommandBlockSwitch_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DecodeCommandBlockSwitchInternal`: footprint inferred by `pcm_infer_fn`.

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
No specification is known here for `DecodeBlockTypeAndLength`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def DecodeCommandBlockSwitchInternal_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_DecodeCommandBlockSwitchInternal.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_DecodeCommandBlockSwitchInternal.retTy
  ghost := BitVec 32 × BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × List Val × G0
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 + 360 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit ∧ (g.2.2.2.2.2.2.1.toNat < g.2.2.2.2.2.2.2.1.length)⌝ ∗
    PointsToAny tags g.2.1 (g.2.2.1 + 152) (.ptr (.typedef "HuffmanCode" (.anonStruct [("bits", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("value", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))]))) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 208) g.2.2.2.2.2.1 (.ptr (.ptr (.typedef "HuffmanCode" (.anonStruct [("bits", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("value", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))])))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 360) g.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.1) ∗
    ArrayAt tags g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 (.ptr (.typedef "HuffmanCode" (.anonStruct [("bits", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("value", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))]))) g.2.2.2.2.2.2.2.1 ∗
    P0 g.2.2.2.2.2.2.2.2 [Val.int IntKind.i32 g.1, Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1)]
  post := fun g _ rv =>
    ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_DecodeCommandBlockSwitchInternal.retTy rv⌝ ∗
    PointsToAny tags g.2.1 (g.2.2.1 + 152) (.ptr (.typedef "HuffmanCode" (.anonStruct [("bits", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("value", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))]))) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 208) g.2.2.2.2.2.1 (.ptr (.ptr (.typedef "HuffmanCode" (.anonStruct [("bits", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("value", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))])))) (.ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.1 (g.2.2.1 + 360) g.2.2.2.2.2.1 (.int .u64) (.int .u64 g.2.2.2.2.2.2.1) ∗
    ArrayAt tags g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2.1 (.ptr (.typedef "HuffmanCode" (.anonStruct [("bits", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("value", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))]))) g.2.2.2.2.2.2.2.1

theorem DecodeCommandBlockSwitchInternal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "DecodeCommandBlockSwitchInternal" ++ prog.globalEnv).lookup "DecodeBlockTypeAndLength" = none)
    (hce0 : enumConst? prog.tags "DecodeBlockTypeAndLength" = none)
    (hcp0 : prog.fnProtos "DecodeBlockTypeAndLength" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.int .i32)] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.int .i32)] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.int .i32)] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "DecodeBlockTypeAndLength" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.int .i32)] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "htree_command" = some (152, (.ptr (.typedef "HuffmanCode" (.anonStruct [("bits", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("value", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))])))))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "insert_copy_hgroup" = some (208, (.typedef "HuffmanTreeGroup" (.anonStruct [("htrees", (.ptr (.ptr (.typedef "HuffmanCode" (.anonStruct [("bits", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("value", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))]))))), ("codes", (.ptr (.typedef "HuffmanCode" (.anonStruct [("bits", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("value", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))])))), ("alphabet_size_max", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("alphabet_size_limit", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("num_htrees", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))]))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("htrees", (.ptr (.ptr (.typedef "HuffmanCode" (.anonStruct [("bits", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("value", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))]))))), ("codes", (.ptr (.typedef "HuffmanCode" (.anonStruct [("bits", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("value", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))])))), ("alphabet_size_max", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("alphabet_size_limit", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))), ("num_htrees", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))]) "htrees" = some (0, (.ptr (.ptr (.typedef "HuffmanCode" (.anonStruct [("bits", (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))), ("value", (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))]))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "block_type_rb" = some (336, (.array (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (some 6))))
    (hen0 : enumConst? prog.tags "BROTLI_DECODER_SUCCESS" = some 1)
    (hgl0 : (prog.fnStatics "DecodeCommandBlockSwitchInternal" ++ prog.globalEnv).lookup "BROTLI_DECODER_SUCCESS" = none) :
    PCMBodyValid prog cfg ext n "DecodeCommandBlockSwitchInternal" Brotli.Decode.sourceTU_fn_DecodeCommandBlockSwitchInternal (DecodeCommandBlockSwitchInternal_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, b2, o2, q, v1, vs0, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DecodeDistanceBlockSwitch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `DecodeDistanceBlockSwitchInternal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def DecodeDistanceBlockSwitch_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_DecodeDistanceBlockSwitch.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_DecodeDistanceBlockSwitch.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_DecodeDistanceBlockSwitch.retTy rv⌝

theorem DecodeDistanceBlockSwitch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "DecodeDistanceBlockSwitch" ++ prog.globalEnv).lookup "DecodeDistanceBlockSwitchInternal" = none)
    (hce0 : enumConst? prog.tags "DecodeDistanceBlockSwitchInternal" = none)
    (hcp0 : prog.fnProtos "DecodeDistanceBlockSwitchInternal" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "DecodeDistanceBlockSwitchInternal" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "DecodeDistanceBlockSwitch" Brotli.Decode.sourceTU_fn_DecodeDistanceBlockSwitch (DecodeDistanceBlockSwitch_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DecodeLiteralBlockSwitch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `DecodeLiteralBlockSwitchInternal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def DecodeLiteralBlockSwitch_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_DecodeLiteralBlockSwitch.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_DecodeLiteralBlockSwitch.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_DecodeLiteralBlockSwitch.retTy rv⌝

theorem DecodeLiteralBlockSwitch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "DecodeLiteralBlockSwitch" ++ prog.globalEnv).lookup "DecodeLiteralBlockSwitchInternal" = none)
    (hce0 : enumConst? prog.tags "DecodeLiteralBlockSwitchInternal" = none)
    (hcp0 : prog.fnProtos "DecodeLiteralBlockSwitchInternal" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "DecodeLiteralBlockSwitchInternal" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "DecodeLiteralBlockSwitch" Brotli.Decode.sourceTU_fn_DecodeLiteralBlockSwitch (DecodeLiteralBlockSwitch_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `DecodeLiteralBlockSwitchInternal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `DecodeBlockTypeAndLength`, `PrepareLiteralDecoding`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def DecodeLiteralBlockSwitchInternal_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) {G1 : Type} (P1 : G1 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_DecodeLiteralBlockSwitchInternal.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_DecodeLiteralBlockSwitchInternal.retTy
  ghost := BitVec 32 × BlockId × Nat × G0 × G1
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2.1 : Int))] ∧ g.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.1 [Val.int IntKind.i32 g.1, Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int)), Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0)] ∗
    P1 g.2.2.2.2 [Val.ptr g.2.1 (Int64.ofInt (↑g.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_DecodeLiteralBlockSwitchInternal.retTy rv⌝

theorem DecodeLiteralBlockSwitchInternal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp} {G1 : Type} {P1 : G1 → List Val → PProp}
    (hcl0 : (prog.fnStatics "DecodeLiteralBlockSwitchInternal" ++ prog.globalEnv).lookup "DecodeBlockTypeAndLength" = none)
    (hce0 : enumConst? prog.tags "DecodeBlockTypeAndLength" = none)
    (hcp0 : prog.fnProtos "DecodeBlockTypeAndLength" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.int .i32)] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.int .i32)] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.int .i32)] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "DecodeBlockTypeAndLength" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.int .i32)] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0))
    (hcl1 : (prog.fnStatics "DecodeLiteralBlockSwitchInternal" ++ prog.globalEnv).lookup "PrepareLiteralDecoding" = none)
    (hce1 : enumConst? prog.tags "PrepareLiteralDecoding" = none)
    (hcp1 : prog.fnProtos "PrepareLiteralDecoding" = some ((PCMFnSpec.handed [(.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false .void P1).retTy, (PCMFnSpec.handed [(.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false .void P1).paramTys, (PCMFnSpec.handed [(.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false .void P1).variadic))
    (hcv1 : ∀ i, PCMFnValid prog cfg ext i "PrepareLiteralDecoding" (PCMFnSpec.handed [(.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false .void P1))
    (hen0 : enumConst? prog.tags "BROTLI_DECODER_SUCCESS" = some 1)
    (hgl0 : (prog.fnStatics "DecodeLiteralBlockSwitchInternal" ++ prog.globalEnv).lookup "BROTLI_DECODER_SUCCESS" = none) :
    PCMBodyValid prog cfg ext n "DecodeLiteralBlockSwitchInternal" Brotli.Decode.sourceTU_fn_DecodeLiteralBlockSwitchInternal (DecodeLiteralBlockSwitchInternal_inferred_spec prog.tags P0 P1) := by
  have _hcv0 := hcv0 n
  have _hcv1 := hcv1 n
  pcm_enter
  rcases _g with ⟨_x0, b1, o1, gc0, gc1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ProcessCommands`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ProcessCommandsInternal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ProcessCommands_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_ProcessCommands.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_ProcessCommands.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_ProcessCommands.retTy rv⌝

theorem ProcessCommands_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ProcessCommands" ++ prog.globalEnv).lookup "ProcessCommandsInternal" = none)
    (hce0 : enumConst? prog.tags "ProcessCommandsInternal" = none)
    (hcp0 : prog.fnProtos "ProcessCommandsInternal" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ProcessCommandsInternal" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "ProcessCommands" Brotli.Decode.sourceTU_fn_ProcessCommands (ProcessCommands_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ReadCommand`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ReadCommandInternal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ReadCommand_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_ReadCommand.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_ReadCommand.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_ReadCommand.retTy rv⌝

theorem ReadCommand_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ReadCommand" ++ prog.globalEnv).lookup "ReadCommandInternal" = none)
    (hce0 : enumConst? prog.tags "ReadCommandInternal" = none)
    (hcp0 : prog.fnProtos "ReadCommandInternal" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]))), (.ptr (.int .i32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]))), (.ptr (.int .i32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]))), (.ptr (.int .i32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ReadCommandInternal" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]))), (.ptr (.int .i32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ReadCommand" Brotli.Decode.sourceTU_fn_ReadCommand (ReadCommand_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ReadDistance`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ReadDistanceInternal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ReadDistance_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_ReadDistance.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_ReadDistance.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 0), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_ReadDistance.retTy rv⌝

theorem ReadDistance_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "ReadDistance" ++ prog.globalEnv).lookup "ReadDistanceInternal" = none)
    (hce0 : enumConst? prog.tags "ReadDistanceInternal" = none)
    (hcp0 : prog.fnProtos "ReadDistanceInternal" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ReadDistanceInternal" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "ReadDistance" Brotli.Decode.sourceTU_fn_ReadDistance (ReadDistance_inferred_spec prog.tags P0) := by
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

/-- `SafeDecodeCommandBlockSwitch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `DecodeCommandBlockSwitchInternal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SafeDecodeCommandBlockSwitch_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_SafeDecodeCommandBlockSwitch.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_SafeDecodeCommandBlockSwitch.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_SafeDecodeCommandBlockSwitch.retTy rv⌝

theorem SafeDecodeCommandBlockSwitch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "SafeDecodeCommandBlockSwitch" ++ prog.globalEnv).lookup "DecodeCommandBlockSwitchInternal" = none)
    (hce0 : enumConst? prog.tags "DecodeCommandBlockSwitchInternal" = none)
    (hcp0 : prog.fnProtos "DecodeCommandBlockSwitchInternal" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "DecodeCommandBlockSwitchInternal" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "SafeDecodeCommandBlockSwitch" Brotli.Decode.sourceTU_fn_SafeDecodeCommandBlockSwitch (SafeDecodeCommandBlockSwitch_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SafeDecodeDistanceBlockSwitch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `DecodeDistanceBlockSwitchInternal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SafeDecodeDistanceBlockSwitch_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_SafeDecodeDistanceBlockSwitch.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_SafeDecodeDistanceBlockSwitch.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_SafeDecodeDistanceBlockSwitch.retTy rv⌝

theorem SafeDecodeDistanceBlockSwitch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "SafeDecodeDistanceBlockSwitch" ++ prog.globalEnv).lookup "DecodeDistanceBlockSwitchInternal" = none)
    (hce0 : enumConst? prog.tags "DecodeDistanceBlockSwitchInternal" = none)
    (hcp0 : prog.fnProtos "DecodeDistanceBlockSwitchInternal" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "DecodeDistanceBlockSwitchInternal" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "SafeDecodeDistanceBlockSwitch" Brotli.Decode.sourceTU_fn_SafeDecodeDistanceBlockSwitch (SafeDecodeDistanceBlockSwitch_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SafeDecodeLiteralBlockSwitch`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `DecodeLiteralBlockSwitchInternal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SafeDecodeLiteralBlockSwitch_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_SafeDecodeLiteralBlockSwitch.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_SafeDecodeLiteralBlockSwitch.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_SafeDecodeLiteralBlockSwitch.retTy rv⌝

theorem SafeDecodeLiteralBlockSwitch_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "SafeDecodeLiteralBlockSwitch" ++ prog.globalEnv).lookup "DecodeLiteralBlockSwitchInternal" = none)
    (hce0 : enumConst? prog.tags "DecodeLiteralBlockSwitchInternal" = none)
    (hcp0 : prog.fnProtos "DecodeLiteralBlockSwitchInternal" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "DecodeLiteralBlockSwitchInternal" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "SafeDecodeLiteralBlockSwitch" Brotli.Decode.sourceTU_fn_SafeDecodeLiteralBlockSwitch (SafeDecodeLiteralBlockSwitch_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SafeProcessCommands`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ProcessCommandsInternal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SafeProcessCommands_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_SafeProcessCommands.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_SafeProcessCommands.retTy
  ghost := BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2 [Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_SafeProcessCommands.retTy rv⌝

theorem SafeProcessCommands_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "SafeProcessCommands" ++ prog.globalEnv).lookup "ProcessCommandsInternal" = none)
    (hce0 : enumConst? prog.tags "ProcessCommandsInternal" = none)
    (hcp0 : prog.fnProtos "ProcessCommandsInternal" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ProcessCommandsInternal" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct")))] false (.typedef "BrotliDecoderErrorCode" (.int .i32)) P0)) :
    PCMBodyValid prog cfg ext n "SafeProcessCommands" Brotli.Decode.sourceTU_fn_SafeProcessCommands (SafeProcessCommands_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SafeReadBits`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliSafeReadBits`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SafeReadBits_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_SafeReadBits.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_SafeReadBits.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_SafeReadBits.retTy rv⌝

theorem SafeReadBits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "SafeReadBits" ++ prog.globalEnv).lookup "BrotliSafeReadBits" = none)
    (hce0 : enumConst? prog.tags "BrotliSafeReadBits" = none)
    (hcp0 : prog.fnProtos "BrotliSafeReadBits" = some ((PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliSafeReadBits" (PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "SafeReadBits" Brotli.Decode.sourceTU_fn_SafeReadBits (SafeReadBits_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SafeReadBits32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `BrotliSafeReadBits32`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SafeReadBits32_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_SafeReadBits32.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_SafeReadBits32.retTy
  ghost := BlockId × Nat × BitVec 64 × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    P0 g.2.2.2.2.2 [Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)), Val.int IntKind.u64 g.2.2.1, Val.ptr g.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_SafeReadBits32.retTy rv⌝

theorem SafeReadBits32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "SafeReadBits32" ++ prog.globalEnv).lookup "BrotliSafeReadBits32" = none)
    (hce0 : enumConst? prog.tags "BrotliSafeReadBits32" = none)
    (hcp0 : prog.fnProtos "BrotliSafeReadBits32" = some ((PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "BrotliSafeReadBits32" (PCMFnSpec.handed [(.const_ (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))), (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))), (.ptr (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "SafeReadBits32" Brotli.Decode.sourceTU_fn_SafeReadBits32 (SafeReadBits32_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SafeReadCommand`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ReadCommandInternal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SafeReadCommand_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_SafeReadCommand.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_SafeReadCommand.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2.2.2 [Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int)), Val.ptr g.2.2.2.2.1 (Int64.ofInt (↑g.2.2.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_SafeReadCommand.retTy rv⌝

theorem SafeReadCommand_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "SafeReadCommand" ++ prog.globalEnv).lookup "ReadCommandInternal" = none)
    (hce0 : enumConst? prog.tags "ReadCommandInternal" = none)
    (hcp0 : prog.fnProtos "ReadCommandInternal" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]))), (.ptr (.int .i32))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]))), (.ptr (.int .i32))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]))), (.ptr (.int .i32))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ReadCommandInternal" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))]))), (.ptr (.int .i32))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "SafeReadCommand" Brotli.Decode.sourceTU_fn_SafeReadCommand (SafeReadCommand_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, gc0⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `SafeReadDistance`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `ReadDistanceInternal`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def SafeReadDistance_inferred_spec (_tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_SafeReadDistance.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_SafeReadDistance.retTy
  ghost := BlockId × Nat × BlockId × Nat × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    P0 g.2.2.2.2 [Val.int IntKind.i32 (BitVec.ofInt IntKind.i32.bits 1), Val.ptr g.1 (Int64.ofInt (↑g.2.1 : Int)),  Val.ptr g.2.2.1 (Int64.ofInt (↑g.2.2.2.1 : Int))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_SafeReadDistance.retTy rv⌝

theorem SafeReadDistance_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "SafeReadDistance" ++ prog.globalEnv).lookup "ReadDistanceInternal" = none)
    (hce0 : enumConst? prog.tags "ReadDistanceInternal" = none)
    (hcp0 : prog.fnProtos "ReadDistanceInternal" = some ((PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))] false (.int .i32) P0).retTy, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))] false (.int .i32) P0).paramTys, (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))] false (.int .i32) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "ReadDistanceInternal" (PCMFnSpec.handed [(.int .i32), (.ptr (.typedef "BrotliDecoderStateInternal" (.structTy "BrotliDecoderStateStruct"))), (.ptr (.typedef "BrotliBitReader" (.anonStruct [("val_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("bit_pos_", (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))), ("next_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("guard_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))))), ("last_in", (.ptr (.const_ (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))])))] false (.int .i32) P0)) :
    PCMBodyValid prog cfg ext n "SafeReadDistance" Brotli.Decode.sourceTU_fn_SafeReadDistance (SafeReadDistance_inferred_spec prog.tags P0) := by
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

/-- `WrapRingBuffer`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
No specification is known here for `memcpy`: the theorem holds for every
precondition `P…` of such a callee (`hcv…` assumes that the callee is safe under it and returns
a canonical result), and the precondition here owns `P…` at the arguments of each call the
body makes, next to (disjoint from) the cells the body touches itself.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def WrapRingBuffer_inferred_spec (tags : TypeEnv) {G0 : Type} (P0 : G0 → List Val → PProp) : PCMFnSpec where
  paramTys := Brotli.Decode.sourceTU_fn_WrapRingBuffer.params.map (·.ty)
  retTy := Brotli.Decode.sourceTU_fn_WrapRingBuffer.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val × Val × BitVec 8 × G0
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 772 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 136) g.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 144) g.2.2.1 (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) g.2.2.2.2.2.1 ∗
    PointsToRW tags g.1 (g.2.1 + 772) (.int .u8) (.int .u8 g.2.2.2.2.2.2.1) ∗
    P0 g.2.2.2.2.2.2.2 [g.2.2.2.2.1, g.2.2.2.2.2.1,  Val.int IntKind.u64   (BitVec.ofInt IntKind.u64.bits (if IntKind.i32.signed = true then g.2.2.2.1.toInt else (↑g.2.2.2.1.toNat : Int)))]
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Decode.sourceTU_fn_WrapRingBuffer.retTy rv⌝

theorem WrapRingBuffer_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {G0 : Type} {P0 : G0 → List Val → PProp}
    (hcl0 : (prog.fnStatics "WrapRingBuffer" ++ prog.globalEnv).lookup "memcpy" = none)
    (hce0 : enumConst? prog.tags "memcpy" = none)
    (hcp0 : prog.fnProtos "memcpy" = some ((PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).retTy, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).paramTys, (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0).variadic))
    (hcv0 : ∀ i, PCMFnValid prog cfg ext i "memcpy" (PCMFnSpec.handed [(.ptr .void), (.ptr (.const_ .void)), (.typedef "size_t" (.int .u64))] false (.ptr .void) P0))
    (hfl0 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "should_wrap_ringbuffer" = some (772, (.bitField (.int .u32) 1 3)))
    (hfl1 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "ringbuffer" = some (136, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "ringbuffer_end" = some (144, (.ptr (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "BrotliDecoderStateStruct") "pos" = some (88, (.int .i32))) :
    PCMBodyValid prog cfg ext n "WrapRingBuffer" Brotli.Decode.sourceTU_fn_WrapRingBuffer (WrapRingBuffer_inferred_spec prog.tags P0) := by
  have _hcv0 := hcv0 n
  pcm_enter
  rcases _g with ⟨b0, o0, q, v3, v1, v2, v0, gc0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Brotli.Proof.Inferred2.Decode
