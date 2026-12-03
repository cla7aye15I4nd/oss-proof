import Zstd.Code.lib.common.«entropy_common.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/common/entropy_common.c`: bodies proved under an inferred footprint

`BIT_endOfDStream`, `BIT_getLowerBits`, `FSE_endOfDState`, `FSE_versionNumber`, `MEM_32bits`,
`MEM_64bits`, `MEM_check`, `MEM_isLittleEndian`, `MEM_swap32_fallback`, `MEM_swap64_fallback`,
`ZSTD_isPower2`, `ZSTD_rotateRight_U32`, `ZSTD_rotateRight_U64`, `_force_has_format_string`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred.EntropyCommon

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIT_endOfDStream`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def BIT_endOfDStream_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_BIT_endOfDStream.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_BIT_endOfDStream.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_BIT_endOfDStream.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 24) g.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2

theorem BIT_endOfDStream_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))]) "ptr" = some (16, (.ptr (.const_ (.int .i8)))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))]) "start" = some (24, (.ptr (.const_ (.int .i8)))))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("bitContainer", (.typedef "BitContainerType" (.typedef "size_t" (.int .u64)))), ("bitsConsumed", (.int .u32)), ("ptr", (.ptr (.const_ (.int .i8)))), ("start", (.ptr (.const_ (.int .i8)))), ("limitPtr", (.ptr (.const_ (.int .i8))))]) "bitsConsumed" = some (8, (.int .u32))) :
    PCMBodyValid prog cfg ext n "BIT_endOfDStream" Zstd.EntropyCommon.sourceTU_fn_BIT_endOfDStream (BIT_endOfDStream_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v2, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BIT_getLowerBits`: footprint inferred by `pcm_infer_fn`.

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
def BIT_getLowerBits_inferred_spec (tags : TypeEnv) (b2 : BlockId) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_BIT_getLowerBits.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_BIT_getLowerBits.retTy
  ghost := BitVec 64 × BitVec 32 × Frac × List Val
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u32 g.2.1] ∧ g.2.2.2.length = 32 ∧ (g.2.1.toNat < g.2.2.2.length)⌝ ∗
    ArrayAt tags b2 0 g.2.2.1 (.int .u32) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_BIT_getLowerBits.retTy rv⌝ ∗
    ArrayAt tags b2 0 g.2.2.1 (.int .u32) g.2.2.2

theorem BIT_getLowerBits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b2 : BlockId}
    (hgv2 : (prog.fnStatics "BIT_getLowerBits" ++ prog.globalEnv).lookup "BIT_mask" = some (b2, (.array (.const_ (.int .u32)) (some 32)))) :
    PCMBodyValid prog cfg ext n "BIT_getLowerBits" Zstd.EntropyCommon.sourceTU_fn_BIT_getLowerBits (BIT_getLowerBits_inferred_spec prog.tags b2) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1, q, vs0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `FSE_endOfDState`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def FSE_endOfDState_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_FSE_endOfDState.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_FSE_endOfDState.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_FSE_endOfDState.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem FSE_endOfDState_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.anonStruct [("state", (.typedef "size_t" (.int .u64))), ("table", (.ptr (.const_ .void)))]) "state" = some (0, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "FSE_endOfDState" Zstd.EntropyCommon.sourceTU_fn_FSE_endOfDState (FSE_endOfDState_inferred_spec prog.tags) := by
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

/-- `FSE_versionNumber`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def FSE_versionNumber_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_FSE_versionNumber.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_FSE_versionNumber.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_FSE_versionNumber.retTy rv⌝

theorem FSE_versionNumber_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "FSE_versionNumber" Zstd.EntropyCommon.sourceTU_fn_FSE_versionNumber (FSE_versionNumber_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `MEM_32bits`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def MEM_32bits_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_MEM_32bits.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_MEM_32bits.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_MEM_32bits.retTy rv⌝

theorem MEM_32bits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "MEM_32bits" Zstd.EntropyCommon.sourceTU_fn_MEM_32bits (MEM_32bits_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `MEM_64bits`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def MEM_64bits_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_MEM_64bits.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_MEM_64bits.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_MEM_64bits.retTy rv⌝

theorem MEM_64bits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "MEM_64bits" Zstd.EntropyCommon.sourceTU_fn_MEM_64bits (MEM_64bits_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `MEM_check`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def MEM_check_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_MEM_check.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_MEM_check.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_MEM_check.retTy rv⌝

theorem MEM_check_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "MEM_check" Zstd.EntropyCommon.sourceTU_fn_MEM_check (MEM_check_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `MEM_isLittleEndian`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def MEM_isLittleEndian_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_MEM_isLittleEndian.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_MEM_isLittleEndian.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_MEM_isLittleEndian.retTy rv⌝

theorem MEM_isLittleEndian_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "MEM_isLittleEndian" Zstd.EntropyCommon.sourceTU_fn_MEM_isLittleEndian (MEM_isLittleEndian_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `MEM_swap32_fallback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def MEM_swap32_fallback_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_MEM_swap32_fallback.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_MEM_swap32_fallback.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_MEM_swap32_fallback.retTy rv⌝

theorem MEM_swap32_fallback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "MEM_swap32_fallback" Zstd.EntropyCommon.sourceTU_fn_MEM_swap32_fallback (MEM_swap32_fallback_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `MEM_swap64_fallback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def MEM_swap64_fallback_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_MEM_swap64_fallback.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_MEM_swap64_fallback.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_MEM_swap64_fallback.retTy rv⌝

theorem MEM_swap64_fallback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "MEM_swap64_fallback" Zstd.EntropyCommon.sourceTU_fn_MEM_swap64_fallback (MEM_swap64_fallback_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_isPower2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_isPower2_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_ZSTD_isPower2.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_ZSTD_isPower2.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_ZSTD_isPower2.retTy rv⌝

theorem ZSTD_isPower2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_isPower2" Zstd.EntropyCommon.sourceTU_fn_ZSTD_isPower2 (ZSTD_isPower2_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_rotateRight_U32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_rotateRight_U32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_ZSTD_rotateRight_U32.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_ZSTD_rotateRight_U32.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_ZSTD_rotateRight_U32.retTy rv⌝

theorem ZSTD_rotateRight_U32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_rotateRight_U32" Zstd.EntropyCommon.sourceTU_fn_ZSTD_rotateRight_U32 (ZSTD_rotateRight_U32_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_rotateRight_U64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_rotateRight_U64_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn_ZSTD_rotateRight_U64.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn_ZSTD_rotateRight_U64.retTy
  ghost := BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn_ZSTD_rotateRight_U64.retTy rv⌝

theorem ZSTD_rotateRight_U64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_rotateRight_U64" Zstd.EntropyCommon.sourceTU_fn_ZSTD_rotateRight_U64 (ZSTD_rotateRight_U64_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `_force_has_format_string`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def _force_has_format_string_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.EntropyCommon.sourceTU_fn__force_has_format_string.params.map (·.ty)
  retTy := Zstd.EntropyCommon.sourceTU_fn__force_has_format_string.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.EntropyCommon.sourceTU_fn__force_has_format_string.retTy rv⌝

theorem _force_has_format_string_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "_force_has_format_string" Zstd.EntropyCommon.sourceTU_fn__force_has_format_string (_force_has_format_string_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Zstd.Proof.Inferred.EntropyCommon
