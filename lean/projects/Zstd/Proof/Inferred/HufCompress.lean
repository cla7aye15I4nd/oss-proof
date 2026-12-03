import Zstd.Code.lib.compress.«huf_compress.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/compress/huf_compress.c`: bodies proved under an inferred footprint

`HUF_compressBound`, `HUF_getNbBits`, `HUF_getNbBitsFast`, `HUF_getValue`, `HUF_getValueFast`,
`HUF_setNbBits`, `HUF_tightCompressBound`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred.HufCompress

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_compressBound`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_compressBound_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.HufCompress.sourceTU_fn_HUF_compressBound.params.map (·.ty)
  retTy := Zstd.HufCompress.sourceTU_fn_HUF_compressBound.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufCompress.sourceTU_fn_HUF_compressBound.retTy rv⌝

theorem HUF_compressBound_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HUF_compressBound" Zstd.HufCompress.sourceTU_fn_HUF_compressBound (HUF_compressBound_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_getNbBits`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_getNbBits_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.HufCompress.sourceTU_fn_HUF_getNbBits.params.map (·.ty)
  retTy := Zstd.HufCompress.sourceTU_fn_HUF_getNbBits.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufCompress.sourceTU_fn_HUF_getNbBits.retTy rv⌝

theorem HUF_getNbBits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HUF_getNbBits" Zstd.HufCompress.sourceTU_fn_HUF_getNbBits (HUF_getNbBits_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_getNbBitsFast`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_getNbBitsFast_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.HufCompress.sourceTU_fn_HUF_getNbBitsFast.params.map (·.ty)
  retTy := Zstd.HufCompress.sourceTU_fn_HUF_getNbBitsFast.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufCompress.sourceTU_fn_HUF_getNbBitsFast.retTy rv⌝

theorem HUF_getNbBitsFast_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HUF_getNbBitsFast" Zstd.HufCompress.sourceTU_fn_HUF_getNbBitsFast (HUF_getNbBitsFast_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_getValue`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_getValue_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.HufCompress.sourceTU_fn_HUF_getValue.params.map (·.ty)
  retTy := Zstd.HufCompress.sourceTU_fn_HUF_getValue.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufCompress.sourceTU_fn_HUF_getValue.retTy rv⌝

theorem HUF_getValue_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HUF_getValue" Zstd.HufCompress.sourceTU_fn_HUF_getValue (HUF_getValue_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_getValueFast`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_getValueFast_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.HufCompress.sourceTU_fn_HUF_getValueFast.params.map (·.ty)
  retTy := Zstd.HufCompress.sourceTU_fn_HUF_getValueFast.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufCompress.sourceTU_fn_HUF_getValueFast.retTy rv⌝

theorem HUF_getValueFast_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HUF_getValueFast" Zstd.HufCompress.sourceTU_fn_HUF_getValueFast (HUF_getValueFast_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_setNbBits`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def HUF_setNbBits_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.HufCompress.sourceTU_fn_HUF_setNbBits.params.map (·.ty)
  retTy := Zstd.HufCompress.sourceTU_fn_HUF_setNbBits.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "HUF_CElt" (.typedef "size_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.HufCompress.sourceTU_fn_HUF_setNbBits.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "HUF_CElt" (.typedef "size_t" (.int .u64)))

theorem HUF_setNbBits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HUF_setNbBits" Zstd.HufCompress.sourceTU_fn_HUF_setNbBits (HUF_setNbBits_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `HUF_tightCompressBound`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def HUF_tightCompressBound_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.HufCompress.sourceTU_fn_HUF_tightCompressBound.params.map (·.ty)
  retTy := Zstd.HufCompress.sourceTU_fn_HUF_tightCompressBound.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.HufCompress.sourceTU_fn_HUF_tightCompressBound.retTy rv⌝

theorem HUF_tightCompressBound_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "HUF_tightCompressBound" Zstd.HufCompress.sourceTU_fn_HUF_tightCompressBound (HUF_tightCompressBound_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Zstd.Proof.Inferred.HufCompress
