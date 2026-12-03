import Zstd.Code.lib.decompress.«zstd_ddict.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/decompress/zstd_ddict.c`: bodies proved under an inferred footprint

`ZSTD_DCtx_get_bmi2`, `ZSTD_DDict_dictContent`, `ZSTD_DDict_dictSize`,
`ZSTD_getDictID_fromDDict`, `ZSTD_sizeof_DDict`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred.ZstdDdict

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_DCtx_get_bmi2`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_DCtx_get_bmi2_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdDdict.sourceTU_fn_ZSTD_DCtx_get_bmi2.params.map (·.ty)
  retTy := Zstd.ZstdDdict.sourceTU_fn_ZSTD_DCtx_get_bmi2.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 30180 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 30180) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdDdict.sourceTU_fn_ZSTD_DCtx_get_bmi2.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 30180) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem ZSTD_DCtx_get_bmi2_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_DCtx_s") "bmi2" = some (30180, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ZSTD_DCtx_get_bmi2" Zstd.ZstdDdict.sourceTU_fn_ZSTD_DCtx_get_bmi2 (ZSTD_DCtx_get_bmi2_inferred_spec prog.tags) := by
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

/-- `ZSTD_DDict_dictContent`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_DDict_dictContent_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdDdict.sourceTU_fn_ZSTD_DDict_dictContent.params.map (·.ty)
  retTy := Zstd.ZstdDdict.sourceTU_fn_ZSTD_DDict_dictContent.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ .void)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdDdict.sourceTU_fn_ZSTD_DDict_dictContent.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.const_ .void)) g.2.2.2

theorem ZSTD_DDict_dictContent_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_DDict_s") "dictContent" = some (8, (.ptr (.const_ .void)))) :
    PCMBodyValid prog cfg ext n "ZSTD_DDict_dictContent" Zstd.ZstdDdict.sourceTU_fn_ZSTD_DDict_dictContent (ZSTD_DDict_dictContent_inferred_spec prog.tags) := by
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

/-- `ZSTD_DDict_dictSize`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_DDict_dictSize_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdDdict.sourceTU_fn_ZSTD_DDict_dictSize.params.map (·.ty)
  retTy := Zstd.ZstdDdict.sourceTU_fn_ZSTD_DDict_dictSize.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdDdict.sourceTU_fn_ZSTD_DDict_dictSize.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2)

theorem ZSTD_DDict_dictSize_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_DDict_s") "dictSize" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ZSTD_DDict_dictSize" Zstd.ZstdDdict.sourceTU_fn_ZSTD_DDict_dictSize (ZSTD_DDict_dictSize_inferred_spec prog.tags) := by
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

/-- `ZSTD_getDictID_fromDDict`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_getDictID_fromDDict_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdDdict.sourceTU_fn_ZSTD_getDictID_fromDDict.params.map (·.ty)
  retTy := Zstd.ZstdDdict.sourceTU_fn_ZSTD_getDictID_fromDDict.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 27324 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 27324) g.2.2.1 (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdDdict.sourceTU_fn_ZSTD_getDictID_fromDDict.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 27324) g.2.2.1 (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2)

theorem ZSTD_getDictID_fromDDict_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_DDict_s") "dictID" = some (27324, (.typedef "U32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))))) :
    PCMBodyValid prog cfg ext n "ZSTD_getDictID_fromDDict" Zstd.ZstdDdict.sourceTU_fn_ZSTD_getDictID_fromDDict (ZSTD_getDictID_fromDDict_inferred_spec prog.tags) := by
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

/-- `ZSTD_sizeof_DDict`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_sizeof_DDict_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdDdict.sourceTU_fn_ZSTD_sizeof_DDict.params.map (·.ty)
  retTy := Zstd.ZstdDdict.sourceTU_fn_ZSTD_sizeof_DDict.retTy
  ghost := BlockId × Nat × Frac × Val × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr .void) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdDdict.sourceTU_fn_ZSTD_sizeof_DDict.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.ptr .void) g.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2)

theorem ZSTD_sizeof_DDict_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ZSTD_DDict_s") "dictBuffer" = some (0, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ZSTD_DDict_s") "dictSize" = some (16, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ZSTD_sizeof_DDict" Zstd.ZstdDdict.sourceTU_fn_ZSTD_sizeof_DDict (ZSTD_sizeof_DDict_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Zstd.Proof.Inferred.ZstdDdict
