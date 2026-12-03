import Brotli.Code.c.common.«dictionary.c»
import SepLogic.PCM.AutoSegment

/-!
# `c/common/dictionary.c`: bodies proved under an inferred footprint

`BrotliGetDictionary`, `BrotliRBit`, `BrotliRotateRight32`, `BrotliRotateRight64`,
`BrotliSetDictionaryData`, `brotli_max_int`, `brotli_max_size_t`, `brotli_max_uint32_t`,
`brotli_max_uint8_t`, `brotli_min_int`, `brotli_min_size_t`, `brotli_min_uint32_t`,
`brotli_min_uint8_t`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Brotli/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Brotli.Proof.Inferred.Dictionary

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliGetDictionary`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliGetDictionary_inferred_spec (_tags : TypeEnv) (_b0 : BlockId) : PCMFnSpec where
  paramTys := Brotli.Dictionary.sourceTU_fn_BrotliGetDictionary.params.map (·.ty)
  retTy := Brotli.Dictionary.sourceTU_fn_BrotliGetDictionary.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Dictionary.sourceTU_fn_BrotliGetDictionary.retTy rv⌝

theorem BrotliGetDictionary_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "BrotliGetDictionary" ++ prog.globalEnv).lookup "kBrotliDictionary" = some (b0, (.const_ (.typedef "BrotliDictionary" (.structTy "BrotliDictionary"))))) :
    PCMBodyValid prog cfg ext n "BrotliGetDictionary" Brotli.Dictionary.sourceTU_fn_BrotliGetDictionary (BrotliGetDictionary_inferred_spec prog.tags b0) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliRBit`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliRBit_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Dictionary.sourceTU_fn_BrotliRBit.params.map (·.ty)
  retTy := Brotli.Dictionary.sourceTU_fn_BrotliRBit.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Dictionary.sourceTU_fn_BrotliRBit.retTy rv⌝

theorem BrotliRBit_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BrotliRBit" Brotli.Dictionary.sourceTU_fn_BrotliRBit (BrotliRBit_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliRotateRight32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliRotateRight32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Dictionary.sourceTU_fn_BrotliRotateRight32.params.map (·.ty)
  retTy := Brotli.Dictionary.sourceTU_fn_BrotliRotateRight32.retTy
  ghost := BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Dictionary.sourceTU_fn_BrotliRotateRight32.retTy rv⌝

theorem BrotliRotateRight32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BrotliRotateRight32" Brotli.Dictionary.sourceTU_fn_BrotliRotateRight32 (BrotliRotateRight32_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliRotateRight64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliRotateRight64_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Dictionary.sourceTU_fn_BrotliRotateRight64.params.map (·.ty)
  retTy := Brotli.Dictionary.sourceTU_fn_BrotliRotateRight64.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Dictionary.sourceTU_fn_BrotliRotateRight64.retTy rv⌝

theorem BrotliRotateRight64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BrotliRotateRight64" Brotli.Dictionary.sourceTU_fn_BrotliRotateRight64 (BrotliRotateRight64_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `BrotliSetDictionaryData`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def BrotliSetDictionaryData_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Dictionary.sourceTU_fn_BrotliSetDictionaryData.params.map (·.ty)
  retTy := Brotli.Dictionary.sourceTU_fn_BrotliSetDictionaryData.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Dictionary.sourceTU_fn_BrotliSetDictionaryData.retTy rv⌝

theorem BrotliSetDictionaryData_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "BrotliSetDictionaryData" Brotli.Dictionary.sourceTU_fn_BrotliSetDictionaryData (BrotliSetDictionaryData_inferred_spec prog.tags) := by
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

/-- `brotli_max_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def brotli_max_int_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Dictionary.sourceTU_fn_brotli_max_int.params.map (·.ty)
  retTy := Brotli.Dictionary.sourceTU_fn_brotli_max_int.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Dictionary.sourceTU_fn_brotli_max_int.retTy rv⌝

theorem brotli_max_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "brotli_max_int" Brotli.Dictionary.sourceTU_fn_brotli_max_int (brotli_max_int_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `brotli_max_size_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def brotli_max_size_t_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Dictionary.sourceTU_fn_brotli_max_size_t.params.map (·.ty)
  retTy := Brotli.Dictionary.sourceTU_fn_brotli_max_size_t.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Dictionary.sourceTU_fn_brotli_max_size_t.retTy rv⌝

theorem brotli_max_size_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "brotli_max_size_t" Brotli.Dictionary.sourceTU_fn_brotli_max_size_t (brotli_max_size_t_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `brotli_max_uint32_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def brotli_max_uint32_t_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Dictionary.sourceTU_fn_brotli_max_uint32_t.params.map (·.ty)
  retTy := Brotli.Dictionary.sourceTU_fn_brotli_max_uint32_t.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Dictionary.sourceTU_fn_brotli_max_uint32_t.retTy rv⌝

theorem brotli_max_uint32_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "brotli_max_uint32_t" Brotli.Dictionary.sourceTU_fn_brotli_max_uint32_t (brotli_max_uint32_t_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `brotli_max_uint8_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def brotli_max_uint8_t_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Dictionary.sourceTU_fn_brotli_max_uint8_t.params.map (·.ty)
  retTy := Brotli.Dictionary.sourceTU_fn_brotli_max_uint8_t.retTy
  ghost := BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g.1, .int .u8 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Dictionary.sourceTU_fn_brotli_max_uint8_t.retTy rv⌝

theorem brotli_max_uint8_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "brotli_max_uint8_t" Brotli.Dictionary.sourceTU_fn_brotli_max_uint8_t (brotli_max_uint8_t_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `brotli_min_int`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def brotli_min_int_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Dictionary.sourceTU_fn_brotli_min_int.params.map (·.ty)
  retTy := Brotli.Dictionary.sourceTU_fn_brotli_min_int.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g.1, .int .i32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Dictionary.sourceTU_fn_brotli_min_int.retTy rv⌝

theorem brotli_min_int_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "brotli_min_int" Brotli.Dictionary.sourceTU_fn_brotli_min_int (brotli_min_int_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `brotli_min_size_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def brotli_min_size_t_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Dictionary.sourceTU_fn_brotli_min_size_t.params.map (·.ty)
  retTy := Brotli.Dictionary.sourceTU_fn_brotli_min_size_t.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Dictionary.sourceTU_fn_brotli_min_size_t.retTy rv⌝

theorem brotli_min_size_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "brotli_min_size_t" Brotli.Dictionary.sourceTU_fn_brotli_min_size_t (brotli_min_size_t_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `brotli_min_uint32_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def brotli_min_uint32_t_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Dictionary.sourceTU_fn_brotli_min_uint32_t.params.map (·.ty)
  retTy := Brotli.Dictionary.sourceTU_fn_brotli_min_uint32_t.retTy
  ghost := BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g.1, .int .u32 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Dictionary.sourceTU_fn_brotli_min_uint32_t.retTy rv⌝

theorem brotli_min_uint32_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "brotli_min_uint32_t" Brotli.Dictionary.sourceTU_fn_brotli_min_uint32_t (brotli_min_uint32_t_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `brotli_min_uint8_t`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def brotli_min_uint8_t_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Brotli.Dictionary.sourceTU_fn_brotli_min_uint8_t.params.map (·.ty)
  retTy := Brotli.Dictionary.sourceTU_fn_brotli_min_uint8_t.retTy
  ghost := BitVec 8 × BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g.1, .int .u8 g.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Brotli.Dictionary.sourceTU_fn_brotli_min_uint8_t.retTy rv⌝

theorem brotli_min_uint8_t_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "brotli_min_uint8_t" Brotli.Dictionary.sourceTU_fn_brotli_min_uint8_t (brotli_min_uint8_t_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Brotli.Proof.Inferred.Dictionary
