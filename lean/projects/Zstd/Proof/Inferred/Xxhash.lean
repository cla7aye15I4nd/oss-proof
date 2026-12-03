import Zstd.Code.lib.common.«xxhash.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/common/xxhash.c`: bodies proved under an inferred footprint

`XXH32_avalanche`, `XXH64_avalanche`, `XXH_swap32`, `XXH_swap64`, `ZSTD_XXH_versionNumber`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred.Xxhash

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `XXH32_avalanche`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def XXH32_avalanche_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_XXH32_avalanche.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_XXH32_avalanche.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_XXH32_avalanche.retTy rv⌝

theorem XXH32_avalanche_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "XXH32_avalanche" Zstd.Xxhash.sourceTU_fn_XXH32_avalanche (XXH32_avalanche_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `XXH64_avalanche`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def XXH64_avalanche_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_XXH64_avalanche.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_XXH64_avalanche.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_XXH64_avalanche.retTy rv⌝

theorem XXH64_avalanche_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "XXH64_avalanche" Zstd.Xxhash.sourceTU_fn_XXH64_avalanche (XXH64_avalanche_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `XXH_swap32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def XXH_swap32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_XXH_swap32.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_XXH_swap32.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_XXH_swap32.retTy rv⌝

theorem XXH_swap32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "XXH_swap32" Zstd.Xxhash.sourceTU_fn_XXH_swap32 (XXH_swap32_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `XXH_swap64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def XXH_swap64_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_XXH_swap64.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_XXH_swap64.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_XXH_swap64.retTy rv⌝

theorem XXH_swap64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "XXH_swap64" Zstd.Xxhash.sourceTU_fn_XXH_swap64 (XXH_swap64_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_XXH_versionNumber`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_XXH_versionNumber_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH_versionNumber.params.map (·.ty)
  retTy := Zstd.Xxhash.sourceTU_fn_ZSTD_XXH_versionNumber.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.Xxhash.sourceTU_fn_ZSTD_XXH_versionNumber.retTy rv⌝

theorem ZSTD_XXH_versionNumber_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_XXH_versionNumber" Zstd.Xxhash.sourceTU_fn_ZSTD_XXH_versionNumber (ZSTD_XXH_versionNumber_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Zstd.Proof.Inferred.Xxhash
