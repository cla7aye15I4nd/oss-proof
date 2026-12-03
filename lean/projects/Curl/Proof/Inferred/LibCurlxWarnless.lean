import Curl.Code.lib.curlx.«warnless.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/curlx/warnless.c`: bodies proved under an inferred footprint

`curlx_sltouz`, `curlx_sotouz_fits`, `curlx_sotouz_range`, `curlx_sztouz`, `curlx_uitouz`,
`curlx_uztoso`, `curlx_uztoul`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Curl/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Curl.Proof.Inferred.LibCurlxWarnless

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_sltouz`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def curlx_sltouz_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Warnless.sourceTU_fn_curlx_sltouz.params.map (·.ty)
  retTy := Curl.LibCurlx.Warnless.sourceTU_fn_curlx_sltouz.retTy
  ghost := BitVec 64 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.int .i64 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2 : Int))] ∧ g.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.1 (g.2.2 + 0) (.typedef "size_t" (.int .u64))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Warnless.sourceTU_fn_curlx_sltouz.retTy rv⌝

theorem curlx_sltouz_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "curlx_sltouz" Curl.LibCurlx.Warnless.sourceTU_fn_curlx_sltouz (curlx_sltouz_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_sotouz_fits`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def curlx_sotouz_fits_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Warnless.sourceTU_fn_curlx_sotouz_fits.params.map (·.ty)
  retTy := Curl.LibCurlx.Warnless.sourceTU_fn_curlx_sotouz_fits.retTy
  ghost := BitVec 64 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.int .i64 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2 : Int))] ∧ g.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.1 (g.2.2 + 0) (.typedef "size_t" (.int .u64))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Warnless.sourceTU_fn_curlx_sotouz_fits.retTy rv⌝

theorem curlx_sotouz_fits_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "curlx_sotouz_fits" Curl.LibCurlx.Warnless.sourceTU_fn_curlx_sotouz_fits (curlx_sotouz_fits_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_sotouz_range`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def curlx_sotouz_range_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Warnless.sourceTU_fn_curlx_sotouz_range.params.map (·.ty)
  retTy := Curl.LibCurlx.Warnless.sourceTU_fn_curlx_sotouz_range.retTy
  ghost := BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .i64 g.1, .int .u64 g.2.1, .int .u64 g.2.2]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Warnless.sourceTU_fn_curlx_sotouz_range.retTy rv⌝

theorem curlx_sotouz_range_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "curlx_sotouz_range" Curl.LibCurlx.Warnless.sourceTU_fn_curlx_sotouz_range (curlx_sotouz_range_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_sztouz`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def curlx_sztouz_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Warnless.sourceTU_fn_curlx_sztouz.params.map (·.ty)
  retTy := Curl.LibCurlx.Warnless.sourceTU_fn_curlx_sztouz.retTy
  ghost := BitVec 64 × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.int .i64 g.1, .ptr g.2.1 (Int64.ofInt (g.2.2 : Int))] ∧ g.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.2.1 (g.2.2 + 0) (.typedef "size_t" (.int .u64))
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Warnless.sourceTU_fn_curlx_sztouz.retTy rv⌝

theorem curlx_sztouz_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "curlx_sztouz" Curl.LibCurlx.Warnless.sourceTU_fn_curlx_sztouz (curlx_sztouz_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, b1, o1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_uitouz`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def curlx_uitouz_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Warnless.sourceTU_fn_curlx_uitouz.params.map (·.ty)
  retTy := Curl.LibCurlx.Warnless.sourceTU_fn_curlx_uitouz.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Warnless.sourceTU_fn_curlx_uitouz.retTy rv⌝

theorem curlx_uitouz_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "curlx_uitouz" Curl.LibCurlx.Warnless.sourceTU_fn_curlx_uitouz (curlx_uitouz_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_uztoso`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def curlx_uztoso_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Warnless.sourceTU_fn_curlx_uztoso.params.map (·.ty)
  retTy := Curl.LibCurlx.Warnless.sourceTU_fn_curlx_uztoso.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Warnless.sourceTU_fn_curlx_uztoso.retTy rv⌝

theorem curlx_uztoso_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "curlx_uztoso" Curl.LibCurlx.Warnless.sourceTU_fn_curlx_uztoso (curlx_uztoso_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `curlx_uztoul`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised. The postcondition is weak: it says only that the result is canonical and does
not hand the footprint back. -/
def curlx_uztoul_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Curl.LibCurlx.Warnless.sourceTU_fn_curlx_uztoul.params.map (·.ty)
  retTy := Curl.LibCurlx.Warnless.sourceTU_fn_curlx_uztoul.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Curl.LibCurlx.Warnless.sourceTU_fn_curlx_uztoul.retTy rv⌝

theorem curlx_uztoul_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "curlx_uztoul" Curl.LibCurlx.Warnless.sourceTU_fn_curlx_uztoul (curlx_uztoul_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Curl.Proof.Inferred.LibCurlxWarnless
