import Zstd.Code.lib.compress.«zstd_lazy.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/compress/zstd_lazy.c`: bodies proved under an inferred footprint

`ZSTD_row_matchMaskGroupWidth`, `ZSTD_row_nextIndex`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred.ZstdLazy

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_row_matchMaskGroupWidth`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ZSTD_row_matchMaskGroupWidth_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_row_matchMaskGroupWidth.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_row_matchMaskGroupWidth.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_row_matchMaskGroupWidth.retTy rv⌝

theorem ZSTD_row_matchMaskGroupWidth_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_row_matchMaskGroupWidth" Zstd.ZstdLazy.sourceTU_fn_ZSTD_row_matchMaskGroupWidth (ZSTD_row_matchMaskGroupWidth_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ZSTD_row_nextIndex`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ZSTD_row_nextIndex_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.ZstdLazy.sourceTU_fn_ZSTD_row_nextIndex.params.map (·.ty)
  retTy := Zstd.ZstdLazy.sourceTU_fn_ZSTD_row_nextIndex.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u32 g.2.2.1] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8)))) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.ZstdLazy.sourceTU_fn_ZSTD_row_nextIndex.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "BYTE" (.typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))))

theorem ZSTD_row_nextIndex_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ZSTD_row_nextIndex" Zstd.ZstdLazy.sourceTU_fn_ZSTD_row_nextIndex (ZSTD_row_nextIndex_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Zstd.Proof.Inferred.ZstdLazy
