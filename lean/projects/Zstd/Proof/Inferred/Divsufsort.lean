import Zstd.Code.lib.dictBuilder.«divsufsort.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/dictBuilder/divsufsort.c`: bodies proved under an inferred footprint

`trbudget_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Zstd/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Zstd.Proof.Inferred.Divsufsort

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `trbudget_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def trbudget_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Zstd.Divsufsort.sourceTU_fn_trbudget_init.params.map (·.ty)
  retTy := Zstd.Divsufsort.sourceTU_fn_trbudget_init.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i32 g.2.2.2] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Zstd.Divsufsort.sourceTU_fn_trbudget_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.int .i32)

theorem trbudget_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_trbudget_t") "chance" = some (0, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "_trbudget_t") "remain" = some (4, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "_trbudget_t") "incval" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "trbudget_init" Zstd.Divsufsort.sourceTU_fn_trbudget_init (trbudget_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

end Zstd.Proof.Inferred.Divsufsort
