import Krb5.Code.src.lib.krb5.unicode.ucdata.«ucdata.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/unicode/ucdata/ucdata.c`: bodies proved under an inferred footprint

`ucdata_load`, `ucdata_reload`, `ucdata_unload`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5UnicodeUcdataUcdata

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ucdata_load`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ucdata_load_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5UnicodeUcdata.Ucdata.sourceTU_fn_ucdata_load.params.map (·.ty)
  retTy := Krb5.LibKrb5UnicodeUcdata.Ucdata.sourceTU_fn_ucdata_load.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5UnicodeUcdata.Ucdata.sourceTU_fn_ucdata_load.retTy rv⌝

theorem ucdata_load_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ucdata_load" Krb5.LibKrb5UnicodeUcdata.Ucdata.sourceTU_fn_ucdata_load (ucdata_load_inferred_spec prog.tags) := by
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

/-- `ucdata_reload`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ucdata_reload_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5UnicodeUcdata.Ucdata.sourceTU_fn_ucdata_reload.params.map (·.ty)
  retTy := Krb5.LibKrb5UnicodeUcdata.Ucdata.sourceTU_fn_ucdata_reload.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5UnicodeUcdata.Ucdata.sourceTU_fn_ucdata_reload.retTy rv⌝

theorem ucdata_reload_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ucdata_reload" Krb5.LibKrb5UnicodeUcdata.Ucdata.sourceTU_fn_ucdata_reload (ucdata_reload_inferred_spec prog.tags) := by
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

/-- `ucdata_unload`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ucdata_unload_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5UnicodeUcdata.Ucdata.sourceTU_fn_ucdata_unload.params.map (·.ty)
  retTy := Krb5.LibKrb5UnicodeUcdata.Ucdata.sourceTU_fn_ucdata_unload.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5UnicodeUcdata.Ucdata.sourceTU_fn_ucdata_unload.retTy rv⌝

theorem ucdata_unload_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ucdata_unload" Krb5.LibKrb5UnicodeUcdata.Ucdata.sourceTU_fn_ucdata_unload (ucdata_unload_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Krb5.Proof.Inferred.LibKrb5UnicodeUcdataUcdata
