import OpenLDAP.Code.libraries.liblber.«io.c»
import SepLogic.PCM.AutoSegment

/-!
# `libraries/liblber/io.c`: bodies proved under an inferred footprint

`ber_rewind`, `ber_start`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenLDAP/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenLDAP.Proof.Inferred.LiblberIo

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_rewind`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ber_rewind_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Io.sourceTU_fn_ber_rewind.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Io.sourceTU_fn_ber_rewind.retTy
  ghost := BlockId × Nat × Frac × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 64 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.1 ∗
    PointsToRW tags g.1 (g.2.1 + 40) (.ptr (.int .i8)) g.2.2.2.2 ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.ptr (.int .i8)) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.ptr (.int .i8)) ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.ptr (.int .i8))
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Liblber.Io.sourceTU_fn_ber_rewind.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.1 ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.ptr (.int .i8)) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.ptr (.int .i8)) ∗
    PointsToAny tags g.1 (g.2.1 + 56) (.ptr (.int .i8)) ∗
    PointsToAny tags g.1 (g.2.1 + 64) (.ptr (.int .i8))

theorem ber_rewind_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "berelement") "ber_rwptr" = some (64, (.ptr (.int .i8))))
    (hfl1 : fieldLayout? prog.tags (.structTy "berelement") "ber_sos_ptr" = some (56, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "berelement") "ber_end" = some (48, (.ptr (.int .i8))))
    (hfl3 : fieldLayout? prog.tags (.structTy "berelement") "ber_ptr" = some (40, (.ptr (.int .i8))))
    (hfl4 : fieldLayout? prog.tags (.structTy "berelement") "ber_buf" = some (32, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "ber_rewind" OpenLDAP.Liblber.Io.sourceTU_fn_ber_rewind (ber_rewind_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v4, v2⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ber_start`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ber_start_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Liblber.Io.sourceTU_fn_ber_start.params.map (·.ty)
  retTy := OpenLDAP.Liblber.Io.sourceTU_fn_ber_start.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Liblber.Io.sourceTU_fn_ber_start.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem ber_start_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "berelement") "ber_buf" = some (32, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "ber_start" OpenLDAP.Liblber.Io.sourceTU_fn_ber_start (ber_start_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end OpenLDAP.Proof.Inferred.LiblberIo
