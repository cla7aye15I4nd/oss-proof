import Krb5.Code.src.lib.krb5.ccache.«ccfns.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/ccache/ccfns.c`: bodies proved under an inferred footprint

`krb5_cc_get_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5CcacheCcfns

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_cc_get_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_cc_get_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Ccache.Ccfns.sourceTU_fn_krb5_cc_get_type.params.map (·.ty)
  retTy := Krb5.LibKrb5Ccache.Ccfns.sourceTU_fn_krb5_cc_get_type.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "_krb5_cc_ops"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Ccache.Ccfns.sourceTU_fn_krb5_cc_get_type.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.const_ (.structTy "_krb5_cc_ops"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.2

theorem krb5_cc_get_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_ccache") "ops" = some (8, (.ptr (.const_ (.structTy "_krb5_cc_ops")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_cc_ops") "prefix" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "krb5_cc_get_type" Krb5.LibKrb5Ccache.Ccfns.sourceTU_fn_krb5_cc_get_type (krb5_cc_get_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred.LibKrb5CcacheCcfns
