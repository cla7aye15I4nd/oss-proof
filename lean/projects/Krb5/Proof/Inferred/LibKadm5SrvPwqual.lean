import Krb5.Code.src.lib.kadm5.srv.«pwqual.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/kadm5/srv/pwqual.c`: bodies proved under an inferred footprint

`k5_pwqual_name`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKadm5SrvPwqual

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_pwqual_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_pwqual_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Srv.Pwqual.sourceTU_fn_k5_pwqual_name.params.map (·.ty)
  retTy := Krb5.LibKadm5Srv.Pwqual.sourceTU_fn_k5_pwqual_name.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKadm5Srv.Pwqual.sourceTU_fn_k5_pwqual_name.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.ptr (.const_ (.int .i8))) g.2.2.2.2.2

theorem k5_pwqual_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "pwqual_handle_st") "vt" = some (0, (.structTy "krb5_pwqual_vtable_st")))
    (hfl1 : fieldLayout? prog.tags (.structTy "krb5_pwqual_vtable_st") "name" = some (0, (.ptr (.const_ (.int .i8))))) :
    PCMBodyValid prog cfg ext n "k5_pwqual_name" Krb5.LibKadm5Srv.Pwqual.sourceTU_fn_k5_pwqual_name (k5_pwqual_name_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred.LibKadm5SrvPwqual
