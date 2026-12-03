import Krb5.Code.src.lib.gssapi.krb5.«s4u_gss_glue.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/gssapi/krb5/s4u_gss_glue.c`: bodies proved under an inferred footprint

`kg_is_initiator_cred`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibGssapiKrb5S4uGssGlue

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kg_is_initiator_cred`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def kg_is_initiator_cred_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibGssapiKrb5.S4uGssGlue.sourceTU_fn_kg_is_initiator_cred.params.map (·.ty)
  retTy := Krb5.LibGssapiKrb5.S4uGssGlue.sourceTU_fn_kg_is_initiator_cred.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 96 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.typedef "gss_cred_usage_t" (.int .i32)) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))) g.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiKrb5.S4uGssGlue.sourceTU_fn_kg_is_initiator_cred.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.typedef "gss_cred_usage_t" (.int .i32)) (.int .i32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.1 (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))) g.2.2.2.2

theorem kg_is_initiator_cred_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_gss_cred_id_rec") "usage" = some (40, (.typedef "gss_cred_usage_t" (.int .i32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_gss_cred_id_rec") "ccache" = some (96, (.typedef "krb5_ccache" (.ptr (.structTy "_krb5_ccache"))))) :
    PCMBodyValid prog cfg ext n "kg_is_initiator_cred" Krb5.LibGssapiKrb5.S4uGssGlue.sourceTU_fn_kg_is_initiator_cred (kg_is_initiator_cred_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibGssapiKrb5S4uGssGlue
