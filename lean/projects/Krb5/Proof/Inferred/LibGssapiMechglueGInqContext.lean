import Krb5.Code.src.lib.gssapi.mechglue.«g_inq_context.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/gssapi/mechglue/g_inq_context.c`: bodies proved under an inferred footprint

`val_inq_ctx_args`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibGssapiMechglueGInqContext

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `val_inq_ctx_args`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def val_inq_ctx_args_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibGssapiMechglue.GInqContext.sourceTU_fn_val_inq_ctx_args.params.map (·.ty)
  retTy := Krb5.LibGssapiMechglue.GInqContext.sourceTU_fn_val_inq_ctx_args.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : Int)), .ptr g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))) ∗
    PointsToAny tags g.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.1 + 0) (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiMechglue.GInqContext.sourceTU_fn_val_inq_ctx_args.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))) ∗
    PointsToAny tags g.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.1 + 0) (.typedef "gss_name_t" (.ptr (.structTy "gss_name_struct"))) ∗
    PointsToAny tags g.2.2.2.2.2.2.2.2.2.2.1 (g.2.2.2.2.2.2.2.2.2.2.2.1 + 0) (.typedef "gss_OID" (.ptr (.structTy "gss_OID_desc_struct")))

theorem val_inq_ctx_args_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "val_inq_ctx_args" Krb5.LibGssapiMechglue.GInqContext.sourceTU_fn_val_inq_ctx_args (val_inq_ctx_args_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, b3, o3, b4, o4, b5, o5, b6, o6, b7, o7, b8, o8⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2, _hlim3, _hlim4, _hlim5, _hlim6, _hlim7, _hlim8⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2 _hlim3 _hlim4 _hlim5 _hlim6 _hlim7 _hlim8
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 heq
  injection heq with _ha8 _
  subst _ha0
  subst _ha1
  subst _ha2
  subst _ha3
  subst _ha4
  subst _ha5
  subst _ha6
  subst _ha7
  subst _ha8
  pcm_run

end

end Krb5.Proof.Inferred.LibGssapiMechglueGInqContext
