import Krb5.Code.src.lib.gssapi.mechglue.«g_imp_sec_context.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/gssapi/mechglue/g_imp_sec_context.c`: bodies proved under an inferred footprint

`val_imp_sec_ctx_args`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibGssapiMechglueGImpSecContext

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `val_imp_sec_ctx_args`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def val_imp_sec_ctx_args_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibGssapiMechglue.GImpSecContext.sourceTU_fn_val_imp_sec_ctx_args.params.map (·.ty)
  retTy := Krb5.LibGssapiMechglue.GImpSecContext.sourceTU_fn_val_imp_sec_ctx_args.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct")))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibGssapiMechglue.GImpSecContext.sourceTU_fn_val_imp_sec_ctx_args.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "OM_uint32" (.typedef "gss_uint32" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.typedef "gss_ctx_id_t" (.ptr (.structTy "gss_ctx_id_struct")))

theorem val_imp_sec_ctx_args_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "gss_buffer_desc_struct") "value" = some (8, (.ptr .void)))
    (hfl1 : fieldLayout? prog.tags (.structTy "gss_buffer_desc_struct") "length" = some (0, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "val_imp_sec_ctx_args" Krb5.LibGssapiMechglue.GImpSecContext.sourceTU_fn_val_imp_sec_ctx_args (val_imp_sec_ctx_args_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v3, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1, _hlim2⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1 _hlim2
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  subst _ha2
  pcm_run

end

end Krb5.Proof.Inferred.LibGssapiMechglueGImpSecContext
