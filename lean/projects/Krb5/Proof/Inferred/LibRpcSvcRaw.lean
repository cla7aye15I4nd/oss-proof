import Krb5.Code.src.lib.rpc.«svc_raw.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/rpc/svc_raw.c`: bodies proved under an inferred footprint

`svcraw_destroy`, `svcraw_stat`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibRpcSvcRaw

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `svcraw_destroy`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def svcraw_destroy_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibRpc.SvcRaw.sourceTU_fn_svcraw_destroy.params.map (·.ty)
  retTy := Krb5.LibRpc.SvcRaw.sourceTU_fn_svcraw_destroy.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.SvcRaw.sourceTU_fn_svcraw_destroy.retTy rv⌝

theorem svcraw_destroy_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "svcraw_destroy" Krb5.LibRpc.SvcRaw.sourceTU_fn_svcraw_destroy (svcraw_destroy_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `svcraw_stat`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def svcraw_stat_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibRpc.SvcRaw.sourceTU_fn_svcraw_stat.params.map (·.ty)
  retTy := Krb5.LibRpc.SvcRaw.sourceTU_fn_svcraw_stat.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibRpc.SvcRaw.sourceTU_fn_svcraw_stat.retTy rv⌝

theorem svcraw_stat_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hen0 : enumConst? prog.tags "XPRT_IDLE" = some 2)
    (hgl0 : (prog.fnStatics "svcraw_stat" ++ prog.globalEnv).lookup "XPRT_IDLE" = none) :
    PCMBodyValid prog cfg ext n "svcraw_stat" Krb5.LibRpc.SvcRaw.sourceTU_fn_svcraw_stat (svcraw_stat_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibRpcSvcRaw
