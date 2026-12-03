import Krb5.Code.src.lib.krb5.krb.«vic_opt.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/krb/vic_opt.c`: bodies proved under an inferred footprint

`krb5_verify_init_creds_opt_init`, `krb5_verify_init_creds_opt_set_ap_req_nofail`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5KrbVicOpt

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_verify_init_creds_opt_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_verify_init_creds_opt_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.VicOpt.sourceTU_fn_krb5_verify_init_creds_opt_init.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.VicOpt.sourceTU_fn_krb5_verify_init_creds_opt_init.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.VicOpt.sourceTU_fn_krb5_verify_init_creds_opt_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))

theorem krb5_verify_init_creds_opt_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_verify_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "krb5_verify_init_creds_opt_init" Krb5.LibKrb5Krb.VicOpt.sourceTU_fn_krb5_verify_init_creds_opt_init (krb5_verify_init_creds_opt_init_inferred_spec prog.tags) := by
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

/-- `krb5_verify_init_creds_opt_set_ap_req_nofail`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_verify_init_creds_opt_set_ap_req_nofail_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.VicOpt.sourceTU_fn_krb5_verify_init_creds_opt_set_ap_req_nofail.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.VicOpt.sourceTU_fn_krb5_verify_init_creds_opt_set_ap_req_nofail.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 4 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.VicOpt.sourceTU_fn_krb5_verify_init_creds_opt_set_ap_req_nofail.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) ∗
    PointsToAny tags g.1 (g.2.1 + 4) (.int .i32)

theorem krb5_verify_init_creds_opt_set_ap_req_nofail_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_verify_init_creds_opt") "flags" = some (0, (.typedef "krb5_flags" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_verify_init_creds_opt") "ap_req_nofail" = some (4, (.int .i32))) :
    PCMBodyValid prog cfg ext n "krb5_verify_init_creds_opt_set_ap_req_nofail" Krb5.LibKrb5Krb.VicOpt.sourceTU_fn_krb5_verify_init_creds_opt_set_ap_req_nofail (krb5_verify_init_creds_opt_set_ap_req_nofail_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibKrb5KrbVicOpt
