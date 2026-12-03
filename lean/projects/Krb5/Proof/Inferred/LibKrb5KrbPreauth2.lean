import Krb5.Code.src.lib.krb5.krb.«preauth2.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/krb/preauth2.c`: bodies proved under an inferred footprint

`disable_fallback`, `fast_armor`, `pa_type_allowed`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5KrbPreauth2

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `disable_fallback`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def disable_fallback_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_disable_fallback.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_disable_fallback.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 520 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 512) g.2.2.2.2.1 (.typedef "krb5_preauthtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 520) (.typedef "krb5_preauthtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_disable_fallback.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 512) g.2.2.2.2.1 (.typedef "krb5_preauthtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2.2) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 520) (.typedef "krb5_preauthtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))

theorem disable_fallback_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_init_creds_context") "allowed_preauth_type" = some (520, (.typedef "krb5_preauthtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_krb5_init_creds_context") "current_preauth_type" = some (512, (.typedef "krb5_preauthtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "disable_fallback" Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_disable_fallback (disable_fallback_inferred_spec prog.tags) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `fast_armor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def fast_armor_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_fast_armor.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_fast_armor.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 368 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 368) g.2.2.2.2.2.2.1 (.ptr (.structTy "krb5int_fast_request_state")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 128) g.2.2.2.2.2.2.1 (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))) g.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_fast_armor.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 368) g.2.2.2.2.2.2.1 (.ptr (.structTy "krb5int_fast_request_state")) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 128) g.2.2.2.2.2.2.1 (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))) g.2.2.2.2.2.2.2

theorem fast_armor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_init_creds_context") "fast_state" = some (368, (.ptr (.structTy "krb5int_fast_request_state"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "krb5int_fast_request_state") "armor_key" = some (128, (.ptr (.typedef "krb5_keyblock" (.structTy "_krb5_keyblock"))))) :
    PCMBodyValid prog cfg ext n "fast_armor" Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_fast_armor (fast_armor_inferred_spec prog.tags) := by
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

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `pa_type_allowed`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def pa_type_allowed_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_pa_type_allowed.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_pa_type_allowed.retTy
  ghost := BlockId × Nat × BitVec 32 × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1] ∧ g.2.1 + 520 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 520) g.2.2.2.1 (.typedef "krb5_preauthtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_pa_type_allowed.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 520) g.2.2.2.1 (.typedef "krb5_preauthtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))) (.int .i32 g.2.2.2.2)

theorem pa_type_allowed_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_init_creds_context") "allowed_preauth_type" = some (520, (.typedef "krb5_preauthtype" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))) :
    PCMBodyValid prog cfg ext n "pa_type_allowed" Krb5.LibKrb5Krb.Preauth2.sourceTU_fn_pa_type_allowed (pa_type_allowed_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibKrb5KrbPreauth2
