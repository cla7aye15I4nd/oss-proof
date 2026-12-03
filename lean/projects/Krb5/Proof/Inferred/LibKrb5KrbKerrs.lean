import Krb5.Code.src.lib.krb5.krb.«kerrs.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/krb/kerrs.c`: bodies proved under an inferred footprint

`k5_change_error_message_code`, `k5_save_ctx_error`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5KrbKerrs

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_change_error_message_code`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_change_error_message_code_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_k5_change_error_message_code.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_k5_change_error_message_code.retTy
  ghost := BlockId × Nat × BitVec 32 × BitVec 32 × Frac × BitVec 64 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .int .i32 g.2.2.2.1] ∧ g.2.1 + 160 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 152) (.int .i64) (.int .i64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_k5_change_error_message_code.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 152) (.int .i64) ∗
    PointsTo tags g.1 (g.2.1 + 160) g.2.2.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2

theorem k5_change_error_message_code_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "err" = some (152, (.structTy "errinfo")))
    (hfl1 : fieldLayout? prog.tags (.structTy "errinfo") "msg" = some (8, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "errinfo") "code" = some (0, (.int .i64))) :
    PCMBodyValid prog cfg ext n "k5_change_error_message_code" Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_k5_change_error_message_code (k5_change_error_message_code_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, q, v1, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_save_ctx_error`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5_save_ctx_error_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_k5_save_ctx_error.params.map (·.ty)
  retTy := Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_k5_save_ctx_error.retTy
  ghost := BlockId × Nat × BitVec 32 × BlockId × Nat × BitVec 64 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2.1, .ptr g.2.2.2.1 (Int64.ofInt (g.2.2.2.2.1 : Int))] ∧ g.2.1 + 160 < ptrDiffLimit ∧ g.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 152) (.int .i64) (.int .i64 g.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 160) (.ptr (.int .i8)) g.2.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 0) (.int .i64) ∗
    PointsToAny tags g.2.2.2.1 (g.2.2.2.2.1 + 8) (.ptr (.int .i8))
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_k5_save_ctx_error.retTy rv⌝

theorem k5_save_ctx_error_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "errinfo") "code" = some (0, (.int .i64)))
    (hfl1 : fieldLayout? prog.tags (.structTy "errinfo") "msg" = some (8, (.ptr (.int .i8))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_krb5_context") "err" = some (152, (.structTy "errinfo"))) :
    PCMBodyValid prog cfg ext n "k5_save_ctx_error" Krb5.LibKrb5Krb.Kerrs.sourceTU_fn_k5_save_ctx_error (k5_save_ctx_error_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, b2, o2, v2, v3⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha2
  pcm_run

end

end Krb5.Proof.Inferred.LibKrb5KrbKerrs
