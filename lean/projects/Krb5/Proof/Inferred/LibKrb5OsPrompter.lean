import Krb5.Code.src.lib.krb5.os.«prompter.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/krb5/os/prompter.c`: bodies proved under an inferred footprint

`intrfunc`, `k5_set_prompt_types`, `krb5_get_prompt_types`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKrb5OsPrompter

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `intrfunc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def intrfunc_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Os.Prompter.sourceTU_fn_intrfunc.params.map (·.ty)
  retTy := Krb5.LibKrb5Os.Prompter.sourceTU_fn_intrfunc.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .i32 g]⌝ ∗
    PointsToAny tags b1 0 (.typedef "volatile" (.int .i32))
  post := fun _ _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Os.Prompter.sourceTU_fn_intrfunc.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.typedef "volatile" (.int .i32))

theorem intrfunc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "intrfunc" ++ prog.globalEnv).lookup "got_int" = some (b1, (.typedef "volatile" (.int .i32)))) :
    PCMBodyValid prog cfg ext n "intrfunc" Krb5.LibKrb5Os.Prompter.sourceTU_fn_intrfunc (intrfunc_inferred_spec prog.tags b1) := by
  pcm_enter
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with _ha0 _
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5_set_prompt_types`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5_set_prompt_types_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Os.Prompter.sourceTU_fn_k5_set_prompt_types.params.map (·.ty)
  retTy := Krb5.LibKrb5Os.Prompter.sourceTU_fn_k5_set_prompt_types.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.ptr (.typedef "krb5_prompt_type" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Os.Prompter.sourceTU_fn_k5_set_prompt_types.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 88) (.ptr (.typedef "krb5_prompt_type" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32))))))

theorem k5_set_prompt_types_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "prompt_types" = some (88, (.ptr (.typedef "krb5_prompt_type" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))) :
    PCMBodyValid prog cfg ext n "k5_set_prompt_types" Krb5.LibKrb5Os.Prompter.sourceTU_fn_k5_set_prompt_types (k5_set_prompt_types_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1⟩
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

/-- `krb5_get_prompt_types`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_get_prompt_types_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKrb5Os.Prompter.sourceTU_fn_krb5_get_prompt_types.params.map (·.ty)
  retTy := Krb5.LibKrb5Os.Prompter.sourceTU_fn_krb5_get_prompt_types.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.ptr (.typedef "krb5_prompt_type" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKrb5Os.Prompter.sourceTU_fn_krb5_get_prompt_types.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 88) g.2.2.1 (.ptr (.typedef "krb5_prompt_type" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))) g.2.2.2

theorem krb5_get_prompt_types_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "prompt_types" = some (88, (.ptr (.typedef "krb5_prompt_type" (.typedef "krb5_int32" (.typedef "int32_t" (.typedef "__int32_t" (.int .i32)))))))) :
    PCMBodyValid prog cfg ext n "krb5_get_prompt_types" Krb5.LibKrb5Os.Prompter.sourceTU_fn_krb5_get_prompt_types (krb5_get_prompt_types_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibKrb5OsPrompter
