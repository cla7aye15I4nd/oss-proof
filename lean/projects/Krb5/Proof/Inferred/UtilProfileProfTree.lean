import Krb5.Code.src.util.profile.«prof_tree.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/util/profile/prof_tree.c`: bodies proved under an inferred footprint

`profile_get_node_name`, `profile_get_node_parent`, `profile_get_node_value`,
`profile_is_node_final`, `profile_make_node_final`, `profile_remove_node`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.UtilProfileProfTree

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `profile_get_node_name`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def profile_get_node_name_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_get_node_name.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_get_node_name.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_get_node_name.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem profile_get_node_name_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "profile_node") "name" = some (8, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "profile_get_node_name" Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_get_node_name (profile_get_node_name_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `profile_get_node_parent`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def profile_get_node_parent_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_get_node_parent.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_get_node_parent.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.1 (.ptr (.structTy "profile_node")) g.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.structTy "profile_node"))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_get_node_parent.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.2.2.1 (.ptr (.structTy "profile_node")) g.2.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.structTy "profile_node"))

theorem profile_get_node_parent_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "profile_node") "parent" = some (40, (.ptr (.structTy "profile_node")))) :
    PCMBodyValid prog cfg ext n "profile_get_node_parent" Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_get_node_parent (profile_get_node_parent_inferred_spec prog.tags) := by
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

/-- `profile_get_node_value`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def profile_get_node_value_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_get_node_value.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_get_node_value.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_get_node_value.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2

theorem profile_get_node_value_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "profile_node") "value" = some (16, (.ptr (.int .i8)))) :
    PCMBodyValid prog cfg ext n "profile_get_node_value" Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_get_node_value (profile_get_node_value_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `profile_is_node_final`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def profile_is_node_final_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_is_node_final.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_is_node_final.retTy
  ghost := BlockId × Nat × Frac × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 28 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 28) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_is_node_final.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 28) g.2.2.1 (.int .u8) (.int .u8 g.2.2.2)

theorem profile_is_node_final_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "profile_node") "final" = some (28, (.bitField (.int .u32) 1 0))) :
    PCMBodyValid prog cfg ext n "profile_is_node_final" Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_is_node_final (profile_is_node_final_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `profile_make_node_final`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def profile_make_node_final_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_make_node_final.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_make_node_final.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 8
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 28 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "errcode_t" (.int .i64)) (.int .i64 g.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 28) (.int .u8) (.int .u8 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_make_node_final.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "errcode_t" (.int .i64)) (.int .i64 g.2.2.2.1) ∗
    PointsToAny tags g.1 (g.2.1 + 28) (.int .u8)

theorem profile_make_node_final_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "profile_node") "magic" = some (0, (.typedef "errcode_t" (.int .i64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "profile_node") "final" = some (28, (.bitField (.int .u32) 1 0))) :
    PCMBodyValid prog cfg ext n "profile_make_node_final" Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_make_node_final (profile_make_node_final_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `profile_remove_node`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def profile_remove_node_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_remove_node.params.map (·.ty)
  retTy := Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_remove_node.retTy
  ghost := BlockId × Nat × Frac × BitVec 64 × BitVec 8 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "errcode_t" (.int .i64)) (.int .i64 g.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 28) (.int .u8) (.int .u8 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.structTy "profile_node")) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_remove_node.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "errcode_t" (.int .i64)) (.int .i64 g.2.2.2.1) ∗
    PointsToAny tags g.1 (g.2.1 + 28) (.int .u8) ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr (.structTy "profile_node")) g.2.2.2.2.2

theorem profile_remove_node_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "profile_node") "magic" = some (0, (.typedef "errcode_t" (.int .i64))))
    (hfl1 : fieldLayout? prog.tags (.structTy "profile_node") "parent" = some (40, (.ptr (.structTy "profile_node"))))
    (hfl2 : fieldLayout? prog.tags (.structTy "profile_node") "deleted" = some (28, (.bitField (.int .u32) 1 1))) :
    PCMBodyValid prog cfg ext n "profile_remove_node" Krb5.UtilProfile.ProfTree.sourceTU_fn_profile_remove_node (profile_remove_node_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v2, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.UtilProfileProfTree
