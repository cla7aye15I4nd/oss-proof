import Krb5.Code.src.lib.kdb.«kdb5.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/kdb/kdb5.c`: bodies proved under an inferred footprint

`krb5_db_get_context`, `krb5_db_mkey_list_alias`, `krb5_db_set_context`, `logging`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKdbKdb5

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_db_get_context`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_db_get_context_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKdb.Kdb5.sourceTU_fn_krb5_db_get_context.params.map (·.ty)
  retTy := Krb5.LibKdb.Kdb5.sourceTU_fn_krb5_db_get_context.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.2.2.1 (.ptr (.typedef "kdb5_dal_handle" (.structTy "_kdb5_dal_handle"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr .void) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKdb.Kdb5.sourceTU_fn_krb5_db_get_context.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.2.2.1 (.ptr (.typedef "kdb5_dal_handle" (.structTy "_kdb5_dal_handle"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr .void) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) g.2.2.2.2.2.2.1 (.ptr .void) g.2.2.2.2.2.2.2

theorem krb5_db_get_context_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "dal_handle" = some (56, (.ptr (.typedef "kdb5_dal_handle" (.structTy "_kdb5_dal_handle")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_kdb5_dal_handle") "db_context" = some (0, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "krb5_db_get_context" Krb5.LibKdb.Kdb5.sourceTU_fn_krb5_db_get_context (krb5_db_get_context_inferred_spec prog.tags) := by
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

/-- `krb5_db_mkey_list_alias`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_db_mkey_list_alias_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKdb.Kdb5.sourceTU_fn_krb5_db_mkey_list_alias.params.map (·.ty)
  retTy := Krb5.LibKdb.Kdb5.sourceTU_fn_krb5_db_mkey_list_alias.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit ∧ g.2.2.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.1 (.ptr (.typedef "kdb5_dal_handle" (.structTy "_kdb5_dal_handle"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "krb5_keylist_node" (.structTy "_krb5_keylist_node"))) g.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKdb.Kdb5.sourceTU_fn_krb5_db_mkey_list_alias.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.1 (.ptr (.typedef "kdb5_dal_handle" (.structTy "_kdb5_dal_handle"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 16) g.2.2.2.2.1 (.ptr (.typedef "krb5_keylist_node" (.structTy "_krb5_keylist_node"))) g.2.2.2.2.2

theorem krb5_db_mkey_list_alias_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "dal_handle" = some (56, (.ptr (.typedef "kdb5_dal_handle" (.structTy "_kdb5_dal_handle")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_kdb5_dal_handle") "master_keylist" = some (16, (.ptr (.typedef "krb5_keylist_node" (.structTy "_krb5_keylist_node"))))) :
    PCMBodyValid prog cfg ext n "krb5_db_mkey_list_alias" Krb5.LibKdb.Kdb5.sourceTU_fn_krb5_db_mkey_list_alias (krb5_db_mkey_list_alias_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `krb5_db_set_context`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def krb5_db_set_context_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKdb.Kdb5.sourceTU_fn_krb5_db_set_context.params.map (·.ty)
  retTy := Krb5.LibKdb.Kdb5.sourceTU_fn_krb5_db_set_context.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit ∧ g.2.2.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.2.2 (.ptr (.typedef "kdb5_dal_handle" (.structTy "_kdb5_dal_handle"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKdb.Kdb5.sourceTU_fn_krb5_db_set_context.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.2.2.2.2 (.ptr (.typedef "kdb5_dal_handle" (.structTy "_kdb5_dal_handle"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 0) (.ptr .void)

theorem krb5_db_set_context_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "dal_handle" = some (56, (.ptr (.typedef "kdb5_dal_handle" (.structTy "_kdb5_dal_handle")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_kdb5_dal_handle") "db_context" = some (0, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "krb5_db_set_context" Krb5.LibKdb.Kdb5.sourceTU_fn_krb5_db_set_context (krb5_db_set_context_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q⟩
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

/-- `logging`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def logging_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKdb.Kdb5.sourceTU_fn_logging.params.map (·.ty)
  retTy := Krb5.LibKdb.Kdb5.sourceTU_fn_logging.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 176 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 176) g.2.2.2.2.1 (.ptr (.structTy "_kdb_log_context")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "iprop_role" (.enumTy "iprop_role" true)) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "kdb_hlog_t" (.structTy "kdb_hlog"))) g.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKdb.Kdb5.sourceTU_fn_logging.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 176) g.2.2.2.2.1 (.ptr (.structTy "_kdb_log_context")) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "iprop_role" (.enumTy "iprop_role" true)) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 8) g.2.2.2.2.1 (.ptr (.typedef "kdb_hlog_t" (.structTy "kdb_hlog"))) g.2.2.2.2.2.2

theorem logging_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_krb5_context") "kdblog_context" = some (176, (.ptr (.structTy "_kdb_log_context"))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_kdb_log_context") "iproprole" = some (0, (.typedef "iprop_role" (.enumTy "iprop_role" true))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_kdb_log_context") "ulog" = some (8, (.ptr (.typedef "kdb_hlog_t" (.structTy "kdb_hlog")))))
    (hen0 : enumConst? prog.tags "IPROP_PRIMARY" = some 1)
    (hgl0 : (prog.fnStatics "logging" ++ prog.globalEnv).lookup "IPROP_PRIMARY" = none) :
    PCMBodyValid prog cfg ext n "logging" Krb5.LibKdb.Kdb5.sourceTU_fn_logging (logging_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibKdbKdb5
