import OpenLDAP.Code.libraries.libldap.«tpool.c»
import SepLogic.PCM.AutoSegment

/-!
# `libraries/libldap/tpool.c`: bodies proved under an inferred footprint

`ldap_pvt_thread_pool_pausequery`, `ldap_pvt_thread_pool_pausing`, `ldap_pvt_thread_pool_tid`,
`no_task`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`OpenLDAP/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace OpenLDAP.Proof.Inferred.LibldapTpool

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ldap_pvt_thread_pool_pausequery`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ldap_pvt_thread_pool_pausequery_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_pausequery.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_pausequery.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 168 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 168) g.2.2.2.2.1 (.typedef "volatile" (.typedef "sig_atomic_t" (.typedef "__sig_atomic_t" (.int .i32)))) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_pausequery.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 168) g.2.2.2.2.1 (.typedef "volatile" (.typedef "sig_atomic_t" (.typedef "__sig_atomic_t" (.int .i32)))) (.int .i32 g.2.2.2.2.2)

theorem ldap_pvt_thread_pool_pausequery_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ldap_int_thread_pool_s") "ltp_pause" = some (168, (.typedef "volatile" (.typedef "sig_atomic_t" (.typedef "__sig_atomic_t" (.int .i32)))))) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_pool_pausequery" OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_pausequery (ldap_pvt_thread_pool_pausequery_inferred_spec prog.tags) := by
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

/-- `ldap_pvt_thread_pool_pausing`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ldap_pvt_thread_pool_pausing_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_pausing.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_pausing.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 168 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 168) g.2.2.2.2.1 (.typedef "volatile" (.typedef "sig_atomic_t" (.typedef "__sig_atomic_t" (.int .i32)))) (.int .i32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_pausing.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "ldap_pvt_thread_pool_t" (.typedef "ldap_int_thread_pool_t" (.ptr (.structTy "ldap_int_thread_pool_s")))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 168) g.2.2.2.2.1 (.typedef "volatile" (.typedef "sig_atomic_t" (.typedef "__sig_atomic_t" (.int .i32)))) (.int .i32 g.2.2.2.2.2)

theorem ldap_pvt_thread_pool_pausing_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ldap_int_thread_pool_s") "ltp_pause" = some (168, (.typedef "volatile" (.typedef "sig_atomic_t" (.typedef "__sig_atomic_t" (.int .i32)))))) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_pool_pausing" OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_pausing (ldap_pvt_thread_pool_pausing_inferred_spec prog.tags) := by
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

/-- `ldap_pvt_thread_pool_tid`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ldap_pvt_thread_pool_tid_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_tid.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_tid.retTy
  ghost := BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "ldap_pvt_thread_t" (.typedef "ldap_int_thread_t" (.typedef "pthread_t" (.int .u64)))) (.int .u64 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_tid.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "ldap_pvt_thread_t" (.typedef "ldap_int_thread_t" (.typedef "pthread_t" (.int .u64)))) (.int .u64 g.2.2.2)

theorem ldap_pvt_thread_pool_tid_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ldap_int_thread_userctx_s") "ltu_id" = some (8, (.typedef "ldap_pvt_thread_t" (.typedef "ldap_int_thread_t" (.typedef "pthread_t" (.int .u64)))))) :
    PCMBodyValid prog cfg ext n "ldap_pvt_thread_pool_tid" OpenLDAP.Libldap.Tpool.sourceTU_fn_ldap_pvt_thread_pool_tid (ldap_pvt_thread_pool_tid_inferred_spec prog.tags) := by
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

/-- `no_task`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def no_task_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := OpenLDAP.Libldap.Tpool.sourceTU_fn_no_task.params.map (·.ty)
  retTy := OpenLDAP.Libldap.Tpool.sourceTU_fn_no_task.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon OpenLDAP.Libldap.Tpool.sourceTU_fn_no_task.retTy rv⌝

theorem no_task_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "no_task" OpenLDAP.Libldap.Tpool.sourceTU_fn_no_task (no_task_inferred_spec prog.tags) := by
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

end OpenLDAP.Proof.Inferred.LibldapTpool
