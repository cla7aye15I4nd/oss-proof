import Krb5.Code.src.lib.kadm5.clnt.«client_init.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/lib/kadm5/clnt/client_init.c`: bodies proved under an inferred footprint

`_kadm5_check_handle`, `kadm5_flush`, `kadm5_init_iprop`, `kadm5_lock`, `kadm5_unlock`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.LibKadm5ClntClientInit

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `_kadm5_check_handle`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def _kadm5_check_handle_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn__kadm5_check_handle.params.map (·.ty)
  retTy := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn__kadm5_check_handle.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32 × BitVec 32 × Val × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 240 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "CLIENT" (.structTy "CLIENT"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 240) g.2.2.1 (.ptr (.structTy "_kadm5_server_handle_t")) g.2.2.2.2.2.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn__kadm5_check_handle.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 4) g.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32)))) (.int .u32 g.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.ptr (.int .i8)) g.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 32) g.2.2.1 (.ptr (.typedef "CLIENT" (.structTy "CLIENT"))) g.2.2.2.2.2.2.2.1 ∗
    PointsTo tags g.1 (g.2.1 + 240) g.2.2.1 (.ptr (.structTy "_kadm5_server_handle_t")) g.2.2.2.2.2.2.2.2

theorem _kadm5_check_handle_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "magic_number" = some (0, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "struct_version" = some (4, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "api_version" = some (8, (.typedef "krb5_ui_4" (.typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))))))
    (hfl3 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "clnt" = some (32, (.ptr (.typedef "CLIENT" (.structTy "CLIENT")))))
    (hfl4 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "cache_name" = some (16, (.ptr (.int .i8))))
    (hfl5 : fieldLayout? prog.tags (.structTy "_kadm5_server_handle_t") "lhandle" = some (240, (.ptr (.structTy "_kadm5_server_handle_t")))) :
    PCMBodyValid prog cfg ext n "_kadm5_check_handle" Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn__kadm5_check_handle (_kadm5_check_handle_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0, v1, v2, v4, v3, v5⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `kadm5_flush`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kadm5_flush_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_flush.params.map (·.ty)
  retTy := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_flush.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_flush.retTy rv⌝

theorem kadm5_flush_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "kadm5_flush" Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_flush (kadm5_flush_inferred_spec prog.tags) := by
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

/-- `kadm5_init_iprop`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kadm5_init_iprop_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_iprop.params.map (·.ty)
  retTy := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_iprop.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_iprop.retTy rv⌝

theorem kadm5_init_iprop_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "kadm5_init_iprop" Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_init_iprop (kadm5_init_iprop_inferred_spec prog.tags) := by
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

/-- `kadm5_lock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kadm5_lock_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_lock.params.map (·.ty)
  retTy := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_lock.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_lock.retTy rv⌝

theorem kadm5_lock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "kadm5_lock" Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_lock (kadm5_lock_inferred_spec prog.tags) := by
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

/-- `kadm5_unlock`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def kadm5_unlock_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_unlock.params.map (·.ty)
  retTy := Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_unlock.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_unlock.retTy rv⌝

theorem kadm5_unlock_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "kadm5_unlock" Krb5.LibKadm5Clnt.ClientInit.sourceTU_fn_kadm5_unlock (kadm5_unlock_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.LibKadm5ClntClientInit
