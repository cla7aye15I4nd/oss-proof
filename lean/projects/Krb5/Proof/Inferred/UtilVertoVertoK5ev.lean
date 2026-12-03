import Krb5.Code.src.util.verto.«verto-k5ev.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/util/verto/verto-k5ev.c`: bodies proved under an inferred footprint

`ecb_bitrev16`, `ecb_bitrev32`, `ecb_bitrev8`, `ecb_byteorder_helper`, `ecb_is_pot32`,
`ecb_is_pot64`, `ev_default_loop_uc_`, `k5ev_backend`, `k5ev_break`, `k5ev_depth`,
`k5ev_iteration`, `k5ev_loop_fork`, `k5ev_ref`, `k5ev_set_allocator`,
`k5ev_set_invoke_pending_cb`, `k5ev_set_loop_release_cb`, `k5ev_set_syserr_cb`,
`k5ev_set_userdata`, `k5ev_unref`, `k5ev_userdata`, `k5ev_version_major`, `k5ev_version_minor`,
`pendingcb`, `pri_adjust`, `wlist_add`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.UtilVertoVertoK5ev

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ecb_bitrev16`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ecb_bitrev16_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_bitrev16.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_bitrev16.retTy
  ghost := BitVec 16
  pre := fun g args =>
    ⌜args = [.int .u16 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_bitrev16.retTy rv⌝

theorem ecb_bitrev16_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ecb_bitrev16" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_bitrev16 (ecb_bitrev16_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ecb_bitrev32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ecb_bitrev32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_bitrev32.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_bitrev32.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_bitrev32.retTy rv⌝

theorem ecb_bitrev32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ecb_bitrev32" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_bitrev32 (ecb_bitrev32_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ecb_bitrev8`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ecb_bitrev8_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_bitrev8.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_bitrev8.retTy
  ghost := BitVec 8
  pre := fun g args =>
    ⌜args = [.int .u8 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_bitrev8.retTy rv⌝

theorem ecb_bitrev8_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ecb_bitrev8" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_bitrev8 (ecb_bitrev8_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ecb_byteorder_helper`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ecb_byteorder_helper_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_byteorder_helper.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_byteorder_helper.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_byteorder_helper.retTy rv⌝

theorem ecb_byteorder_helper_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ecb_byteorder_helper" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_byteorder_helper (ecb_byteorder_helper_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ecb_is_pot32`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ecb_is_pot32_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_is_pot32.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_is_pot32.retTy
  ghost := BitVec 32
  pre := fun g args =>
    ⌜args = [.int .u32 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_is_pot32.retTy rv⌝

theorem ecb_is_pot32_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ecb_is_pot32" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_is_pot32 (ecb_is_pot32_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ecb_is_pot64`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def ecb_is_pot64_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_is_pot64.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_is_pot64.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_is_pot64.retTy rv⌝

theorem ecb_is_pot64_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "ecb_is_pot64" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ecb_is_pot64 (ecb_is_pot64_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ev_default_loop_uc_`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ev_default_loop_uc__inferred_spec (tags : TypeEnv) (b0 : BlockId) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_default_loop_uc_.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_default_loop_uc_.retTy
  ghost := Frac × Val
  pre := fun g args =>
    ⌜args = []⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.structTy "ev_loop")) g.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_default_loop_uc_.retTy rv⌝ ∗
    PointsTo tags b0 0 g.1 (.ptr (.structTy "ev_loop")) g.2

theorem ev_default_loop_uc__inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b0 : BlockId}
    (hgv0 : (prog.fnStatics "ev_default_loop_uc_" ++ prog.globalEnv).lookup "k5ev_default_loop_ptr" = some (b0, (.ptr (.structTy "ev_loop")))) :
    PCMBodyValid prog cfg ext n "ev_default_loop_uc_" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_ev_default_loop_uc_ (ev_default_loop_uc__inferred_spec prog.tags b0) := by
  pcm_enter
  rcases _g with ⟨q, v0⟩
  have ⟨_heq, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at _hSt
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5ev_backend`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5ev_backend_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_backend.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_backend.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 184 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 184) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_backend.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 184) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2)

theorem k5ev_backend_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ev_loop") "backend" = some (184, (.int .i32))) :
    PCMBodyValid prog cfg ext n "k5ev_backend" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_backend (k5ev_backend_inferred_spec prog.tags) := by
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

/-- `k5ev_break`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5ev_break_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_break.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_break.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i32 g.2.2] ∧ g.2.1 + 192 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 192) (.typedef "volatile" (.typedef "sig_atomic_t" (.typedef "__sig_atomic_t" (.int .i32))))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_break.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 192) (.typedef "volatile" (.typedef "sig_atomic_t" (.typedef "__sig_atomic_t" (.int .i32))))

theorem k5ev_break_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ev_loop") "loop_done" = some (192, (.typedef "volatile" (.typedef "sig_atomic_t" (.typedef "__sig_atomic_t" (.int .i32)))))) :
    PCMBodyValid prog cfg ext n "k5ev_break" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_break (k5ev_break_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5ev_depth`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5ev_depth_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_depth.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_depth.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 728 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 728) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_depth.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 728) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)

theorem k5ev_depth_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ev_loop") "loop_depth" = some (728, (.int .u32))) :
    PCMBodyValid prog cfg ext n "k5ev_depth" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_depth (k5ev_depth_inferred_spec prog.tags) := by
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

/-- `k5ev_iteration`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5ev_iteration_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_iteration.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_iteration.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 724 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 724) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_iteration.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 724) g.2.2.1 (.int .u32) (.int .u32 g.2.2.2)

theorem k5ev_iteration_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ev_loop") "loop_count" = some (724, (.int .u32))) :
    PCMBodyValid prog cfg ext n "k5ev_iteration" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_iteration (k5ev_iteration_inferred_spec prog.tags) := by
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

/-- `k5ev_loop_fork`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5ev_loop_fork_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_loop_fork.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_loop_fork.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 308 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 308) (.int .i8)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_loop_fork.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 308) (.int .i8)

theorem k5ev_loop_fork_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ev_loop") "postfork" = some (308, (.int .i8))) :
    PCMBodyValid prog cfg ext n "k5ev_loop_fork" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_loop_fork (k5ev_loop_fork_inferred_spec prog.tags) := by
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

/-- `k5ev_ref`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5ev_ref_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ref.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ref.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 188 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.toInt + 1 ∧ g.2.2.toInt + 1 ≤ 2147483647)⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 188) (.int .i32) (.int .i32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ref.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 188) (.int .i32)

theorem k5ev_ref_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ev_loop") "activecnt" = some (188, (.int .i32))) :
    PCMBodyValid prog cfg ext n "k5ev_ref" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_ref (k5ev_ref_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5ev_set_allocator`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5ev_set_allocator_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_allocator.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_allocator.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝ ∗
    PointsToAny tags b1 0 (.fnPtr (.ptr .void) [(.ptr .void), (.int .i64)] false)
  post := fun _ _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_allocator.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.fnPtr (.ptr .void) [(.ptr .void), (.int .i64)] false)

theorem k5ev_set_allocator_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "k5ev_set_allocator" ++ prog.globalEnv).lookup "alloc" = some (b1, (.fnPtr (.ptr .void) [(.ptr .void), (.int .i64)] false))) :
    PCMBodyValid prog cfg ext n "k5ev_set_allocator" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_allocator (k5ev_set_allocator_inferred_spec prog.tags b1) := by
  pcm_enter
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with _ha0 _
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5ev_set_invoke_pending_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5ev_set_invoke_pending_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_invoke_pending_cb.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_invoke_pending_cb.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2] ∧ g.2.1 + 760 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 760) (.typedef "ev_loop_callback" (.fnPtr .void [(.ptr (.structTy "ev_loop"))] false))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_invoke_pending_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 760) (.typedef "ev_loop_callback" (.fnPtr .void [(.ptr (.structTy "ev_loop"))] false))

theorem k5ev_set_invoke_pending_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ev_loop") "invoke_cb" = some (760, (.typedef "ev_loop_callback" (.fnPtr .void [(.ptr (.structTy "ev_loop"))] false)))) :
    PCMBodyValid prog cfg ext n "k5ev_set_invoke_pending_cb" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_invoke_pending_cb (k5ev_set_invoke_pending_cb_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5ev_set_loop_release_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5ev_set_loop_release_cb_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_loop_release_cb.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_loop_release_cb.retTy
  ghost := BlockId × Nat × Val × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), g.2.2.1, g.2.2.2] ∧ g.2.1 + 752 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 744) (.fnPtr .void [(.ptr (.structTy "ev_loop"))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 752) (.fnPtr .void [(.ptr (.structTy "ev_loop"))] false)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_loop_release_cb.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 744) (.fnPtr .void [(.ptr (.structTy "ev_loop"))] false) ∗
    PointsToAny tags g.1 (g.2.1 + 752) (.fnPtr .void [(.ptr (.structTy "ev_loop"))] false)

theorem k5ev_set_loop_release_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ev_loop") "release_cb" = some (744, (.fnPtr .void [(.ptr (.structTy "ev_loop"))] false)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ev_loop") "acquire_cb" = some (752, (.fnPtr .void [(.ptr (.structTy "ev_loop"))] false))) :
    PCMBodyValid prog cfg ext n "k5ev_set_loop_release_cb" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_loop_release_cb (k5ev_set_loop_release_cb_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2⟩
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

/-- `k5ev_set_syserr_cb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5ev_set_syserr_cb_inferred_spec (tags : TypeEnv) (b1 : BlockId) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_syserr_cb.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_syserr_cb.retTy
  ghost := Val
  pre := fun g args =>
    ⌜args = [g]⌝ ∗
    PointsToAny tags b1 0 (.fnPtr .void [(.ptr (.const_ (.int .i8)))] false)
  post := fun _ _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_syserr_cb.retTy rv⌝ ∗
    PointsToAny tags b1 0 (.fnPtr .void [(.ptr (.const_ (.int .i8)))] false)

theorem k5ev_set_syserr_cb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} {b1 : BlockId}
    (hgv1 : (prog.fnStatics "k5ev_set_syserr_cb" ++ prog.globalEnv).lookup "syserr_cb" = some (b1, (.fnPtr .void [(.ptr (.const_ (.int .i8)))] false))) :
    PCMBodyValid prog cfg ext n "k5ev_set_syserr_cb" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_syserr_cb (k5ev_set_syserr_cb_inferred_spec prog.tags b1) := by
  pcm_enter
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with _ha0 _
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5ev_set_userdata`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5ev_set_userdata_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_userdata.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_userdata.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 + 736 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 736) (.ptr .void)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_userdata.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 736) (.ptr .void)

theorem k5ev_set_userdata_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ev_loop") "userdata" = some (736, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "k5ev_set_userdata" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_set_userdata (k5ev_set_userdata_inferred_spec prog.tags) := by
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

/-- `k5ev_unref`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5ev_unref_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_unref.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_unref.retTy
  ghost := BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 188 < ptrDiffLimit ∧ (-2147483648 ≤ g.2.2.toInt + -1 ∧ g.2.2.toInt + -1 ≤ 2147483647)⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 188) (.int .i32) (.int .i32 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_unref.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 188) (.int .i32)

theorem k5ev_unref_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ev_loop") "activecnt" = some (188, (.int .i32))) :
    PCMBodyValid prog cfg ext n "k5ev_unref" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_unref (k5ev_unref_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hreq0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5ev_userdata`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def k5ev_userdata_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_userdata.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_userdata.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 736 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 736) g.2.2.1 (.ptr .void) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_userdata.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 736) g.2.2.1 (.ptr .void) g.2.2.2

theorem k5ev_userdata_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ev_loop") "userdata" = some (736, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "k5ev_userdata" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_userdata (k5ev_userdata_inferred_spec prog.tags) := by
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

/-- `k5ev_version_major`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5ev_version_major_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_version_major.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_version_major.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_version_major.retTy rv⌝

theorem k5ev_version_major_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "k5ev_version_major" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_version_major (k5ev_version_major_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `k5ev_version_minor`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def k5ev_version_minor_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_version_minor.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_version_minor.retTy
  pre := fun _ args =>
    ⌜args = []⌝
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_version_minor.retTy rv⌝

theorem k5ev_version_minor_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "k5ev_version_minor" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_k5ev_version_minor (k5ev_version_minor_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `pendingcb`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def pendingcb_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_pendingcb.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_pendingcb.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int)), .int .i32 g.2.2.2.2] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_pendingcb.retTy rv⌝

theorem pendingcb_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "pendingcb" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_pendingcb (pendingcb_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, _x2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 _
  subst _ha0
  subst _ha1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `pri_adjust`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def pri_adjust_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_pri_adjust.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_pri_adjust.retTy
  ghost := BlockId × Nat × BlockId × Nat × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.2.2.1 (g.2.2.2.1 + 8) (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_pri_adjust.retTy rv⌝ ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 8) (.int .i32)

theorem pri_adjust_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ev_watcher") "priority" = some (8, (.int .i32))) :
    PCMBodyValid prog cfg ext n "pri_adjust" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_pri_adjust (pri_adjust_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0⟩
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

/-- `wlist_add`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def wlist_add_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_wlist_add.params.map (·.ty)
  retTy := Krb5.UtilVerto.VertoK5ev.sourceTU_fn_wlist_add.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 32 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 0) (.typedef "WL" (.ptr (.typedef "ev_watcher_list" (.structTy "ev_watcher_list")))) g.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 32) (.ptr (.structTy "ev_watcher_list"))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.VertoK5ev.sourceTU_fn_wlist_add.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "WL" (.ptr (.typedef "ev_watcher_list" (.structTy "ev_watcher_list")))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 32) (.ptr (.structTy "ev_watcher_list"))

theorem wlist_add_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ev_watcher_list") "next" = some (32, (.ptr (.structTy "ev_watcher_list")))) :
    PCMBodyValid prog cfg ext n "wlist_add" Krb5.UtilVerto.VertoK5ev.sourceTU_fn_wlist_add (wlist_add_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, v0⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Krb5.Proof.Inferred.UtilVertoVertoK5ev
