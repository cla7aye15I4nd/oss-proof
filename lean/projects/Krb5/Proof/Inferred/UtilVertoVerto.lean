import Krb5.Code.src.util.verto.«verto.c»
import SepLogic.PCM.AutoSegment

/-!
# `src/util/verto/verto.c`: bodies proved under an inferred footprint

`push_ev`, `signal_ignore`, `verto_get_ctx`, `verto_get_fd`, `verto_get_fd_state`,
`verto_get_flags`, `verto_get_interval`, `verto_get_private`, `verto_get_proc`,
`verto_get_proc_status`, `verto_get_signal`, `verto_get_supported_types`, `verto_get_type`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Krb5/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Krb5.Proof.Inferred.UtilVertoVerto

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `push_ev`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def push_ev_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.Verto.sourceTU_fn_push_ev.params.map (·.ty)
  retTy := Krb5.UtilVerto.Verto.sourceTU_fn_push_ev.retTy
  ghost := BlockId × Nat × BlockId × Nat × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 24 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 24) (.ptr (.typedef "verto_ev" (.structTy "verto_ev"))) g.2.2.2.2 ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "verto_ev" (.structTy "verto_ev")))
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.Verto.sourceTU_fn_push_ev.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.ptr (.typedef "verto_ev" (.structTy "verto_ev"))) ∗
    PointsToAny tags g.2.2.1 (g.2.2.2.1 + 0) (.ptr (.typedef "verto_ev" (.structTy "verto_ev")))

theorem push_ev_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "verto_ctx") "events" = some (24, (.ptr (.typedef "verto_ev" (.structTy "verto_ev")))))
    (hfl1 : fieldLayout? prog.tags (.structTy "verto_ev") "next" = some (0, (.ptr (.typedef "verto_ev" (.structTy "verto_ev"))))) :
    PCMBodyValid prog cfg ext n "push_ev" Krb5.UtilVerto.Verto.sourceTU_fn_push_ev (push_ev_inferred_spec prog.tags) := by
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

/-- `signal_ignore`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def signal_ignore_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.Verto.sourceTU_fn_signal_ignore.params.map (·.ty)
  retTy := Krb5.UtilVerto.Verto.sourceTU_fn_signal_ignore.retTy
  ghost := BlockId × Nat × BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2 < ptrDiffLimit⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Krb5.UtilVerto.Verto.sourceTU_fn_signal_ignore.retTy rv⌝

theorem signal_ignore_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "signal_ignore" Krb5.UtilVerto.Verto.sourceTU_fn_signal_ignore (signal_ignore_inferred_spec prog.tags) := by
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

/-- `verto_get_ctx`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def verto_get_ctx_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_ctx.params.map (·.ty)
  retTy := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_ctx.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "verto_ctx" (.structTy "verto_ctx"))) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_ctx.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 8) g.2.2.1 (.ptr (.typedef "verto_ctx" (.structTy "verto_ctx"))) g.2.2.2

theorem verto_get_ctx_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "verto_ev") "ctx" = some (8, (.ptr (.typedef "verto_ctx" (.structTy "verto_ctx"))))) :
    PCMBodyValid prog cfg ext n "verto_get_ctx" Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_ctx (verto_get_ctx_inferred_spec prog.tags) := by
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

/-- `verto_get_fd`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def verto_get_fd_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_fd.params.map (·.ty)
  retTy := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_fd.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "verto_ev_type" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_fd.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "verto_ev_type" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)

theorem verto_get_fd_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "verto_ev") "type" = some (16, (.typedef "verto_ev_type" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "verto_ev") "option" = some (80, (.anonUnion [("io", (.typedef "verto_io" (.anonStruct [("fd", (.int .i32)), ("state", (.typedef "verto_ev_flag" (.int .u32)))]))), ("signal", (.int .i32)), ("interval", (.typedef "time_t" (.typedef "__time_t" (.int .i64)))), ("child", (.typedef "verto_child" (.anonStruct [("proc", (.typedef "verto_proc" (.typedef "pid_t" (.typedef "__pid_t" (.int .i32))))), ("status", (.typedef "verto_proc_status" (.int .i32)))])))])))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("fd", (.int .i32)), ("state", (.typedef "verto_ev_flag" (.int .u32)))]) "fd" = some (0, (.int .i32)))
    (hen0 : enumConst? prog.tags "VERTO_EV_TYPE_IO" = some 1)
    (hgl0 : (prog.fnStatics "verto_get_fd" ++ prog.globalEnv).lookup "VERTO_EV_TYPE_IO" = none) :
    PCMBodyValid prog cfg ext n "verto_get_fd" Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_fd (verto_get_fd_inferred_spec prog.tags) := by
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

/-- `verto_get_fd_state`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def verto_get_fd_state_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_fd_state.params.map (·.ty)
  retTy := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_fd_state.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 84 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 84) g.2.2.1 (.typedef "verto_ev_flag" (.int .u32)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_fd_state.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 84) g.2.2.1 (.typedef "verto_ev_flag" (.int .u32)) (.int .u32 g.2.2.2)

theorem verto_get_fd_state_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "verto_ev") "option" = some (80, (.anonUnion [("io", (.typedef "verto_io" (.anonStruct [("fd", (.int .i32)), ("state", (.typedef "verto_ev_flag" (.int .u32)))]))), ("signal", (.int .i32)), ("interval", (.typedef "time_t" (.typedef "__time_t" (.int .i64)))), ("child", (.typedef "verto_child" (.anonStruct [("proc", (.typedef "verto_proc" (.typedef "pid_t" (.typedef "__pid_t" (.int .i32))))), ("status", (.typedef "verto_proc_status" (.int .i32)))])))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("fd", (.int .i32)), ("state", (.typedef "verto_ev_flag" (.int .u32)))]) "state" = some (4, (.typedef "verto_ev_flag" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "verto_get_fd_state" Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_fd_state (verto_get_fd_state_inferred_spec prog.tags) := by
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

/-- `verto_get_flags`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def verto_get_flags_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_flags.params.map (·.ty)
  retTy := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_flags.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 56 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.typedef "verto_ev_flag" (.int .u32)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_flags.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 56) g.2.2.1 (.typedef "verto_ev_flag" (.int .u32)) (.int .u32 g.2.2.2)

theorem verto_get_flags_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "verto_ev") "flags" = some (56, (.typedef "verto_ev_flag" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "verto_get_flags" Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_flags (verto_get_flags_inferred_spec prog.tags) := by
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

/-- `verto_get_interval`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def verto_get_interval_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_interval.params.map (·.ty)
  retTy := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_interval.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "verto_ev_type" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.typedef "time_t" (.typedef "__time_t" (.int .i64))) (.int .i64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_interval.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "verto_ev_type" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.typedef "time_t" (.typedef "__time_t" (.int .i64))) (.int .i64 g.2.2.2.2)

theorem verto_get_interval_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "verto_ev") "type" = some (16, (.typedef "verto_ev_type" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "verto_ev") "option" = some (80, (.anonUnion [("io", (.typedef "verto_io" (.anonStruct [("fd", (.int .i32)), ("state", (.typedef "verto_ev_flag" (.int .u32)))]))), ("signal", (.int .i32)), ("interval", (.typedef "time_t" (.typedef "__time_t" (.int .i64)))), ("child", (.typedef "verto_child" (.anonStruct [("proc", (.typedef "verto_proc" (.typedef "pid_t" (.typedef "__pid_t" (.int .i32))))), ("status", (.typedef "verto_proc_status" (.int .i32)))])))])))
    (hfl2 : fieldLayout? prog.tags (.anonUnion [("io", (.typedef "verto_io" (.anonStruct [("fd", (.int .i32)), ("state", (.typedef "verto_ev_flag" (.int .u32)))]))), ("signal", (.int .i32)), ("interval", (.typedef "time_t" (.typedef "__time_t" (.int .i64)))), ("child", (.typedef "verto_child" (.anonStruct [("proc", (.typedef "verto_proc" (.typedef "pid_t" (.typedef "__pid_t" (.int .i32))))), ("status", (.typedef "verto_proc_status" (.int .i32)))])))]) "interval" = some (0, (.typedef "time_t" (.typedef "__time_t" (.int .i64)))))
    (hen0 : enumConst? prog.tags "VERTO_EV_TYPE_TIMEOUT" = some 2)
    (hgl0 : (prog.fnStatics "verto_get_interval" ++ prog.globalEnv).lookup "VERTO_EV_TYPE_TIMEOUT" = none) :
    PCMBodyValid prog cfg ext n "verto_get_interval" Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_interval (verto_get_interval_inferred_spec prog.tags) := by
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

/-- `verto_get_private`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def verto_get_private_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_private.params.map (·.ty)
  retTy := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_private.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 40 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr .void) g.2.2.2
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_private.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 40) g.2.2.1 (.ptr .void) g.2.2.2

theorem verto_get_private_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "verto_ev") "priv" = some (40, (.ptr .void))) :
    PCMBodyValid prog cfg ext n "verto_get_private" Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_private (verto_get_private_inferred_spec prog.tags) := by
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

/-- `verto_get_proc`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def verto_get_proc_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_proc.params.map (·.ty)
  retTy := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_proc.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "verto_ev_type" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.typedef "verto_proc" (.typedef "pid_t" (.typedef "__pid_t" (.int .i32)))) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_proc.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "verto_ev_type" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.typedef "verto_proc" (.typedef "pid_t" (.typedef "__pid_t" (.int .i32)))) (.int .i32 g.2.2.2.2)

theorem verto_get_proc_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "verto_ev") "type" = some (16, (.typedef "verto_ev_type" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "verto_ev") "option" = some (80, (.anonUnion [("io", (.typedef "verto_io" (.anonStruct [("fd", (.int .i32)), ("state", (.typedef "verto_ev_flag" (.int .u32)))]))), ("signal", (.int .i32)), ("interval", (.typedef "time_t" (.typedef "__time_t" (.int .i64)))), ("child", (.typedef "verto_child" (.anonStruct [("proc", (.typedef "verto_proc" (.typedef "pid_t" (.typedef "__pid_t" (.int .i32))))), ("status", (.typedef "verto_proc_status" (.int .i32)))])))])))
    (hfl2 : fieldLayout? prog.tags (.anonStruct [("proc", (.typedef "verto_proc" (.typedef "pid_t" (.typedef "__pid_t" (.int .i32))))), ("status", (.typedef "verto_proc_status" (.int .i32)))]) "proc" = some (0, (.typedef "verto_proc" (.typedef "pid_t" (.typedef "__pid_t" (.int .i32))))))
    (hen0 : enumConst? prog.tags "VERTO_EV_TYPE_CHILD" = some 16)
    (hgl0 : (prog.fnStatics "verto_get_proc" ++ prog.globalEnv).lookup "VERTO_EV_TYPE_CHILD" = none) :
    PCMBodyValid prog cfg ext n "verto_get_proc" Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_proc (verto_get_proc_inferred_spec prog.tags) := by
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

/-- `verto_get_proc_status`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def verto_get_proc_status_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_proc_status.params.map (·.ty)
  retTy := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_proc_status.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 84 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 84) g.2.2.1 (.typedef "verto_proc_status" (.int .i32)) (.int .i32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_proc_status.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 84) g.2.2.1 (.typedef "verto_proc_status" (.int .i32)) (.int .i32 g.2.2.2)

theorem verto_get_proc_status_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "verto_ev") "option" = some (80, (.anonUnion [("io", (.typedef "verto_io" (.anonStruct [("fd", (.int .i32)), ("state", (.typedef "verto_ev_flag" (.int .u32)))]))), ("signal", (.int .i32)), ("interval", (.typedef "time_t" (.typedef "__time_t" (.int .i64)))), ("child", (.typedef "verto_child" (.anonStruct [("proc", (.typedef "verto_proc" (.typedef "pid_t" (.typedef "__pid_t" (.int .i32))))), ("status", (.typedef "verto_proc_status" (.int .i32)))])))])))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("proc", (.typedef "verto_proc" (.typedef "pid_t" (.typedef "__pid_t" (.int .i32))))), ("status", (.typedef "verto_proc_status" (.int .i32)))]) "status" = some (4, (.typedef "verto_proc_status" (.int .i32)))) :
    PCMBodyValid prog cfg ext n "verto_get_proc_status" Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_proc_status (verto_get_proc_status_inferred_spec prog.tags) := by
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

/-- `verto_get_signal`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def verto_get_signal_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_signal.params.map (·.ty)
  retTy := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_signal.retTy
  ghost := BlockId × Nat × Frac × BitVec 32 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 80 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "verto_ev_type" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_signal.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "verto_ev_type" (.int .u32)) (.int .u32 g.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 80) g.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2)

theorem verto_get_signal_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "verto_ev") "type" = some (16, (.typedef "verto_ev_type" (.int .u32))))
    (hfl1 : fieldLayout? prog.tags (.structTy "verto_ev") "option" = some (80, (.anonUnion [("io", (.typedef "verto_io" (.anonStruct [("fd", (.int .i32)), ("state", (.typedef "verto_ev_flag" (.int .u32)))]))), ("signal", (.int .i32)), ("interval", (.typedef "time_t" (.typedef "__time_t" (.int .i64)))), ("child", (.typedef "verto_child" (.anonStruct [("proc", (.typedef "verto_proc" (.typedef "pid_t" (.typedef "__pid_t" (.int .i32))))), ("status", (.typedef "verto_proc_status" (.int .i32)))])))])))
    (hfl2 : fieldLayout? prog.tags (.anonUnion [("io", (.typedef "verto_io" (.anonStruct [("fd", (.int .i32)), ("state", (.typedef "verto_ev_flag" (.int .u32)))]))), ("signal", (.int .i32)), ("interval", (.typedef "time_t" (.typedef "__time_t" (.int .i64)))), ("child", (.typedef "verto_child" (.anonStruct [("proc", (.typedef "verto_proc" (.typedef "pid_t" (.typedef "__pid_t" (.int .i32))))), ("status", (.typedef "verto_proc_status" (.int .i32)))])))]) "signal" = some (0, (.int .i32)))
    (hen0 : enumConst? prog.tags "VERTO_EV_TYPE_SIGNAL" = some 8)
    (hgl0 : (prog.fnStatics "verto_get_signal" ++ prog.globalEnv).lookup "VERTO_EV_TYPE_SIGNAL" = none) :
    PCMBodyValid prog cfg ext n "verto_get_signal" Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_signal (verto_get_signal_inferred_spec prog.tags) := by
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

/-- `verto_get_supported_types`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def verto_get_supported_types_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_supported_types.params.map (·.ty)
  retTy := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_supported_types.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit ∧ g.2.2.2.1 + 24 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.const_ (.typedef "verto_module" (.anonStruct [("vers", (.int .u32)), ("name", (.ptr (.const_ (.int .i8)))), ("symb", (.ptr (.const_ (.int .i8)))), ("types", (.typedef "verto_ev_type" (.int .u32))), ("funcs", (.ptr (.typedef "verto_ctx_funcs" (.anonStruct [("ctx_new", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] true)), ("ctx_default", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] true)), ("ctx_free", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run_once", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_break", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_reinitialize", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_set_flags", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false)), ("ctx_add", (.fnPtr (.ptr (.typedef "verto_mod_ev" .void)) [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_ev_flag" (.int .u32)))] false)), ("ctx_del", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false))]))))])))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "verto_ev_type" (.int .u32)) (.int .u32 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_supported_types.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.2.2.1 (.ptr (.const_ (.typedef "verto_module" (.anonStruct [("vers", (.int .u32)), ("name", (.ptr (.const_ (.int .i8)))), ("symb", (.ptr (.const_ (.int .i8)))), ("types", (.typedef "verto_ev_type" (.int .u32))), ("funcs", (.ptr (.typedef "verto_ctx_funcs" (.anonStruct [("ctx_new", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] true)), ("ctx_default", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] true)), ("ctx_free", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run_once", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_break", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_reinitialize", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_set_flags", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false)), ("ctx_add", (.fnPtr (.ptr (.typedef "verto_mod_ev" .void)) [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_ev_flag" (.int .u32)))] false)), ("ctx_del", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false))]))))])))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 24) g.2.2.2.2.1 (.typedef "verto_ev_type" (.int .u32)) (.int .u32 g.2.2.2.2.2)

theorem verto_get_supported_types_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "verto_ctx") "module" = some (16, (.ptr (.const_ (.typedef "verto_module" (.anonStruct [("vers", (.int .u32)), ("name", (.ptr (.const_ (.int .i8)))), ("symb", (.ptr (.const_ (.int .i8)))), ("types", (.typedef "verto_ev_type" (.int .u32))), ("funcs", (.ptr (.typedef "verto_ctx_funcs" (.anonStruct [("ctx_new", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] true)), ("ctx_default", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] true)), ("ctx_free", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run_once", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_break", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_reinitialize", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_set_flags", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false)), ("ctx_add", (.fnPtr (.ptr (.typedef "verto_mod_ev" .void)) [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_ev_flag" (.int .u32)))] false)), ("ctx_del", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false))]))))]))))))
    (hfl1 : fieldLayout? prog.tags (.anonStruct [("vers", (.int .u32)), ("name", (.ptr (.const_ (.int .i8)))), ("symb", (.ptr (.const_ (.int .i8)))), ("types", (.typedef "verto_ev_type" (.int .u32))), ("funcs", (.ptr (.typedef "verto_ctx_funcs" (.anonStruct [("ctx_new", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] true)), ("ctx_default", (.fnPtr (.ptr (.typedef "verto_mod_ctx" .void)) [] true)), ("ctx_free", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_run_once", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_break", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_reinitialize", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void))] false)), ("ctx_set_flags", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false)), ("ctx_add", (.fnPtr (.ptr (.typedef "verto_mod_ev" .void)) [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_ev_flag" (.int .u32)))] false)), ("ctx_del", (.fnPtr .void [(.ptr (.typedef "verto_mod_ctx" .void)), (.ptr (.const_ (.typedef "verto_ev" (.structTy "verto_ev")))), (.ptr (.typedef "verto_mod_ev" .void))] false))]))))]) "types" = some (24, (.typedef "verto_ev_type" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "verto_get_supported_types" Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_supported_types (verto_get_supported_types_inferred_spec prog.tags) := by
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

/-- `verto_get_type`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def verto_get_type_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_type.params.map (·.ty)
  retTy := Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_type.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 16 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "verto_ev_type" (.int .u32)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_type.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 16) g.2.2.1 (.typedef "verto_ev_type" (.int .u32)) (.int .u32 g.2.2.2)

theorem verto_get_type_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "verto_ev") "type" = some (16, (.typedef "verto_ev_type" (.int .u32)))) :
    PCMBodyValid prog cfg ext n "verto_get_type" Krb5.UtilVerto.Verto.sourceTU_fn_verto_get_type (verto_get_type_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

end Krb5.Proof.Inferred.UtilVertoVerto
