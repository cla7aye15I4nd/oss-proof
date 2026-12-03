import Ngtcp2.Code.lib.«ngtcp2_bbr.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/ngtcp2_bbr.c`: bodies proved under an inferred footprint

`bbr_advance_latest_delivery_signals`, `bbr_advance_max_bw_filter`, `bbr_has_elapsed_in_phase`,
`bbr_init_lower_bounds`, `bbr_init_round_counting`, `bbr_is_in_probe_bw_state`,
`bbr_is_inflight_too_high`, `bbr_is_probing_bw`, `bbr_note_loss`, `bbr_reset_congestion_signals`,
`bbr_reset_full_bw`, `bbr_reset_shortterm_model`, `bbr_start_round`, `bbr_update_offload_budget`,
`in_congestion_recovery`, `min_pipe_cwnd`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Ngtcp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof.Inferred.Bbr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bbr_advance_latest_delivery_signals`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bbr_advance_latest_delivery_signals_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Bbr.sourceTU_fn_bbr_advance_latest_delivery_signals.params.map (·.ty)
  retTy := Ngtcp2.Bbr.sourceTU_fn_bbr_advance_latest_delivery_signals.retTy
  ghost := BlockId × Nat × BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 616 < ptrDiffLimit ∧ g.2.2.2.1 + 152 < ptrDiffLimit ∧ g.2.2.2.2.2.1 + 8 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.2.2.2.2.1 (.ptr (.typedef "ngtcp2_rst" (.structTy "ngtcp2_rst"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.1 (g.2.1 + 320) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 328) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 520) (.typedef "size_t" (.int .u64)) ∗
    PointsTo tags g.1 (g.2.1 + 616) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 152) g.2.2.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Bbr.sourceTU_fn_bbr_advance_latest_delivery_signals.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.2.2.2.2.1 (.ptr (.typedef "ngtcp2_rst" (.structTy "ngtcp2_rst"))) (.ptr g.2.2.2.2.1 (Int64.ofInt (g.2.2.2.2.2.1 : Int))) ∗
    PointsToAny tags g.1 (g.2.1 + 320) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 328) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 520) (.typedef "size_t" (.int .u64)) ∗
    PointsTo tags g.1 (g.2.1 + 616) g.2.2.2.2.2.2.1 (.int .i32) (.int .i32 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 152) g.2.2.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.2.2.1 (g.2.2.2.2.2.1 + 8) g.2.2.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2.2)

theorem bbr_advance_latest_delivery_signals_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "loss_round_start" = some (616, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "bw_latest" = some (320, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_conn_stat") "delivery_rate_sec" = some (152, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "inflight_latest" = some (328, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "rst" = some (96, (.ptr (.typedef "ngtcp2_rst" (.structTy "ngtcp2_rst")))))
    (hfl5 : fieldLayout? prog.tags (.structTy "ngtcp2_rst") "rs" = some (0, (.typedef "ngtcp2_rs" (.structTy "ngtcp2_rs"))))
    (hfl6 : fieldLayout? prog.tags (.structTy "ngtcp2_rs") "delivered" = some (8, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl7 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "loss_events_in_round" = some (520, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "bbr_advance_latest_delivery_signals" Ngtcp2.Bbr.sourceTU_fn_bbr_advance_latest_delivery_signals (bbr_advance_latest_delivery_signals_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, b2, o2, q, v0, v1, v4⟩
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

/-- `bbr_advance_max_bw_filter`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bbr_advance_max_bw_filter_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Bbr.sourceTU_fn_bbr_advance_max_bw_filter.params.map (·.ty)
  retTy := Ngtcp2.Bbr.sourceTU_fn_bbr_advance_max_bw_filter.retTy
  ghost := BlockId × Nat × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 496 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 496) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Bbr.sourceTU_fn_bbr_advance_max_bw_filter.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 496) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem bbr_advance_max_bw_filter_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "cycle_count" = some (496, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "bbr_advance_max_bw_filter" Ngtcp2.Bbr.sourceTU_fn_bbr_advance_max_bw_filter (bbr_advance_max_bw_filter_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bbr_has_elapsed_in_phase`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bbr_has_elapsed_in_phase_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Bbr.sourceTU_fn_bbr_has_elapsed_in_phase.params.map (·.ty)
  retTy := Ngtcp2.Bbr.sourceTU_fn_bbr_has_elapsed_in_phase.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1, .int .u64 g.2.2.2.1] ∧ g.2.1 + 544 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 544) g.2.2.2.2.1 (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Bbr.sourceTU_fn_bbr_has_elapsed_in_phase.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 544) g.2.2.2.2.1 (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.2.2)

theorem bbr_has_elapsed_in_phase_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "cycle_stamp" = some (544, (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))) :
    PCMBodyValid prog cfg ext n "bbr_has_elapsed_in_phase" Ngtcp2.Bbr.sourceTU_fn_bbr_has_elapsed_in_phase (bbr_has_elapsed_in_phase_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, q, v0⟩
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

/-- `bbr_init_lower_bounds`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bbr_init_lower_bounds_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Bbr.sourceTU_fn_bbr_init_lower_bounds.params.map (·.ty)
  retTy := Ngtcp2.Bbr.sourceTU_fn_bbr_init_lower_bounds.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 480 < ptrDiffLimit ∧ g.2.2.2.1 + 112 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 336) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 344) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.1 (g.2.1 + 480) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 112) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Bbr.sourceTU_fn_bbr_init_lower_bounds.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 336) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 344) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsTo tags g.1 (g.2.1 + 480) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 112) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2.2)

theorem bbr_init_lower_bounds_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "bw_shortterm" = some (336, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "max_bw" = some (480, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "inflight_shortterm" = some (344, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ngtcp2_conn_stat") "cwnd" = some (112, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "bbr_init_lower_bounds" Ngtcp2.Bbr.sourceTU_fn_bbr_init_lower_bounds (bbr_init_lower_bounds_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v2, v1, v3⟩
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

/-- `bbr_init_round_counting`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bbr_init_round_counting_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Bbr.sourceTU_fn_bbr_init_round_counting.params.map (·.ty)
  retTy := Ngtcp2.Bbr.sourceTU_fn_bbr_init_round_counting.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 376 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 360) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 368) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 376) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Bbr.sourceTU_fn_bbr_init_round_counting.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 360) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 368) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 376) (.int .i32)

theorem bbr_init_round_counting_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "next_round_delivered" = some (360, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "round_start" = some (376, (.int .i32)))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "round_count" = some (368, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "bbr_init_round_counting" Ngtcp2.Bbr.sourceTU_fn_bbr_init_round_counting (bbr_init_round_counting_inferred_spec prog.tags) := by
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

/-- `bbr_is_in_probe_bw_state`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bbr_is_in_probe_bw_state_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Bbr.sourceTU_fn_bbr_is_in_probe_bw_state.params.map (·.ty)
  retTy := Ngtcp2.Bbr.sourceTU_fn_bbr_is_in_probe_bw_state.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 416 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 416) g.2.2.1 (.typedef "ngtcp2_bbr_state" (.enumTy "ngtcp2_bbr_state" true)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Bbr.sourceTU_fn_bbr_is_in_probe_bw_state.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 416) g.2.2.1 (.typedef "ngtcp2_bbr_state" (.enumTy "ngtcp2_bbr_state" true)) (.int .u32 g.2.2.2)

theorem bbr_is_in_probe_bw_state_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "state" = some (416, (.typedef "ngtcp2_bbr_state" (.enumTy "ngtcp2_bbr_state" true)))) :
    PCMBodyValid prog cfg ext n "bbr_is_in_probe_bw_state" Ngtcp2.Bbr.sourceTU_fn_bbr_is_in_probe_bw_state (bbr_is_in_probe_bw_state_inferred_spec prog.tags) := by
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

/-- `bbr_is_inflight_too_high`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bbr_is_inflight_too_high_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Bbr.sourceTU_fn_bbr_is_inflight_too_high.params.map (·.ty)
  retTy := Ngtcp2.Bbr.sourceTU_fn_bbr_is_inflight_too_high.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Bbr.sourceTU_fn_bbr_is_inflight_too_high.retTy rv⌝ ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 32) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 48) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2)

theorem bbr_is_inflight_too_high_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_rs") "lost" = some (48, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_rs") "tx_in_flight" = some (32, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "bbr_is_inflight_too_high" Ngtcp2.Bbr.sourceTU_fn_bbr_is_inflight_too_high (bbr_is_inflight_too_high_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v1, v0⟩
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

/-- `bbr_is_probing_bw`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bbr_is_probing_bw_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Bbr.sourceTU_fn_bbr_is_probing_bw.params.map (·.ty)
  retTy := Ngtcp2.Bbr.sourceTU_fn_bbr_is_probing_bw.retTy
  ghost := BlockId × Nat × Frac × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 416 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 416) g.2.2.1 (.typedef "ngtcp2_bbr_state" (.enumTy "ngtcp2_bbr_state" true)) (.int .u32 g.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Bbr.sourceTU_fn_bbr_is_probing_bw.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 416) g.2.2.1 (.typedef "ngtcp2_bbr_state" (.enumTy "ngtcp2_bbr_state" true)) (.int .u32 g.2.2.2)

theorem bbr_is_probing_bw_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "state" = some (416, (.typedef "ngtcp2_bbr_state" (.enumTy "ngtcp2_bbr_state" true)))) :
    PCMBodyValid prog cfg ext n "bbr_is_probing_bw" Ngtcp2.Bbr.sourceTU_fn_bbr_is_probing_bw (bbr_is_probing_bw_inferred_spec prog.tags) := by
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

/-- `bbr_note_loss`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bbr_note_loss_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Bbr.sourceTU_fn_bbr_note_loss.params.map (·.ty)
  retTy := Ngtcp2.Bbr.sourceTU_fn_bbr_note_loss.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 32 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 520 < ptrDiffLimit ∧ g.2.2.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.2.2.1 (.ptr (.typedef "ngtcp2_rst" (.structTy "ngtcp2_rst"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsToRW tags g.1 (g.2.1 + 312) (.int .i32) (.int .i32 g.2.2.2.2.2.1) ∗
    PointsToAny tags g.1 (g.2.1 + 464) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToRW tags g.1 (g.2.1 + 520) (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 88) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Bbr.sourceTU_fn_bbr_note_loss.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.2.2.1 (.ptr (.typedef "ngtcp2_rst" (.structTy "ngtcp2_rst"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsToAny tags g.1 (g.2.1 + 312) (.int .i32) ∗
    PointsToAny tags g.1 (g.2.1 + 464) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 520) (.typedef "size_t" (.int .u64)) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 88) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2.2.2)

theorem bbr_note_loss_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "is_loss_in_round" = some (312, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "loss_round_delivered" = some (464, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "rst" = some (96, (.ptr (.typedef "ngtcp2_rst" (.structTy "ngtcp2_rst")))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ngtcp2_rst") "delivered" = some (88, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "loss_events_in_round" = some (520, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "bbr_note_loss" Ngtcp2.Bbr.sourceTU_fn_bbr_note_loss (bbr_note_loss_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v4, v2⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `bbr_reset_congestion_signals`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bbr_reset_congestion_signals_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Bbr.sourceTU_fn_bbr_reset_congestion_signals.params.map (·.ty)
  retTy := Ngtcp2.Bbr.sourceTU_fn_bbr_reset_congestion_signals.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 520 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 312) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 320) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 328) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 520) (.typedef "size_t" (.int .u64))
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Bbr.sourceTU_fn_bbr_reset_congestion_signals.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 312) (.int .i32) ∗
    PointsToAny tags g.1 (g.2 + 320) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 328) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 520) (.typedef "size_t" (.int .u64))

theorem bbr_reset_congestion_signals_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "is_loss_in_round" = some (312, (.int .i32)))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "loss_events_in_round" = some (520, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "bw_latest" = some (320, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "inflight_latest" = some (328, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "bbr_reset_congestion_signals" Ngtcp2.Bbr.sourceTU_fn_bbr_reset_congestion_signals (bbr_reset_congestion_signals_inferred_spec prog.tags) := by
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

/-- `bbr_reset_full_bw`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bbr_reset_full_bw_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Bbr.sourceTU_fn_bbr_reset_full_bw.params.map (·.ty)
  retTy := Ngtcp2.Bbr.sourceTU_fn_bbr_reset_full_bw.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 404 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 384) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 392) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 404) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Bbr.sourceTU_fn_bbr_reset_full_bw.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 384) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 392) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2 + 404) (.int .i32)

theorem bbr_reset_full_bw_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "full_bw" = some (384, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "full_bw_count" = some (392, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "full_bw_now" = some (404, (.int .i32))) :
    PCMBodyValid prog cfg ext n "bbr_reset_full_bw" Ngtcp2.Bbr.sourceTU_fn_bbr_reset_full_bw (bbr_reset_full_bw_inferred_spec prog.tags) := by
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

/-- `bbr_reset_shortterm_model`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bbr_reset_shortterm_model_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Bbr.sourceTU_fn_bbr_reset_shortterm_model.params.map (·.ty)
  retTy := Ngtcp2.Bbr.sourceTU_fn_bbr_reset_shortterm_model.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 344 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 336) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 344) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Bbr.sourceTU_fn_bbr_reset_shortterm_model.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 336) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 344) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem bbr_reset_shortterm_model_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "bw_shortterm" = some (336, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "inflight_shortterm" = some (344, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "bbr_reset_shortterm_model" Ngtcp2.Bbr.sourceTU_fn_bbr_reset_shortterm_model (bbr_reset_shortterm_model_inferred_spec prog.tags) := by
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

/-- `bbr_start_round`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bbr_start_round_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Bbr.sourceTU_fn_bbr_start_round.params.map (·.ty)
  retTy := Ngtcp2.Bbr.sourceTU_fn_bbr_start_round.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 360 < ptrDiffLimit ∧ g.2.2.2.1 + 88 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.2.2.1 (.ptr (.typedef "ngtcp2_rst" (.structTy "ngtcp2_rst"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsToAny tags g.1 (g.2.1 + 360) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 88) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Bbr.sourceTU_fn_bbr_start_round.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 96) g.2.2.2.2.1 (.ptr (.typedef "ngtcp2_rst" (.structTy "ngtcp2_rst"))) (.ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))) ∗
    PointsToAny tags g.1 (g.2.1 + 360) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 88) g.2.2.2.2.1 (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) (.int .u64 g.2.2.2.2.2)

theorem bbr_start_round_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "next_round_delivered" = some (360, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "rst" = some (96, (.ptr (.typedef "ngtcp2_rst" (.structTy "ngtcp2_rst")))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_rst") "delivered" = some (88, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "bbr_start_round" Ngtcp2.Bbr.sourceTU_fn_bbr_start_round (bbr_start_round_inferred_spec prog.tags) := by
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

/-- `bbr_update_offload_budget`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def bbr_update_offload_budget_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Bbr.sourceTU_fn_bbr_update_offload_budget.params.map (·.ty)
  retTy := Ngtcp2.Bbr.sourceTU_fn_bbr_update_offload_budget.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 + 528 < ptrDiffLimit ∧ g.2.2.2.1 + 168 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 528) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 168) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Bbr.sourceTU_fn_bbr_update_offload_budget.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 528) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 168) g.2.2.2.2.1 (.typedef "size_t" (.int .u64)) (.int .u64 g.2.2.2.2.2)

theorem bbr_update_offload_budget_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_bbr") "offload_budget" = some (528, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_conn_stat") "send_quantum" = some (168, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "bbr_update_offload_budget" Ngtcp2.Bbr.sourceTU_fn_bbr_update_offload_budget (bbr_update_offload_budget_inferred_spec prog.tags) := by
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

/-- `in_congestion_recovery`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def in_congestion_recovery_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Bbr.sourceTU_fn_in_congestion_recovery.params.map (·.ty)
  retTy := Ngtcp2.Bbr.sourceTU_fn_in_congestion_recovery.retTy
  ghost := BlockId × Nat × BitVec 64 × Frac × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 128 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.2.1 (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Bbr.sourceTU_fn_in_congestion_recovery.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 128) g.2.2.2.1 (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.2)

theorem in_congestion_recovery_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_conn_stat") "congestion_recovery_start_ts" = some (128, (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))) :
    PCMBodyValid prog cfg ext n "in_congestion_recovery" Ngtcp2.Bbr.sourceTU_fn_in_congestion_recovery (in_congestion_recovery_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, q, v0⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `min_pipe_cwnd`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def min_pipe_cwnd_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Bbr.sourceTU_fn_min_pipe_cwnd.params.map (·.ty)
  retTy := Ngtcp2.Bbr.sourceTU_fn_min_pipe_cwnd.retTy
  ghost := BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g]⌝
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Bbr.sourceTU_fn_min_pipe_cwnd.retTy rv⌝

theorem min_pipe_cwnd_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "min_pipe_cwnd" Ngtcp2.Bbr.sourceTU_fn_min_pipe_cwnd (min_pipe_cwnd_inferred_spec prog.tags) := by
  pcm_enter
  pcm_run

end

end Ngtcp2.Proof.Inferred.Bbr
