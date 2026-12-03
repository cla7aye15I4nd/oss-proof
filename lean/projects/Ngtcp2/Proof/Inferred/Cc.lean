import Ngtcp2.Code.lib.«ngtcp2_cc.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/ngtcp2_cc.c`: bodies proved under an inferred footprint

`compute_k_radicand`, `cubic_cc_end_app_limited`, `cubic_vars_reset`, `ngtcp2_cc_pkt_init`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Ngtcp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof.Inferred.Cc

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `compute_k_radicand`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The pure part ends with the condition under which the arithmetic and the indexing of the body are defined
(no signed overflow, no shift out of range, no division by zero, no index out of its array): the body is not safe
without it, and a caller has to establish it.
The postcondition is weak: it says only that the result is canonical and does not hand the
footprint back. -/
def compute_k_radicand_inferred_spec (_tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Cc.sourceTU_fn_compute_k_radicand.params.map (·.ty)
  retTy := Ngtcp2.Cc.sourceTU_fn_compute_k_radicand.retTy
  ghost := BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.int .u64 g.1, .int .u64 g.2] ∧ (¬(↑((↑g.2.toNat : Int) % (↑18446744073709551616 : Int)).toNat : Int) = 0)⌝ ∗
    pemp
  post := fun _ _ rv => ⌜PCMRetCanon Ngtcp2.Cc.sourceTU_fn_compute_k_radicand.retTy rv⌝

theorem compute_k_radicand_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "compute_k_radicand" Ngtcp2.Cc.sourceTU_fn_compute_k_radicand (compute_k_radicand_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨_x0, _x1⟩
  have ⟨⟨heq, _hreq0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hreq0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  injection _ha0 with _ _hb0
  replace _hb0 := _hb0.symm
  subst _hb0
  injection _ha1 with _ _hb1
  replace _hb1 := _hb1.symm
  subst _hb1
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cubic_cc_end_app_limited`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cubic_cc_end_app_limited_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Cc.sourceTU_fn_cubic_cc_end_app_limited.params.map (·.ty)
  retTy := Ngtcp2.Cc.sourceTU_fn_cubic_cc_end_app_limited.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .u64 g.2.2.1] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 40) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.1) ∗
    PointsToRW tags g.1 (g.2.1 + 48) (.typedef "ngtcp2_duration" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) (.int .u64 g.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Cc.sourceTU_fn_cubic_cc_end_app_limited.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.typedef "ngtcp2_duration" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))

theorem cubic_cc_end_app_limited_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cubic_vars") "app_limited_start_ts" = some (40, (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_cubic_vars") "app_limited_duration" = some (48, (.typedef "ngtcp2_duration" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))) :
    PCMBodyValid prog cfg ext n "cubic_cc_end_app_limited" Ngtcp2.Cc.sourceTU_fn_cubic_cc_end_app_limited (cubic_cc_end_app_limited_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, v0, v1⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  pcm_run

end

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `cubic_vars_reset`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def cubic_vars_reset_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Cc.sourceTU_fn_cubic_vars_reset.params.map (·.ty)
  retTy := Ngtcp2.Cc.sourceTU_fn_cubic_vars_reset.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + 64 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 24) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2 + 32) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 40) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2 + 48) (.typedef "ngtcp2_duration" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2 + 56) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 64) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Cc.sourceTU_fn_cubic_vars_reset.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2 + 0) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 8) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 16) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 24) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2 + 32) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 40) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2 + 48) (.typedef "ngtcp2_duration" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2 + 56) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2 + 64) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))

theorem cubic_vars_reset_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cubic_vars") "cwnd_prior" = some (0, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_cubic_vars") "w_max" = some (8, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_cubic_vars") "k_m" = some (16, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ngtcp2_cubic_vars") "epoch_start" = some (24, (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ngtcp2_cubic_vars") "w_est" = some (32, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl5 : fieldLayout? prog.tags (.structTy "ngtcp2_cubic_vars") "app_limited_start_ts" = some (40, (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))))
    (hfl6 : fieldLayout? prog.tags (.structTy "ngtcp2_cubic_vars") "app_limited_duration" = some (48, (.typedef "ngtcp2_duration" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))))
    (hfl7 : fieldLayout? prog.tags (.structTy "ngtcp2_cubic_vars") "pending_bytes_acked" = some (56, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl8 : fieldLayout? prog.tags (.structTy "ngtcp2_cubic_vars") "pending_est_bytes_acked" = some (64, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))) :
    PCMBodyValid prog cfg ext n "cubic_vars_reset" Ngtcp2.Cc.sourceTU_fn_cubic_vars_reset (cubic_vars_reset_inferred_spec prog.tags) := by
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

/-- `ngtcp2_cc_pkt_init`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ngtcp2_cc_pkt_init_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Cc.sourceTU_fn_ngtcp2_cc_pkt_init.params.map (·.ty)
  retTy := Ngtcp2.Cc.sourceTU_fn_ngtcp2_cc_pkt_init.retTy
  ghost := BlockId × Nat × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .int .i64 g.2.2.1, .int .u64 g.2.2.2.1, .int .u32 g.2.2.2.2.1, .int .u64 g.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.1, .int .u64 g.2.2.2.2.2.2.2.1, .int .i32 g.2.2.2.2.2.2.2.2] ∧ g.2.1 + 48 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "ngtcp2_pktns_id" (.enumTy "ngtcp2_pktns_id" true)) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.int .i32)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Cc.sourceTU_fn_ngtcp2_cc_pkt_init.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 0) (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) ∗
    PointsToAny tags g.1 (g.2.1 + 8) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 16) (.typedef "ngtcp2_pktns_id" (.enumTy "ngtcp2_pktns_id" true)) ∗
    PointsToAny tags g.1 (g.2.1 + 24) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2.1 + 32) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 40) (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))) ∗
    PointsToAny tags g.1 (g.2.1 + 48) (.int .i32)

theorem ngtcp2_cc_pkt_init_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_pkt") "pkt_num" = some (0, (.typedef "int64_t" (.typedef "__int64_t" (.int .i64)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_pkt") "pktlen" = some (8, (.typedef "size_t" (.int .u64))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_pkt") "pktns_id" = some (16, (.typedef "ngtcp2_pktns_id" (.enumTy "ngtcp2_pktns_id" true))))
    (hfl3 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_pkt") "sent_ts" = some (24, (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))))
    (hfl4 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_pkt") "lost" = some (32, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl5 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_pkt") "tx_in_flight" = some (40, (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))))
    (hfl6 : fieldLayout? prog.tags (.structTy "ngtcp2_cc_pkt") "is_app_limited" = some (48, (.int .i32))) :
    PCMBodyValid prog cfg ext n "ngtcp2_cc_pkt_init" Ngtcp2.Cc.sourceTU_fn_ngtcp2_cc_pkt_init (ngtcp2_cc_pkt_init_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, _x1, _x2, _x3, _x4, _x5, _x6, _x7⟩
  have ⟨⟨heq, _hlim0⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0
  injection heq with _ha0 heq
  injection heq with _ha1 heq
  injection heq with _ha2 heq
  injection heq with _ha3 heq
  injection heq with _ha4 heq
  injection heq with _ha5 heq
  injection heq with _ha6 heq
  injection heq with _ha7 _
  subst _ha0
  pcm_run

end

end Ngtcp2.Proof.Inferred.Cc
