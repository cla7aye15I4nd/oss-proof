import Ngtcp2.Code.lib.«ngtcp2_acktr.c»
import SepLogic.PCM.AutoSegment

/-!
# `lib/ngtcp2_acktr.c`: bodies proved under an inferred footprint

`ngtcp2_acktr_commit_ack`, `ngtcp2_acktr_immediate_ack`, `pkt_range_greater`.

Each specification and proof below is the output of `pcm_infer_fn` (`SepLogic.PCM.AutoInfer`)
on the function, as printed. The specification owns the cells the body touches and assumes
every pointer it dereferences valid and the cells disjoint, as its docstring says; the struct
layouts it uses are hypotheses. The proof is `pcm_run`.

These theorems are statements about the bodies in the PCM logic and are not conjuncts of the
project's safety goal (`Ngtcp2/Safety.lean`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Ngtcp2.Proof.Inferred.Acktr

section

open C99 Machine C99.Sem C99.Spec C99.Proof C99.Logic SepLogic SepLogic.PCM

/-- `ngtcp2_acktr_commit_ack`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ngtcp2_acktr_commit_ack_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Acktr.sourceTU_fn_ngtcp2_acktr_commit_ack.params.map (·.ty)
  retTy := Ngtcp2.Acktr.sourceTU_fn_ngtcp2_acktr_commit_ack.retTy
  ghost := BlockId × Nat × BitVec 16
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 776 < ptrDiffLimit⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 696) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2.1 + 704) (.typedef "size_t" (.int .u64)) ∗
    PointsToRW tags g.1 (g.2.1 + 776) (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Acktr.sourceTU_fn_ngtcp2_acktr_commit_ack.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 696) (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64)))) ∗
    PointsToAny tags g.1 (g.2.1 + 704) (.typedef "size_t" (.int .u64)) ∗
    PointsToAny tags g.1 (g.2.1 + 776) (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))

theorem ngtcp2_acktr_commit_ack_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_acktr") "flags" = some (776, (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))))
    (hfl1 : fieldLayout? prog.tags (.structTy "ngtcp2_acktr") "first_unacked_ts" = some (696, (.typedef "ngtcp2_tstamp" (.typedef "uint64_t" (.typedef "__uint64_t" (.int .u64))))))
    (hfl2 : fieldLayout? prog.tags (.structTy "ngtcp2_acktr") "rx_npkt" = some (704, (.typedef "size_t" (.int .u64)))) :
    PCMBodyValid prog cfg ext n "ngtcp2_acktr_commit_ack" Ngtcp2.Acktr.sourceTU_fn_ngtcp2_acktr_commit_ack (ngtcp2_acktr_commit_ack_inferred_spec prog.tags) := by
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

/-- `ngtcp2_acktr_immediate_ack`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def ngtcp2_acktr_immediate_ack_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Acktr.sourceTU_fn_ngtcp2_acktr_immediate_ack.params.map (·.ty)
  retTy := Ngtcp2.Acktr.sourceTU_fn_ngtcp2_acktr_immediate_ack.retTy
  ghost := BlockId × Nat × BitVec 16
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + 776 < ptrDiffLimit⌝ ∗
    PointsToRW tags g.1 (g.2.1 + 776) (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))) (.int .u16 g.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Acktr.sourceTU_fn_ngtcp2_acktr_immediate_ack.retTy rv⌝ ∗
    PointsToAny tags g.1 (g.2.1 + 776) (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16)))

theorem ngtcp2_acktr_immediate_ack_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_acktr") "flags" = some (776, (.typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))))) :
    PCMBodyValid prog cfg ext n "ngtcp2_acktr_immediate_ack" Ngtcp2.Acktr.sourceTU_fn_ngtcp2_acktr_immediate_ack (ngtcp2_acktr_immediate_ack_inferred_spec prog.tags) := by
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

/-- `pkt_range_greater`: footprint inferred by `pcm_infer_fn`.

Precondition: every pointer the specification dereferences (an argument, or a pointer stored in
a cell below) points at an offset `o` of a block `b` (it is assumed non-NULL and valid; this is
not a hostile-input contract), and the cells below are owned there, disjoint from each other:
`PointsTo` readable with any fraction, `PointsToRW` writable, `PointsToAny` writable and possibly
uninitialised.
The postcondition says that the result is canonical and hands the footprint back: a cell
that is only read as it was, any other cell without its value. -/
def pkt_range_greater_inferred_spec (tags : TypeEnv) : PCMFnSpec where
  paramTys := Ngtcp2.Acktr.sourceTU_fn_pkt_range_greater.params.map (·.ty)
  retTy := Ngtcp2.Acktr.sourceTU_fn_pkt_range_greater.retTy
  ghost := BlockId × Nat × BlockId × Nat × Frac × BitVec 64 × BitVec 64
  pre := fun g args =>
    ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int)), .ptr g.2.2.1 (Int64.ofInt (g.2.2.2.1 : Int))] ∧ g.2.1 < ptrDiffLimit ∧ g.2.2.2.1 < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) (.int .i64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) (.int .i64 g.2.2.2.2.2.2)
  post := fun g _ rv =>
    ⌜PCMRetCanon Ngtcp2.Acktr.sourceTU_fn_pkt_range_greater.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + 0) g.2.2.2.2.1 (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) (.int .i64 g.2.2.2.2.2.1) ∗
    PointsTo tags g.2.2.1 (g.2.2.2.1 + 0) g.2.2.2.2.1 (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))) (.int .i64 g.2.2.2.2.2.2)

theorem pkt_range_greater_inferred {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    (hfl0 : fieldLayout? prog.tags (.structTy "ngtcp2_pkt_range") "pkt_num" = some (0, (.typedef "int64_t" (.typedef "__int64_t" (.int .i64))))) :
    PCMBodyValid prog cfg ext n "pkt_range_greater" Ngtcp2.Acktr.sourceTU_fn_pkt_range_greater (pkt_range_greater_inferred_spec prog.tags) := by
  pcm_enter
  rcases _g with ⟨b0, o0, b1, o1, q, v0, v1⟩
  have ⟨⟨heq, _hlim0, _hlim1⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  dsimp only at heq _hSt _hlim0 _hlim1
  injection heq with _ha0 heq
  injection heq with _ha1 _
  subst _ha0
  subst _ha1
  pcm_run

end

end Ngtcp2.Proof.Inferred.Acktr
