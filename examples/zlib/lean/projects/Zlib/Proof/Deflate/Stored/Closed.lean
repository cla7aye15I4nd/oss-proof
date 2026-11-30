import Zlib.Proof.Deflate.Stored.Body.A3P
import Zlib.Proof.Deflate.Stored.Tail.X
import Zlib.Proof.Deflate.Stored.Tail.Z
import Zlib.Proof.Deflate.Stored.SlideH
import Zlib.Proof.Deflate.Stored.A1bcY
import Zlib.Proof.Deflate.Stored.EmitD
import Zlib.Proof.Deflate.Stored.PreS
import Zlib.Proof.Deflate.Stored.Tail.Tail1

/-!
# `deflate_stored`: top-level assembly (`Zlib.Proof.DeflateStoredClosed`)

## Hand-off (state of the `deflate_stored` proof)

Files (all compile, no `sorry`/`axiom`/warnings), in import order:
`DeflateStoredSpec` (mismatches S1/S2, `DeflateStoredPre2`, framing, callee `SpecEnv`, loop invariant
`storedLoopInv`/`StoredLoopState`, measure `storedLoopMeas`, annotation, `deflateStoredSpecOfVC`),
`DeflateStoredEntry` (body shape, `DsEntryFacts`, `StoredIterEnd`, `StoredLoopExit`, `StoredBreakFacts`,
`DsBodyVC`/`DsTailVC`, loop init `storedLoopInv_init`, `while (last == 0)` test, glue `dsLoopTail_vc`),
`DeflateStoredDecls` (function entry and the declarations of `min_block`/`last`/`all`/`len`/`left`/`have`/
`used`: `deflateStoredVC_of`), `DeflateStoredBody` (body split, `DsMidA`, `DsBodyAVC`/`DsBodyBVC`,
`dsBodyVC_of`, `deflateStoredSpecOf`), `DeflateStoredBodyA` (pure-expression evaluation framework `DsEval`,
register assignment / `if (c) break;` statement lemmas, `DsMidA0`, `DsBodyA2VC`), `DeflateStoredBodyA1`
(statements 1-3 of the loop body: `dsBodyAVC_of`), `DeflateStoredBodyA2` (statement 4: `dsBodyA2VC_of`,
`DsMidA1`, `DsBodyA3VC`), this file.

Second round: `DeflateStoredEval` (normalized `u32`/`i32` operator values, `&&`/`||`/`!`/`?:`,
`if (c) x = e;`), `DeflateStoredBodyA3` + `DeflateStoredBodyA3P` (statements 5-10: `dsBodyA3VC_holds`, so
the whole length computation and both `break`s are proved), `DeflateStoredBodyB1` (statement 11,
`_tr_stored_block` through `trStoredBlockSpec'`: `dsBodyBVC_of`, `DsMidB1`), `DeflateStoredBodyB2`
(statements 12-15, the four length bytes: `dsBodyB2VC_of`, relaxed mid-state `DsMidB2` recording the four raw
`writeVal`s), `DeflateStoredInvPbuf` (`ds_inv_pbuf_bytes`, `ds_writeVal_u8`: `DeflateStateInv` survives `u8`
writes into `pending_buf` when `sym_next = 0`), `DeflateStoredBodyB3` (`ds_write_step` (invariant, `LibGlobalsOk`,
frame across one write), `ds_dw_unique` (witness uniqueness), `ds_flush_pre` (`FlushPendingPre2` after the
four bytes), statement 16 `flush_pending` through `flushPendingSpec`: `dsBodyB3VC_of`, `DsMidB3`).

Third round: S3 recorded (`DsAccOk` added to `DeflateStoredPre2`; mono/refl updated),
`DeflateStoredBodyB4` (`ds_postflush`: after `flush_pending`, registers, `DeflateStateInv`, `Writable
next_out avail_out`, `0 ≤ block_start` (level 0), `TypedCell`, `StreamAccumulatorsInit`, window facts),
`DeflateStoredBodyB5` (`ds_memcpy_win_stmt`), `DeflateStoredBodyB6` (`ds_copy_updates`),
`DeflateStoredBodyB7` (statement 17: `dsBodyB4VC_of`, mid-state `DsMidB4`/`DsCopyWin`),
`DeflateStoredInvBs` (`ds_inv_setBlockStart0`: level-0 `block_start` update keeps `DeflateStateInv`),
`DeflateStoredBodyB8` (`ds_post17_inv`).

Fourth round: `DeflateStoredBodyB9` (`ds_readbuf_stmt`: `read_buf(s->strm, s->strm->next_out, len)` through
`readBufSpec`), `DeflateStoredBodyB10` (`ds_s18_updates`), `DeflateStoredBodyB11` (statement 18:
`dsBodyB5VC_of`, mid-state `DsMidB5`, `DsS18Pre`; `read_buf`'s footprint narrowed to the stream block and
the output range with `fw_readBuf_keeps` and `ReadBufPost`'s `PreservesOutsideRange`), `DeflateStoredBodyB4`
extended (`ds_postflush_full`: `DsPostFlushIn` (input side, `len ≤ left + avail_in`, `last = 1` facts),
`storedLoopMeas s4 < n`, `DsPostFlushE` (emission measure, `last = 0 → len ≥ min_block ∨ len > 0`)),
`DeflateStoredBodyB12` (`dsReadPreVC_holds`: `ReadBufPre` at the post-17 state; `ds_lib_memMut`),
`DeflateStoredBodyB13` (`ds_meas_s5`/`ds_meas_s6`: `avail_out` strictly below the loop-head value),
`DeflateStoredBodyB14` (`dsBodyB6VC_of`: `DsLocalsOk`, `last ∈ {0,1}`, measure), `DeflateStoredBodyB15`
(`ds_last_s6`: `StoredLastFacts`), `DeflateStoredBodyB16` (`ds_mb_pos`, `ds_strict_s6`: `StoredStrict`).

Fifth round (the first loop is now fully proved): `DeflateStoredIterA` (canonical per-step footprint
`DsCanon` with `ds_canon`/`ds_canon_of_sub`/`ds_canon_trans`, `ds_eff_writeVal`, the output relation
`DsOutRel` with `ds_out_write` (k bytes written at `next_out`) and `ds_out_frame`, `ds_foot` (the five
footprint conjuncts of `StoredLoopState` from `DsCanon`)); `DeflateStoredBodyB4` extended (`DsPostFlushC`:
canonical footprint loop entry → after `flush_pending`; `StoredLoopState` itself holds after
`flush_pending`, plus `avail_out` strictly below its entry value); `DeflateStoredIterB` (`ds_iter_canon`:
footprint of the whole iteration); `DeflateStoredIterC` (`ds_loop_s5`: `StoredLoopState` across statement 17);
`DeflateStoredIterD` (`ds_loop_s6` across statement 18, `ds_bs_s5`, and `dsIterLoopVC_holds`);
`DeflateStoredIterE` (`ds_blockPost_of_loop`: `StoredLoopState mE m` + the return-code/emission clauses
`DsRetFacts` give `FrozenDeflateBlockPost`; `ds_dw_unique2`).

Sixth round (tail): `DeflateStoredTailSt` (`DsTailSt`: the loop state minus everything the tail rewrites,
with the fixed `internal_state` fields `dsTailFixed`; `ds_tailSt_of_loop`; `ds_blockPost_of_tail`: tail state +
`DsRetFacts` give `FrozenDeflateBlockPost`), `DeflateStoredTailSeg` (`dsTailRest = [T1, T2] ++ [T3, T4] ++ R`,
states `DsTailB` (after the first `high_water` update) / `DsTailC` (both early returns not taken),
`dsTail2VC_of`), `DeflateStoredTailInv` (`ds_inv_setBiUsed`), `DeflateStoredTailW` (`ds_tailSt_stwrite`:
`DsTailSt` across a write into the `internal_state` block), `DeflateStoredTailB` (`if (last) { bi_used = 8;
return finish_done; }`: `ds_t3_body`, `ds_post_finish_done`, `dsTailBVC_of`), `DeflateStoredTailT4`
(`flush` early return VC: `dsTailT4VC_of`), `DeflateStoredTailPost` (`ds_post_idle`: block post for
`block_done`/`finish_done` at the current memory, including the `Tuple5Le`/strict emission clauses;
`dsBlockDoneVC_holds`), `DeflateStoredTailA` (first `high_water` update `ds_t2_vc`; state `DsTailA1`: segment
A1 must give `DsTailB` after the `high_water` fix `DsHwStep`, i.e. the only invariant breakage allowed between
the window copy and the update is `high_water < strstart`), `DeflateStoredTailC` (segment C split at the
second `high_water` update, proved by `ds_t2_vc_gen`; states `DsHwPre`, `DsTailD`).

Seventh round: merge adaptation (`DeflateRestSlack` in `DeflateBlockPre`/`Post`, `LibGlobalsOk` pair);
`ds_blockPost_of_loop` / `ds_blockPost_of_tail` take `DeflateRestSlack m dw` at the exit memory
(`ds_restSlack_idle`: from `sym_next = 0`, `block_start = strstart`, `bi_valid < 8` and the invariant;
`DsTailB` now carries `bi_valid < 8`); `DeflateStoredTailE` (`if (last) s->bi_used = 8; return last ?
finish_started : need_more;`: `ds_tailE_vc`, `ds_after_biused`, `ds_retFacts_congr`, state `DsTailE`, which
carries the return-code/emission facts `DsRetFacts` for `r = last ? 2 : 0` and `DeflateRestSlack`).

Eighth round: the three tail segments are split down to the calls and the accounting.
`DeflateStoredTailF` (C2a: statements 9-12 `have`/`have`/`min_block`/`left` proved, state `DsTailF`; statement
13's condition proved (`dsTailC2bVC_of`), states `DsT13At`), `DeflateStoredTailG` (C1: `have = window_size -
strstart`, the slide condition, the clamp and `if (have)` proved (`dsTailC1VC_of`), states `DsC1A`/`DsC1B`/
`DsC1C`), `DeflateStoredTailH` (A1: `if (used)`, `if (used >= w_size)` and sub-segment d `block_start =
strstart` proved (`dsTailA1VC_of`, `dsTailA1dVC_holds`), states `DsA1Pre`/`DsA1Q`, `DsBsStep`),
`DeflateStoredTailI` (final block: `len = MIN(left, have)` and `last = ...` proved (`dsTailThenVC_of`), state
`DsTailG`), `DeflateStoredTailJ` (no-fill path proved: `dsTailNoFillOk_holds`), `DeflateStoredTailK`
(`need_more` path: structure and the `need_more` clause of `DsRetFacts` proved (`dsTailElseOk_of`)).
`DsTailB` now also carries the register presence of `have`/`min_block`/`left`/`len` and the absence of the
`finish_started`/`need_more` names; `DsTailD` carries `DsFillFacts` (input left means `w_size <= strstart -
block_start`; a non-`Z_NO_FLUSH`/`Z_FINISH` flush with no input left means `strstart != block_start`).

Also proved this round: `DeflateStoredTailL` (final block sub-segment e1, the `_tr_stored_block(s, (charf
*)s->window + s->block_start, len, last)` call through `trStoredBlockSpec'`: `ds_t13_call_vc`,
`dsTailEmitVC_of`, state `DsTailG1`; window readability from the invariant's initialized prefix below
`high_water`), `DeflateStoredTailM` (`ds_restSlack_bs0`: `DeflateRestSlack` from `sym_next = 0`,
`0 <= block_start`, `bi_valid < 8`; `dsTailElseReadyOk_of`). `DsTailB` also carries `0 <= block_start` and
the register frame (names outside `dsRegs0` unbound).

Ninth round: `DeflateStoredExtra` (inside `StoredLoopState`) now carries `bi_valid < 8` (entry: I4; after
each stored block: `TrStoredBlockPost` `bi_valid = 0` and `flush_pending`); `0 <= block_start` follows from the
invariant's `DeflateIdleLookExtra` at level 0 (`ds_bs_nonneg`). `DsTailB` carries `DsTupleProg` (emission
measure: no increase since entry, strict once output was produced) for `last = 0`.
`DeflateStoredTailN` (`dsTailNoUsedOk_holds`, `dsTailElseTupleOk_holds`, `ds_finishDone_pending0`: `pending = 0`
at every `finish_done` return, from the `r = 1 ∨ r = 3` clause of `DeflateBlockPost`), `DeflateStoredTailO`
(`block_start += len`), `DeflateStoredTailP`/`Q` (`flush_pending` call and its precondition
`dsTailFlushPreOk_holds`, via `ds_inv_setBlockStart0`), `DeflateStoredTailR`/`S` (fill body: `read_buf` into
the window `ds_fill_call_vc`/`ds_fill_pre`, `strstart += have`, `insert += MIN(...)`), `DeflateStoredTailT`/`U`
(slide statement shapes; the shared slide copy `ds_slide_cpy_stmt` (also for A1's slide, via
`ds_memcpy_pre_same`); `block_start -= w_size; strstart -= w_size;` `dsTailSlideAVC_holds`).

Tenth round: `DsTailFillEndOk` proved (`DeflateStoredTailX`: `dsTailFillEndOk_holds`). `DsTailA1aVC` proved:
`DeflateStoredTailY` (statements: `ds_aa_cpy_stmt` (the `zmemcpy` from `next_in - w_size`), `ds_aa_input`
(the consumed input is readable), `dsTailA1aVC_of`, state `DsAa4`, `ds_tailSt_two`) and `DeflateStoredTailZ`
(`dsTailA1aEndOk_holds`: `ds_aa_inv` (`ds_inv_setA1` with old reads from the invariant), `ds_typedCell_mm`,
`ds_aa_bytes`, `ds_tuple1_a1a`). Correction: the `DsC1B`/`DsC1C` clause `have < avail_in → block_start < w_size`
was too strong (false after a slide entered with `block_start = strstart = window_size`); it is now
`block_start ≤ w_size`, which is all `ds_fe_arith` needs. `DeflateStoredSlideB` (`ds_slidOnce_of_vpc`:
`ValidPrevChain` + strict head at `strstart` give `SlidOnceValid` at `strstart - w_size` for any clamped
`insert`, i.e. the `matches` 0 → 1 case; `ds_inv_setSl`: `ds_inv_setA1` for `matches ≠ 0`; statement
helpers `ds_stField_postInc_u32`, `ds_addEq_u32_stmt`, `ds_rf_mm`), `DeflateStoredSlideC` (`ds_slB_rest`) and
`DeflateStoredSlideD` (`dsTailSlideBVC_of`: the three statements proved, state `DsSlB3`).

Eleventh round: `DsTailSlideBEndOk` proved (`DeflateStoredSlideF`: `ds_rf_frame` (field frame across one
field's byte range, via the schema completeness certificate), `ds_slide_mc`; `DeflateStoredSlideG`: `ds_sl_inv`,
`ds_tuple1_slide`; `DeflateStoredSlideH`: `dsTailSlideBEndOk_holds`). `DsTailA1bcVC` proved:
`DeflateStoredA1bc` (shape, `ds_ssIns_stmts` (`strstart += x; insert += MIN(x, w_size - insert)`),
`ds_bc_cpy_stmt`, `ds_bcSs_stmt`, `ds_insClamp_stmt`), `DeflateStoredA1bcV` (`ds_mt_stmt`, `ds_bc_rest`,
`ds_bc_slide_list`), `DeflateStoredA1bcW` (`dsTailA1bcVC_of`, state `DsBc4`), `DeflateStoredA1bcX`
(`ds_inv_setGen`: the invariant setter with the level-0 chain clauses supplied for every `matches`),
`DeflateStoredA1bcT` (`ds_tailSt_five`, `ds_gen_inv`, `ds_bc_bytes`, `ds_cp_mc`), `DeflateStoredA1bcY`
(`dsTailA1bcEndOk_holds`; chain clauses: `matches` 0 kept (`ds_vpc_mono` + strict head), 0 → 1 across the
slide (`ds_slidOnce_of_vpc` at `strstart + used`), 1 kept (`ds_sov_mono`)).

Twelfth round: `DsTailEmitEndOk` proved. `DsTailB` carries the first loop's break reason
`StoredBreakFacts` at the current memory (for `last = 0`, with the entry `min_block`); it only depends on
`bi_valid`, `avail_out` and `strstart - block_start + avail_in`, which every tail step conserves
(`ds_brk_move`; A1 uses the loop's `avail_in < entry → block_start = strstart`, `ds_m1_bkss`). `dsTailFixed` now
also holds `w_size` and `pending_buf_size`. `DeflateStoredEmitA` (`ds_emit_out`: the final block makes
`pending = header + len ≥ avail_out`, so `flush_pending` leaves `avail_out = 0`; else `avail_in = 0 ∧ flush = 0`),
`DeflateStoredEmitB` (`ds_tailSt_own`: `DsTailSt` across `_tr_stored_block`), `DeflateStoredEmitC`
(`ds_tailSt_flush`: `DsTailSt` across `flush_pending`, output relation via `ds_out_write`/`ds_out_keep`),
`DeflateStoredEmitD` (`dsTailEmitEndOk_holds`).

C6: the proof runs against `DeflateStoredPre2 = DsStoredPreW ∧ S3`, where `DsBlockPreW` is `DeflateBlockPre`
with `availOut > 0 ∧ Writable next_out availOut` weakened to `True ∧ (availOut = 0 ∨ Writable ...)` (conjunct
positions unchanged). The two uses of the entry `Writable` take the disjunction (Entry: the loop-state disjunct;
B4: an iteration ran, so the entry `avail_out > 0`; `ds_link`: only when output was written). Both top-level
specs come from `deflateStoredSpec2` by `ds_strengthenPre` (`DeflateStoredPreS`): `deflateStoredSpec` against
`DeflateStoredPre ∧ DsStoredS3` and `deflateStoredSpec0` against `DsStoredPre0 ∧ DsStoredS3` (`DsBlockPre0`: the
frozen block pre with exactly that conjunct replaced by `availOut = 0 ∨ Writable ...`).

No named obligations remain.

Thirteenth round (deflate spec pass 2, phase 1): `DeflateRestSlack` I1–I10 at every exit (`ds_restSlack_idle` /
`ds_restSlack_bs0` take `DsRestX`: `match_available = 0`, `prev_length < 3`, `last_flush ∈ [-2, 5]`, read from the
entry precondition by `ds_restX_of_pre` and carried by `dsTailFixed` / `dsLoopFrozenFields`, which now also hold
`match_available` and `prev_length`). M11 (`DeflateHeadHorizon`): unchanged-field frames by `of_reads`, `strstart`
increase by `ds_hz_ssUp`, the level-0 slide (`strstart -= w_size`, `matches` 0 → 1) by `ds_hz_slide` /
`ds_hz_of_matches` (`SlideB`/`SlideH`) and `ds_hz_gen` (`A1bcX`/`A1bcY`); `matches = 2` (A1) makes it vacuous.

Fourteenth round (deflate spec pass 2, phase 2): the frozen `DeflateBlockPre` carries C6 and S3. `DsBlockPreW` is
it with the output clause split (`availOut = 0 ∨ Writable`, `availOut = 0 ∨ DisjointFrom`), S3 moved to
`DeflateStoredPre2`'s `DsAccOk` (`ds_acc_of_frozen`), and `status ≠ 666`. The loop/tail states and `DsOutRel`
weaken the output disjointness / preservation clauses to `aOE = 0 ∨ …` (`ds_or0`). `DsRetFacts` carries the new
post clauses (I11-post `r = 2 ∨ 3 → mav' = 0 ∧ sym_next = 0 ∧ block_start = strstart`, 20 with `flush ≠ 4`
from the `block_done` guard, 21, 22, 23); `DsRestX` adds `113 ≤ status ≠ 666`, giving I11 vacuously.
The one clause beyond the frozen pre is `DsNotFinish` (`status ≠ FINISH_STATE`): with `status = 666`,
`avail_in = 0`, `strstart = block_start`, `flush = Z_FINISH`, `bi_valid = 0`, `0 < avail_out < 5`, the first loop
breaks (`avail_out < have = 5`), the tail emits an empty last stored block (pending 5), `flush_pending` leaves
`pending = 5 - avail_out > 0`, return `finish_started`: clause 22 fails (tuple equal except `pending` 0 → > 0);
and with `status = 666`, `avail_in > 0` the exit has `block_start < strstart`: I11 fails.

Fifteenth round (phase 2c + errno readability): `DsNotFinish` is gone from the top type; the frozen
`DeflateBlockPre` now carries `status ≠ 666` (`ds_preW_of_frozen`, `ds_frozen_mono`). The finish clause
`look' = 0` comes from the invariant's level-0 idle-lookahead clause (`DeflateIdleLookExtra`:
`level = 0 → lookahead = 0`) at the exit memory (`ds_blockPost_of_tail`, `ds_blockPost_of_loop`). Rest-slack I12
is vacuous (`status ≠ 666`, `DsRestX`). The errno clause `ErrnoReadable mE os → ErrnoReadable m os` is a new last
conjunct of `StoredLoopState` and `DsTailSt`: state / window / `pending_buf` writes keep the errno block
(`ds_errno_ne_owned`, `ds_errno_congr`), the stream cell is not the errno block (`ds_errno_ne_sb`),
`flush_pending` by its post's errno clause, `read_buf` by `ErrnoReadable.of_readBufPost`, the
`zmemcpy(next_out, window + …)` by `ErrnoReadable.step_range` with `BytesConcAt.of_readable`.

Precondition: `DeflateStoredPre2 = DeflateStoredPre ∧ ∃ stBid flush, args = [.ptr stBid 0, .int .i32 flush] ∧
DsAccOk prog.tags m stBid`. After the consolidated spec pass S1 (`last_flush ≠ -2`) and S2 (`sym_next = 0`,
via `DeflateRestSlack` I3) follow from the frozen `DeflateStoredPre` (`ds_extra_of_pre`); the only local
clause left is S3 `DsAccOk` (the stream's `total_in`/`total_out`/`adler`/`data_type` readable).

S3 note (round 5): `flushPendingSpec`'s proof (`DeflateResetFlush.lean`) does establish `total_out` readable
internally (`hto_F`), but `dsSpecs` calls `flush_pending` through the frozen post, so the fact is not
available at the call site without re-deriving a stronger local spec; `DsAccOk` is kept.

Observation (not a mismatch): `TrStoredBlockPost` quantifies its `strmPtr` independently of the arguments;
it is pinned by the `strm` field read inside `DeflateStateInv` (used in `ds_flush_pre` with `ds_dw_unique`).
Mismatches: S1, S2 (round 1), S3 (round 3, re-checked round 4: `total_out` readability after
`flush_pending` at level 0; see `DeflateStoredSpec`). No new mismatch in rounds 4-9. `deflateStoredSpec` is the
frozen-typed form: precondition `DeflateStoredPre ∧ DsStoredS3` (S3 as the one named clause).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- `deflate_stored` against the corrected precondition `DeflateStoredPre2` (= the frozen
`DeflateStoredPre` plus S1 `last_flush ≠ -2`, S2 `sym_next = 0`, S3 stream accumulators initialized) and the frozen postcondition
`FrozenDeflateBlockPost`. The frozen field type itself (precondition `DeflateStoredPre`) is not provable:
see S1-S3 in `Zlib.Proof.DeflateStoredSpec`. -/
noncomputable def deflateStoredSpec2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_stored
      (DeflateStoredPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  deflateStoredSpecOf h userExt (dsBodyAVC_of (dsBodyA2VC_of (dsBodyA3VC_holds h userExt)))
    (dsBodyBVC_of (dsBodyB2VC_of (dsBodyB3VC_of (dsBodyB4VC_of (dsBodyB5VC_of (dsReadPreVC_holds h)
      (dsBodyB6VC_of (dsIterMemVC_of (dsIterStateVC_of (dsIterLoopVC_holds h)))))))))
    (dsTailVC_of (dsTail2VC_of (dsTailAVC_of (dsTailA1VC_of (dsTailA1aVC_of (dsTailA1aEndOk_holds h)) (dsTailA1bcVC_of (dsTailA1bcEndOk_holds h)) (dsTailA1dVC_holds h userExt) (dsTailNoUsedOk_holds h))) (dsTailBVC_of (dsTailT4VC_of (dsBlockDoneVC_holds h)))
      (dsTailCVC_of (dsTailC1VC_of (dsTailSlideVC_of (dsTailSlideAVC_holds h userExt) (dsTailSlideBVC_of (dsTailSlideBEndOk_holds h))) (dsTailFillVC_of (dsTailFill2VC_of (dsTailFillEndOk_holds h))) (dsTailNoFillOk_holds h)) (dsTailC2VC_of (dsTailC2aVC_of (dsTailC2bVC_of (dsTailThenVC_of (dsTailEmitVC_of (dsTailEmit2VC_of (dsTailEmit3VC_of dsTailFlushPreOk_holds dsTailEmitEndOk_holds)))) (dsTailElseOk_of (dsTailElseReadyOk_of dsTailElseTupleOk_holds))))))))

/-- `deflate_stored` against exactly the frozen precondition `DeflateStoredPre` and the frozen postcondition
`FrozenDeflateBlockPost`. -/
noncomputable def deflateStoredSpec0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_stored
      (DeflateStoredPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  ds_strengthenPre (deflateStoredSpec2 h userExt)
    (fun _ _ _ hp => ⟨ds_preW_of_frozen hp, ds_acc_of_frozen hp⟩)
    (fun hslot hp => ds_frozen_mono h hslot hp)

/-- Alias of `deflateStoredSpec0`. -/
noncomputable def deflateStoredSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_stored
      (DeflateStoredPre prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  deflateStoredSpec0 h userExt

end Zlib.Proof
