import Zlib.Proof.DeflateStoredBodyA3P
import Zlib.Proof.DeflateStoredTailC
import Zlib.Proof.DeflateStoredTail1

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

Remaining named obligations (the only hypotheses of `deflateStoredSpec2`):
* `DsTailA1VC`: `if (used) { ... }` (both branches, the slide, `block_start = strstart`) from `DsTailM1` to
  `DsTailA1`. Ingredients: `DsTailM1` carries `StoredLoopExit` (so `StoredLoopState` at loop exit, which via
  `ds_tailSt_of_loop` gives `DsTailSt`), `StoredLastFacts`, `StoredStrict` (for the `DsTailB` progress clause).
  The source of the copy is the consumed input `next_in - used`: `StoredLoopState`'s `next_in` clause keeps the
  entry pointer and `m.blocks ib = mE.blocks ib`, and `DeflateStoredPre` gives `Readable mE nInE aInE`.
  Reuse `fw_slide_win` / `fwWin_transfer` for the window invariant.
* `DsTailC1VC`: `have = window_size - strstart`, second slide, the `have` clamp, `if (have) { read_buf(...);
  strstart += have; insert += ...; }`, ending in `DsHwPre (DsTailD ...)`.
* `DsTailC2VC`: final section from `DsTailD`: `min_block`, `left`, the conditional `_tr_stored_block` +
  `block_start += len` + `flush_pending`, `if (last) bi_used = 8;`, and the return value; returns go through
  `ds_blockPost_of_tail` (+ `ds_tailSt_stwrite` / `ds_inv_setBiUsed` for `bi_used`); `r = 0` needs
  `availOut' = 0 ∨ (availIn' = 0 ∧ flush = 0)` and the strict emission clause; `r = 2` needs `availOut' = 0`.
  `DsTailD` (= `DsTailB` ∧ `last = 0`) may need strengthening for these.

Precondition differences (`DeflateStoredPre2` vs the frozen `DeflateStoredPre`), to be folded into the
consolidated spec: `DeflateStoredPre2 = DeflateStoredPre ∧ ∃ stBid flush, args = [.ptr stBid 0, .int .i32
flush] ∧ DeflateStoredExtra prog.tags m stBid ∧ DsAccOk prog.tags m stBid`, i.e. three extra clauses:
(S1) `last_flush ≠ -2`; (S2) `sym_next = 0`; (S3) `StreamAccumulatorsInit` of the stream (`DsAccOk`; the
preferred fix is the `FlushPendingPost` strengthening instead).

S3 note (round 5): `flushPendingSpec`'s proof (`DeflateResetFlush.lean`) does establish `total_out` readable
internally (`hto_F`), but `dsSpecs` calls `flush_pending` through the frozen post, so the fact is not
available at the call site without re-deriving a stronger local spec; `DsAccOk` is kept.

Observation (not a mismatch): `TrStoredBlockPost` quantifies its `strmPtr` independently of the arguments;
it is pinned by the `strm` field read inside `DeflateStateInv` (used in `ds_flush_pre` with `ds_dw_unique`).
Mismatches: S1, S2 (round 1), S3 (round 3, re-checked round 4: `total_out` readability after
`flush_pending` at level 0; see `DeflateStoredSpec`). No new mismatch in rounds 4-5.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- `deflate_stored` against the corrected precondition `DeflateStoredPre2` (= the frozen
`DeflateStoredPre` plus S1 `last_flush ≠ -2`, S2 `sym_next = 0`, S3 stream accumulators initialized) and the frozen postcondition
`FrozenDeflateBlockPost`. The frozen field type itself (precondition `DeflateStoredPre`) is not provable:
see S1-S3 in `Zlib.Proof.DeflateStoredSpec`. -/
noncomputable def deflateStoredSpec2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hA1 : DsTailA1VC h userExt) (hC1 : DsTailC1VC h userExt) (hC2 : DsTailC2VC h userExt) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_stored
      (DeflateStoredPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  deflateStoredSpecOf h userExt (dsBodyAVC_of (dsBodyA2VC_of (dsBodyA3VC_holds h userExt)))
    (dsBodyBVC_of (dsBodyB2VC_of (dsBodyB3VC_of (dsBodyB4VC_of (dsBodyB5VC_of (dsReadPreVC_holds h) (dsBodyB6VC_of (dsIterMemVC_of (dsIterStateVC_of (dsIterLoopVC_holds h))))))))) (dsTailVC_of (dsTail2VC_of (dsTailAVC_of hA1) (dsTailBVC_of (dsTailT4VC_of (dsBlockDoneVC_holds h))) (dsTailCVC_of hC1 hC2)))

end Zlib.Proof
