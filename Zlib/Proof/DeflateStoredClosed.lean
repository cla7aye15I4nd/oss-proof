import Zlib.Proof.DeflateStoredBodyA3P
import Zlib.Proof.DeflateStoredIterE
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

Remaining named obligation (the only hypothesis of `deflateStoredSpec2`):
* `DsTail2VC` (not started): everything after `used -= s->strm->avail_in;` (`DeflateStoredTail1`:
  `dsTailVC_of`, mid-state `DsTailM1`, which carries `StoredLoopExit`, i.e. `StoredLoopState` at loop exit
  plus `StoredLastFacts`/`StoredBreakFacts`), from `DsTailM1` to `FrozenDeflateBlockPost`: the `if (used)`
  window copy with its two slide branches, `high_water`, `if (last) { bi_used = 8; return finish_done; }`, the
  `flush` early return, the fill section, and the final stored block. Plan: the tail changes frozen loop fields
  (`strstart`, `insert`, `matches`, `high_water`, `block_start`, `bi_used`), so generalize
  `ds_blockPost_of_loop` to a tail relation that keeps only the eight `DeflateBlockPost` frozen fields, then
  give each segment a transfer lemma in the style of `ds_loop_s5`/`ds_loop_s6`; the window-side invariant
  transfer can reuse `fwWin_transfer` / `fw_slide_win` (`DeflateFillWindowWinXfer` / `DeflateFillWindowSlideMain`).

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
    (hT2 : DsTail2VC h userExt) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_stored
      (DeflateStoredPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  deflateStoredSpecOf h userExt (dsBodyAVC_of (dsBodyA2VC_of (dsBodyA3VC_holds h userExt)))
    (dsBodyBVC_of (dsBodyB2VC_of (dsBodyB3VC_of (dsBodyB4VC_of (dsBodyB5VC_of (dsReadPreVC_holds h) (dsBodyB6VC_of (dsIterMemVC_of (dsIterStateVC_of (dsIterLoopVC_holds h))))))))) (dsTailVC_of hT2)

end Zlib.Proof
