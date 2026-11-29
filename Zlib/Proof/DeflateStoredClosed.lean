import Zlib.Proof.DeflateStoredBodyA3P
import Zlib.Proof.DeflateStoredBodyB7
import Zlib.Proof.DeflateStoredInvBs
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
`DeflateStoredBodyB4` (`ds_postflush`: after `flush_pending`, the registers, `DeflateStateInv`, unconditional
`Writable next_out avail_out`, `0 ≤ block_start` (level 0, `DeflateIdleLookExtra`), `TypedCell`,
`StreamAccumulatorsInit`, window field/bytes below `strstart`), `DeflateStoredBodyB5` (`ds_memcpy_win_stmt`),
`DeflateStoredBodyB6` (`ds_copy_updates`: the four `+=`/`-=` field updates through `SymHeap2`),
`DeflateStoredBodyB7` (statement 17 complete, both `left` branches and the clamp: `dsBodyB4VC_of`,
raw mid-state `DsMidB4`/`DsCopyWin`), `DeflateStoredInvBs` (`ds_inv_setBlockStart0`: level-0 restatement of
`deflateStateInv_setBlockStart` for any `0 ≤ block_start' ≤ strstart`, `strstart - block_start' ≤ 2^30`;
the `z_stream` block-equality hypothesis is kept as in the original).

Remaining named obligations (the only hypotheses of `deflateStoredSpec2`):
* `DsBodyB5VC`: statement 18 from `DsMidB4` (`if (len) { read_buf(strm, next_out, len); next_out += len;
  avail_out -= len; total_out += len; }`) and then `StoredIterEnd`. Blocker: `DsCopyWin` records the
  statement-17 writes as a `SymHeap2` (field-level) relation; `ds_inv_setBlockStart0` needs byte-level
  preservation of `internal_state` offsets 212..5968 (`hrv`) and an unchanged `z_stream` block. Either
  re-prove `ds_copy_updates` with the byte-level write relation used by `DeflateBlocksFlushGlue`
  (`readVal_nat_unchanged`), or generalize `ds_inv_setBlockStart0`'s `hsb` to the five
  `DeflateStateInv.congr_blocks` fields. Then `ReadBufPre` at the post-17 state (next_out is disjoint from
  `sb`/owned, `len ≤ avail_in` from statement 6), `ReadBufPost` frame, and `StoredLoopState` re-establishment
  (`avail_out` drops by `left + len + 5 - ...`; `pending' = 0`).
* `DsTail2VC`: everything after `used -= s->strm->avail_in;` (proved in `DeflateStoredTail1`:
  `dsTailVC_of`, mid-state `DsTailM1`), from `DsTailM1` to `FrozenDeflateBlockPost`: the
  `if (used)` window copy with its two slide branches, `high_water`, the `last` / `flush` early returns, the
  fill section, and the final stored block. Use `StoredBreakFacts` for `r = 2 → avail_out' = 0` and `r = 0`.

Observation (not a mismatch): `TrStoredBlockPost` quantifies its `strmPtr` independently of the arguments;
it is pinned by the `strm` field read inside `DeflateStateInv` (used in `ds_flush_pre` with `ds_dw_unique`).
Mismatches: S1, S2 (round 1), S3 (round 3, `total_out` readability after `flush_pending` at level 0).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- `deflate_stored` against the corrected precondition `DeflateStoredPre2` (= the frozen
`DeflateStoredPre` plus S1 `last_flush ≠ -2`, S2 `sym_next = 0`, S3 stream accumulators initialized) and the frozen postcondition
`FrozenDeflateBlockPost`. The frozen field type itself (precondition `DeflateStoredPre`) is not provable:
see S1-S3 in `Zlib.Proof.DeflateStoredSpec`. -/
noncomputable def deflateStoredSpec2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hB5 : DsBodyB5VC h userExt) (hT2 : DsTail2VC h userExt) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_stored
      (DeflateStoredPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  deflateStoredSpecOf h userExt (dsBodyAVC_of (dsBodyA2VC_of (dsBodyA3VC_holds h userExt)))
    (dsBodyBVC_of (dsBodyB2VC_of (dsBodyB3VC_of (dsBodyB4VC_of hB5)))) (dsTailVC_of hT2)

end Zlib.Proof
