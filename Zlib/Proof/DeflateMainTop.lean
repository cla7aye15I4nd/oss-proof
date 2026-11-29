import Zlib.Proof.DeflateMainEntry2
import Zlib.Proof.DeflateMainSafe
import Zlib.Proof.DeflateMainFrame
import Zlib.Proof.DeflateMainXLem
import Zlib.Proof.DeflateMainErrBody
import Zlib.Proof.DeflateMainLastFlush2
import Zlib.Proof.DeflateMainLeadThen
import Zlib.Proof.DeflateMainLeadElse
import Zlib.Proof.DeflateMainRebase
import Zlib.Proof.DeflateMainRankErr
import Zlib.Proof.DeflateMainRetPost
import Zlib.Proof.DeflateMainFinish
import Zlib.Proof.DeflateMainFinFlushed
import Zlib.Proof.DeflateMainInitIf
import Zlib.Proof.DeflateMainInitHdr
import Zlib.Proof.DeflateMainInitPsm
import Zlib.Proof.DeflateMainPsmPre
import Zlib.Proof.DeflateMainMid
import Zlib.Proof.DeflateMainDispatch
import Zlib.Proof.DeflateMainMid5
import Zlib.Proof.DeflateMainMid5Fl
import Zlib.Proof.DeflateMainInitDict
import Zlib.Proof.DeflateMainInitFfp

/-!
# `deflate()` — top-level packaging (`Zlib.Proof.DeflateMainTop`)

## FROZEN-SPEC CORRECTIONS REQUESTED

What `deflate()` needs in `Invariant.lean` / `FrozenSpecs.lean` so that it can be proved against FROZEN
predicates with no local additions. Line numbers refer to `Zlib/Deflate.lean`.

**C1. `DeflatePost`, clause 12 (no-output implies no input left): guard.**
Frozen: `(flush.toInt ≠ 4 ∨ status ≠ some 666) → availIn' = 0`. Requested:
`readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666 → availIn' = 0`.
Why: at `FINISH_STATE` with `avail_in ≠ 0`, `deflate` returns `Z_BUF_ERROR` (l. 758) with neither counter moved,
so the frozen clause fails for `flush ≠ Z_FINISH`. Other exits: as in the frozen clause. Discharges
`DeflatePostC` clause 12 (`DeflateMainPostC`).

**C2. `DeflatePost`, clause 15 (`Z_OK` implies progress): guard (c).**
Requested (replacing the frozen guardless form):
`wrap0 ≠ 0 → hd0 = .null → 0 ≤ flush.toInt → flush.toInt ≤ 4 →
  (0 < availIn ∨ flush.toInt = 4 ∨
    (flush.toInt ≠ 0 ∧ readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666)) →
  r.toInt = 0 → availIn' < availIn ∨ availOut' < availOut`.
Counterexamples to the frozen form: (i) `BUSY_STATE`, `pending = 0`, `lookahead = 0`, `last_flush = −1`,
`deflate(Z_NO_FLUSH)` with `avail_in = 0`: l. 753 does not fire (RANK 0 > −2), the block call (l. 932) is skipped,
l. 972 returns `Z_OK` with no progress; (ii) the same at `FINISH_STATE` with `Z_SYNC_FLUSH`.
Why (c) holds: `Z_FINISH` gives progress from the leading `flush_pending` (l. 747), the INIT/gzip header,
`finish_started` (output filled), `finish_done` + trailer (l. 973-990, at least 1 byte since `avail_out > 0`),
or returns `Z_STREAM_END` (wrap ≤ 0); `avail_in > 0` at 666 is `Z_BUF_ERROR` (l. 758); flush in 1..3 off 666 calls
a block function, whose `block_done` exit writes `_tr_align` / `_tr_stored_block` bytes, then `flush_pending`.
UNCHECKED: the block-function step (needs each block function to return `block_done` / finish with output or
pending bytes when `flush ≠ 0`; not yet proved in `DMDBDone`).
`Compress` then needs, at the `deflate` call of `compress2` (sub-step 3 of the loop, `Compress.lean` ~l. 2434):
`srcLen1.toNat ≠ 0 → avIn1.toNat ≠ 0` (after `if (stream.avail_in == 0) { stream.avail_in = sourceLen > max ?
max : (uInt)sourceLen; sourceLen -= stream.avail_in; }`: if `avail_in` was nonzero it stays; else
`sourceLen' ≠ 0` forces `sourceLen > max`, so `avail_in = max > 0`). With it, `flush = Z_NO_FLUSH` gives
`0 < availIn`, and `Z_FINISH` gives `flush = 4`.

**C3. `DeflatePost`: the four consumer clauses (now `DeflateX`, `DeflateMainSpec`), verbatim as defined there:**
(a) `DeflateNoFlushDrains`: `flush = 0 → r ≠ -2 → avail_out' ≠ 0 → avail_in' = 0` (every `Z_NO_FLUSH` exit drains
the input or fills the output; exits l. 750, 755, 760, 791, 946, 966, 972);
(b) `DeflateProgressG`: output progress lowers `deflateFlushMeasure` (gzwrite termination);
(c) `DeflateRepeatIdle`: entry `last_flush = flush ≠ 4`, `avail_in = 0`, `pending = 0`, `avail_out > 0` →
`r ∈ {−5, −2}` and `avail_out' = avail_out` (l. 753);
(d) `DeflatePendingDrained`: `r ≠ -2 → avail_out' ≠ 0 → pending' = 0` (every non-error exit runs `flush_pending`
to completion or fills the output). All four are proved on every finished path. UNCHECKED: the gzip-state, dispatch
and trailer paths still open.

**C4. `DeflateStateInv`: `last_flush ∈ [-2, 5]`** (`DMExtra.lastFlushRange`, `DeflateSafeOblW2.lfRange`):
`∀ lf, readIntField? tags m s "internal_state" "last_flush" = some lf → -2 ≤ lf ∧ lf ≤ 5`.
Why: writers are `deflateResetKeep` (l. 405, −2), `deflate` (l. 745 `flush ∈ [0,5]` after the l. 732 check; −1 at
l. 750-966), `deflateCopy` (copy). Needed so `RANK(old_flush)` (l. 753) cannot overflow. An invariant clause
(it must hold for any legal stream), established by `deflateInit2_` (via `deflateReset`) and preserved by every
deflate-family function. UNCHECKED: `deflateParams` / `deflateCopy` preservation proofs.

**C5. `DeflateStateInv`: M11 (hash heads are behind the window)** (`DMExtra.m11`, `DeflateSafeOblW2.m11`):
`(level ≠ 0 ∨ matches = 0) → dmM11HeadClause tags m dw` (`DeflateMainSpec`: every `head[i]`, `i < hash_size`, is
`0` or `head[i] + 3 ≤ strstart + lookahead`). Why: `INSERT_STRING` stores `strstart`; `slide_hash` (l. 69)
subtracts `w_size` saturating at 0; `CLEAR_HASH` (l. 956, `lm_init` l. 426, `deflateParams` l. 580, `deflateSetDictionary` l. 323) zeroes; `deflate_stored`
does not insert. Writers of `head`/`strstart`/`lookahead`: `deflateSetDictionary`, `fill_window`, `deflate_fast`,
`deflate_slow`, `deflate_rle`/`deflate_huff` (no inserts), `deflate_stored`, `deflateParams`, `deflateResetKeep`,
`deflate` (l. 956-961). Needed by the `deflate_fast`/`deflate_slow` preconditions (`longest_match` bound).
UNCHECKED at all writers.

**C6. `DeflateBlockPre` (`Invariant.lean` l. 8610): drop `availOut > 0`.** Requested:
`(availOut = 0 ∨ Writable m nextOut availOut)` in place of `availOut > 0 ∧ Writable m nextOut availOut` (keep the
disjointness for `availOut ≠ 0`). Why (finding Z4, second agent): the INIT block (zlib header) and the gzip header
states can drain `pending` into an exactly-full output, so `deflate` reaches the dispatch (l. 932) with
`pending = 0`, `avail_out = 0`. The block functions cope: every output write goes through `flush_pending`
(no-op at `avail_out = 0`) and `FLUSH_BLOCK` returns `need_more` / `finish_started` when `avail_out == 0`
(macro `FLUSH_BLOCK`, l. 1145); `deflate_stored`'s first loop breaks at once (`avail_out < have`). Exits that
must establish the post with `avail_out = 0`: all block-function returns. UNCHECKED for all five block functions.
Consumer clauses at the dispatch returns reached with `avail_out = 0`: `DeflatePendingDrained` and
`DeflateNoFlushDrains` are vacuous (`avail_out' ≠ 0` premise); clause 15 holds because the header bytes were
output since `m3`.

**C7. `FrozenDeflateBlockPost`: one return-value clause — ALREADY FROZEN (withdrawn).** The frozen
`DeflateBlockPost` (`Invariant.lean` l. 8619) already states `(r.toInt = 1 ∨ r.toInt = 3 → pend' = 0 ∧ … ∧
availIn' = 0 ∧ look' = 0 ∧ mav' = 0)`; nothing to add. The code arguments below are kept for the record.
Why (finding Z2): `block_done` / `finish_done` are returned only after the input is consumed (`deflate_stored`:
`block_done` needs `avail_in == 0`, `last` needs `len == left + avail_in`; `deflate_fast` / `slow` / `rle` / `huff`:
the loop ends with `lookahead == 0` after `fill_window` found no input). Needed by the trailer (`DMTrlPre`'s drain
clause for every flush). UNCHECKED for all five block functions. (Finding Z1, `finish_done → pending = 0`, is already
in the frozen post: `ds_finishDone_pending0`; the trailer entry gets `pending = 0` from it on the `finish_done` path
and from `DMDispPre` on the skip path, where status is already `FINISH_STATE`.)

**18 (C8). Invariant / `DMDBPre`: `match_available ≠ 0 → strategy selects deflate_slow`.** `DeflateFastPre`
(fast / rle / huff) needs `match_available = 0`; only `deflate_slow` leaves it set, and the selection is fixed
between `deflateParams` calls (which flush first). UNCHECKED. Carried as `DMDBGapC8`.

**19. `DMTrlPre` (frozen boundary): drop `DMMid`'s conjunct `status mm = 666 → status m3 = 666`.** False on the
`finish_done` path: the dispatch writes `status = FINISH_STATE` in this call (`m3` has 113), then falls through to
the trailer. `DMDBFinDone` is unprovable as stated; the conjunct is only needed at `DMGzPre` / `DMDispPre`.

**20. `DeflateBlockPost`: add `r.toInt = 1 → flush.toInt ≠ 4`.** `block_done` is never returned under
`Z_FINISH` (`deflate_stored` l. 1241: `flush != Z_FINISH` guard; fast l. 1336, slow, rle, huff: `if (flush ==
Z_FINISH) { FLUSH_BLOCK(s, 1); return finish_done; }` precedes `return block_done`). Needed for the `block_done`
fall-through to `DMTrlPre`'s `flush = 4 → status = 666` (`DMDBDone`).

**21. `DeflateBlockPost`: add `r.toInt = 0 → availOut' ≠ 0 → pend' = 0`.** Every block function that emits a
block calls `flush_pending` right after (`FLUSH_BLOCK_ONLY`; `deflate_stored` l. 1182→1189 and l. 1275→1277), and the entry has
`pending = 0`, so `need_more` with output space left has nothing pending. Needed for `DeflatePendingDrained` at the
`need_more` return (`DMDBRetMeas2`). UNCHECKED beyond this source reading.

**22. (suspected) `DeflateBlockPost`: strict progress at `finish_started`.** For `r = 2` the post gives only
`t1.1 ≤ t0.1` (first two components); with `status` already `FINISH_STATE` at entry (so `lookahead ≠ 0` by the
dispatch guard) the emit tuple of the return can fail `Tuple5Lt` unless the post says the lookahead was consumed.
Open; carried inside `DMDBRetMeas2`.

**23. `DeflateBlockPost`: strict progress whenever output was produced at `need_more` / `block_done`.**
The post gives `Tuple5Lt t1 t0` only for `availOut' = 0 ∧ availOut ≥ 8`; the dispatch's `DeflateProgressG`
needs it for every `availOut' < availOut` when no output was produced before the block call (residue in
`DMDBRetMeas5`). UNCHECKED.

**24. `DeflateBlockPost`: carry M11 (`dmM11HeadClause`).** `DMMid` (hence `DMTrlPre`) re-establishes `DMExtra`
after the block call, whose `m11` field the block post does not state (needed by `DMDBFinDone`, `DMDBDone`).

**25 (Z10). Loop annotations — RESOLVED locally (no spec change).** Segments take their annotation
existentially (`DeflateMainGz.DMGzStatesE`, `DMDispatchE`, `DMTrailerE`: `∃ ann, AnnStmt.eraseList ann =
AnnStmt.eraseList <segment> ∧ vcStmtListGen … ann`); the chain above them is operational (`DMSemL`,
`DeflateMainSem` / `DeflateMainSemChain` / `DeflateMainSemTop`) and the spec comes from the body obligation
(`dmFrozenSpecOfBody`, `deflateSpecWE`). A `do … while (0)` needs only the fixed invariant
`fun s0 n s => n = 0 ∧ s = s0`.

**26 (Z7). Invariant: header status ⇒ `sym_next = 0`.** Not in `DeflateStateInv` (only `level = 0 → sym_next = 0`
in the at-rest slack). True: `_tr_init` (via `deflateReset`) zeroes `sym_next`, only the block functions tally,
and they run only at `BUSY` / `FINISH`. Carried as `DMGzGapZ7` (`DeflateMainHdrPre2`).

**27 (Z9). `DeflatePre`: keep the contract's NULL-field clauses.** The contract requires `status = 69 → extra = NULL
→ gzindex = 0` and `status = 73 → name = NULL → gzindex = 0`; `DeflatePre` (`FrozenSpecs.lean` l. 2290–2300) keeps
only the non-NULL bounds (`gzidx ≤ extra_len % 65536`, `≤ strlen`). Needed because `deflateSetHeader` may replace
`gzhead` mid-header. Fall-through entries get `gzindex = 0` from the stores at the end of `GZIP_STATE` and of the
non-NULL `EXTRA` / `NAME` branches (second agent's side). Carried as `DMGzGapZ9`.

**28. `DeflatePost` consumer clause `DeflateLastFlushOut`** (gzwrite): true as stated:
`r.toInt ≠ -2 → availOut' ≠ 0 → readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "last_flush" ≠ some (-1)`.
Every `-1` store (l. 750, 791, 813, 853, 876, 898, 915, 927, 946, 966) follows a `flush_pending` that left `pending ≠ 0` or tested
`avail_out == 0`, i.e. `avail_out' = 0`; the only exit that does not write `last_flush` is the entry `Z_BUF_ERROR`
(`avail_out == 0`, so `avail_out' = 0`) and the `Z_STREAM_ERROR`s. Frozen-predicate change. Not yet threaded.

**29. `DeflatePost` consumer clause `DeflateNotFinishState`** (gzwrite): true as stated:
`r.toInt ≠ -2 → flush.toInt ≠ 4 → readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666`.
Entry rejects `status == 666 ∧ flush ≠ Z_FINISH` (l. 739); `666` is stored only on `finish_started` /
`finish_done`, which the frozen `DeflateBlockPost` ties to `flush = 4` (`r = 2 ∨ r = 3 → flush.toInt = 4`).
Frozen-predicate change. Not yet threaded.

**30. (`deflateParams` P2) invariant clause:** `readNatField? tags m s "internal_state" "sym_next" = some sn → sn ≠ 0 →
∃ bs ss, readIntField? … "block_start" = some bs ∧ readNatField? … "strstart" = some ss ∧ bs < ss`. True at rest
(each tallied symbol advanced `strstart` past `block_start`; `FLUSH_BLOCK` resets both). `deflate()` writes
`strstart` / `block_start` only in the `block_done` reset (l. 958), where the frozen block post gives
`sym_next = 0`; so the return paths preserve it given a block-post clause carrying it. Invariant clause +
block-post clause.

**28–30 as Lean (`DeflateMainXExtra`):** `DeflateLastFlushOut`, `DeflateNotFinishState`, `DeflateSymNextRest`,
`DeflateXExtra` (their conjunction) and `DeflateXFull := DeflateX ∧ DeflateXExtra`. The spec pass should freeze
`DeflateXFull` as the consumer clauses (in its isolated copy `DeflateX` can simply become `DeflateXFull`). Not yet
a conjunct of `DeflateX` in the main tree: `DeflateX` / `DeflateXCL` are built by anonymous constructors on every
return path, including the gzip-state and trailer proofs that this chain imports, so an in-place edit breaks the
whole chain until all return paths prove the new clauses. Owed per return path: `DeflateXExtra prog gEnv m3 args
ret m'` with `m3` the memory after the `last_flush` write (rebased to the entry memory as `DeflateX` is, via
`DeflateStateInv m3 … dw`).

**Gap hypotheses → the frozen clause that discharges each** (structure `DeflateGaps`, `DeflateMainAll`):
* `gz7` = `DMGzGapZ7` ← 26 (invariant: header status ⇒ `sym_next = 0`).
* `gz9` = `DMGzGapZ9` ← 27 (`DeflatePre` keeps the NULL-field `gzindex = 0` clauses).
* `c6` = `DMDBGapC6` ← C6 (`DeflateBlockPre` without `availOut > 0`).
* `c8` = `DMDBGapC8` ← 18 (invariant: `match_available ≠ 0 → strategy selects deflate_slow`).
* `blockPostX` = `DMBlockPostX` ← 21, 22, 23 (block-post clauses; exact texts in `DMBlockPostX`).
* `gap19` = `DMDBGap19` ← 19 (local boundary `DMTrlPre` without `status mm = 666 → status m3 = 666`).
* `gapM11` = `DMDBGapM11` ← 24 (block post carries `dmM11HeadClause`).
* `lfRange` ← C4 (`last_flush ∈ [-2, 5]` in the rest predicate, read off `DeflatePre`).
* `m11` ← C5 (M11 in the rest predicate, read off `DeflatePre`).
* `done` = `DMDBDoneParts6` (`DeflateMainDoneInv`): every statement of the `block_done` branch, the `_tr_*`
  preconditions and steps, `FlushPendingPre`, and the state invariant after `CLEAR_HASH` + the `lookahead == 0`
  reset (`dm_ch_inv`) are proved. Left: (a) request 31, (c) the `avail_out == 0` return post, (d) `DMTrlPre` on the
  fall-through. (c) and (d) are NOT provable as stated: see 33.

**31. `TrAlignPost`: `∀ bv', readIntField? prog.tags m' sPtr "internal_state" "bi_valid" = some bv' → bv' < 8`.**
Holds: `_tr_align` ends in `bi_flush`, whose post (`BiFlushPost`) leaves `bi_valid ∈ {0, bv - 8, bv}` with
`bv < 8` after the reduction; the frozen `TrAlignPost` drops it. Block-post-style clause for the Trees pass.

**32. `TrAlignPost`: `pend + 1 ≤ pend'`.** `_tr_align` emits 10 bits (`send_bits(STATIC_TREES<<1, 3)` +
`send_code(END_BLOCK)`) and then `bi_flush`: from `bi_valid < 8` at entry at least one byte reaches `pending`.
Needed by `DMTrlPre`'s progress clause `aI' < aI ∨ aO' < aO` on the `Z_PARTIAL_FLUSH` fall-through.

**33. `DeflateXCL` / `DMMid`: `DeflateProgressG` relative to `m3` is too strong — must use the entry `last_flush`.**
Both state `DeflateProgressG prog gEnv m3 args m'` (measure at `m3`, where `last_flush = flush` has already been
stored, so `deflateFlushMeasure`'s 4th component has no `+8` credit and its guard is vacuous). Counterexample on
the `block_done` path: entry `last_flush = Z_NO_FLUSH`, `flush = Z_FULL_FLUSH`, `avail_in = 0`, `pending = 0`,
`avail_out = 3`, no block progress: `_tr_stored_block` adds 5 bytes, `flush_pending` drains 3 → return with
`pending = 2`: measure `(…, 2, 1)` vs `(…, 0, 0)` at `m3`: not `Tuple5Lt`. Relative to the ENTRY memory (as in
`DeflateX`) it holds (`+8` credit). The fall-through is the same with `pending = 0` (equal tuples). Fix (local
boundary, both agents' files): replace it in `DeflateXCL` and `DMMid` by the `lf`-aware form, i.e. the reference
tuple `(t₁, t₂, t₃, pend(m3) + (if lf = flush ∨ lf = -1 then 0 else 8), if lf = -1 then 1 else 0)` with the
guard `lf = -1 → 8 ≤ availOut` (weaker than the current clause, so every existing proof adapts by one lemma).

**Trailer-entry facts (second agent, `DeflateMainXExtra`):** `DMTrlFinFlush` (`status m3 = 666 → flush = 4`)
and `DMTrlSymRest` (the `sym_next` rest clause at the trailer entry), packaged as `DMTrlPreX := DMTrlPre ∧ …`.
They replace `DMTrlPre` in the dispatch / trailer interface at the `DeflateX` flip; `DMTrlPre` itself is not
appended in place because `dmt_extra_of` (`DeflateMainTrlPost`) reads its last conjunct by position. At the flip:
`DMTrlFinFlush` needs the entry check `status == FINISH_STATE && flush != Z_FINISH → Z_STREAM_ERROR` carried in
`DMMid` (a new `DMMid` conjunct, local boundary); `DMTrlSymRest` comes from gap 30 (block post / rest predicate).

**Classification for the spec pass** (exact texts above): frozen-predicate changes: 1 (C1), 2 (C2), 3 (C3),
6 (C6, `DeflateBlockPre`), 19 (`DMTrlPre`, local boundary), 27 (`DeflatePre`), 28, 29; invariant clauses:
4 (C4 / correction 11), 5 (C5, M11), 13 (`pendOut`, derivable), 18, 26, 30; block-post clauses: 20, 21, 22, 23
(Lean text in `DMBlockPostX`, `DeflateMainDBRetT`), 24 (M11 after a block call), 30; withdrawn / resolved: 7, 12
(= C1), 15 (= C2), 25. Items 8 (`DeflateProgressG`, part of C3), 9 and 10 (`DMExtra` at-rest facts, derived from
`DeflatePre`'s `DeflateRestSlack`) need no frozen change. 14, 16, 17 are not recorded in these files.

**Not needed** (derivable now): `pendOut` (`pending = 0 → pending_out = pending_buf`) follows from the invariant's
`pending = 0 → pOutOff = 0`; the slack / `bi_valid < 8` facts follow from `DeflatePre`'s `DeflateRestSlack`
(proved in `DeflateSafeOblW2.toW`). `ZErrmsgReady` comes from `LibGlobalsOk`.

## Hand-off (newest state, read this first)

Round 17 (CURRENT STATE, 04:50): `DeflateMainAll` green; `deflate_safe`, `deflateSpecW(F)`, `deflateSpecW(F)D`
take only `DeflateGaps`, whose six fields are spec-pass phase-2 items:
* `gz9 : DMGzGapZ9` — `DeflatePre` keeps the contract's NULL-field clauses (`status = 69 → extra = NULL →
  gzindex = 0`, `status = 73 → name = NULL → gzindex = 0`), item 27;
* `c6 : DMDBGapC6` — `DeflateBlockPre`: `availOut = 0 ∨ Writable m nextOut availOut` in place of
  `availOut > 0 ∧ …`, item C6;
* `c8 : DMDBGapC8` — `match_available = 0` when the dispatch selects `deflate_fast` / `rle` / `huff` (rest
  predicate or those block pres), item C8;
* `blockPostX : DMBlockPostX` — `DeflateBlockPost`: `r = 0 → availOut' ≠ 0 → pend' = 0`; `r = 2 ∧ status = 666 →
  Tuple5Lt t1 t0`; `(r = 0 ∨ r = 1) → availOut' < availOut → Tuple5Lt t1 t0`, items 21–23;
* `blkDoneFlush : DMBlkDoneFlush` — `DeflateBlockPost`: `r = 1 → flush ≠ 0 ∧ flush ≠ 4`, item 20;
* `gap19 : DMDBGap19` — `DMTrlPre` drops `DMMidL`'s conjunct `status mm = 666 → status m3 = 666` (false at
  `finish_done`), item 19.
Correction 34: `DeflateProgressGC` (in `DeflatePostW`) and `DeflateProgressGL` carry the guard
`last_flush = flush → flush ∉ {0, 4} → pending ≠ 0 → 8 ≤ avail_out`; the internal m3-relative form is
`DeflateProgressG`. `DMAcctAt` (output accounting of the leading `flush_pending`) is the last conjunct of
`DMGzPre` and of `DMDispPre`; `DMGzPre` also ends with `status < 113 → sym_next = 0` (ex-`gz7`). `doneRest`:
`DeflateMainDoneFall` (`dm_done_fall_core`, `dm_done_ret_core`).


Round 16b (newest): correction 34 is in (`DeflateProgressGC` in `DeflatePostW`, the `lf = flush ∧ pending ≠ 0`
guard in `DeflateProgressGL`). `doneRest` is proved: `DeflateMainDoneFall` (`dm_done_fall_core`: `DMTrlPre` on the
fall-through; `dm_done_ret_core`: the `avail_out == 0` return with `DeflatePostWFCL`), from the step lemmas of
`DeflateMainDoneStep` (`DMLocalH`, `dm_ch_localH`, `dm_step_hfl`) and the arithmetic of `DeflateMainDoneMeas`.
`gz7` is gone: `DMGzPre` gained the last conjunct `status < 113 → sym_next = 0`, proved at its four construction
sites (Mid5 via I7 at the entry, Mid5Fl via I7 at `m5`, InitBF / InitFall vacuous at `status = 113`).
`gapM11`, `lfRange`, `m11`, `symRestBlk`, `symRestPre` are proved (`DeflateMainGapsP1`). Remaining own gap:
`dispAcct` (`DMDispAcct`, the leading `flush_pending`'s output accounting at the dispatch entry), to become a
conjunct of `DMDispPre`.

Round 16 (newest, OPEN DISCREPANCY): `DeflateProgressG` / `DeflateProgressGL` are FALSE at the `block_done`
`avail_out == 0` return when the entry `last_flush = flush` and `pending ≠ 0` with `avail_out < 8`
(after a completed `Z_SYNC_FLUSH`, `deflatePrime(strm, 16, v)` leaves `pending = 2`; `deflate(strm, Z_SYNC_FLUSH)`
with `avail_in = 0`, `avail_out = 3` returns `Z_OK` with `pending = 4`, `last_flush = -1`; components 1–3
unchanged, so `(…, 4, 1) ≮ (…, 2, 0)`; `DeflateMainDoneMeas.dm_done_ret_cex`). Proposed fix: premise
`lf = -1 ∨ lf = flush → 8 ≤ availOut` (`dm_done_ret_meas`). Also needed for that return (and for the frozen
`DeflatePostC` emit clause there): the output accounting of the leading `flush_pending` at the dispatch entry
(`aO3 ≤ aOm + pending3`, not in `DMDispPre`), and the block-post clause `r = 1 → flush ≠ 4`.

Round 14–15 (newest): the `DeflateX` flip is done. Frozen-to-be post: `DeflatePostWF := DeflatePostW ∧
DeflateMain.DeflateXExtra` (`DeflateMainSpec`); the body proves `DeflatePostWFT` (sym clause under the entry rest
clause), the continuations return `DeflatePostWFC` / `DeflatePostWFCL` (`DeflateXExtraC`: not-finish under
`DeflateEntryFin`, sym under `DeflateSymRestAt` of the base memory). Correction 33: `DeflateXCL` uses
`DeflateProgressGL … lf`; `DMTrlPre` starts with `DMMidL` (the same fix); `DMMid` and `DMTrlPre` end with the
conditional `sym_next` carry (`DeflateSymRestAt m3 … m3 → DeflateSymRestAt m3 … mm`). Summary leaf
`DeflateMainAll`: `deflate_safe`, `deflateSpecW` / `WD` (post `DeflatePostW`), `deflateSpecWF` / `WFD`
(post `DeflatePostWF`), one structure `DeflateGaps`. New spec-pass items: `symRestBlk` (`DMBlockSymRest`, block
post), `symRestPre` (rest predicate), `trAlignBiValid` (`DMTrAlignBiValid`, request 31), `trAlignEmits`
(`DMTrAlignEmits`, request 32). The one remaining non-spec field is `doneRest` (`DMDBDoneRest`): the
`block_done` `avail_out == 0` return post and `DMTrlPre` on the fall-through, from `dmDoneOut` (which now also
carries the field frame `∀ fld ∉ dmDoneW, … m' … = … m2 …`, from `TrAlignPost` / `TrStoredBlockPost` and
`dm_ch_flds`). Plan: `PostC m3 → m'` (ret `-2`) by `dm_compose_in` with `dm_stepIn_of_blk` + `dm_stepIn_local`
(the `CLEAR_HASH` leg needs `DMCHOut → DMLocal`), then `dmt_compose` with `dmt_step_lfl` for the
`flush_pending` (+ `last_flush`) leg; the emit-tuple clauses as in `dmDBRetMeas2..4_of` (from `blockPostX`), the
pending component from `trAlignEmits` / the stored-block header.


Round 10 (newest): top theorem `deflate_safe_of_tail43` (`DeflateMainTop10`); the `block_done` branch is
`DMDBDoneParts3` (`DeflateMainDoneTail`): every statement's VC is proved (`dm_tr_align_vc`, `dm_tr_stored_vc`,
`dm_full_flush_vc`, `dm_done_tail_vc`, glue `dmDBDoneH_of`); left are semantic facts (callee pres, the
out-relation after the first `if`, the return post, `DMTrlPre` on fall-through). Z10 (loop annotations
chosen per segment): `DMDispatchE` / `DMTrailerE` (`DeflateMainSemTop`) and the second agent's
`DeflateMainGz.DMGzStatesE` are `∃ ann, AnnStmt.eraseList ann = … ∧ vcStmtListGen … ann`, composed operationally
(`DMSemL`, `DeflateMainSem`). The dispatch is re-annotated (`dmDispStmtsH`, `DeflateMainDispH`: `dmCfgH` gives
every loop `fun s0 n s1 => s1 = s0 ∧ n = 0`), so the `block_done` branch is `DMDBDoneH` (provable; `DMDBDone`
with the `False` `CLEAR_HASH` invariant is not). `CLEAR_HASH` itself: `dm_clear_hash_inv` (`DeflateMainDoneCH`).
`postImp` is proved (`dmp_postImp`); `DeflateSafeOblW4` = `lfRange` + `m11`. Clauses 28–30 are not threaded:
`DeflateX` sits in the return continuation (`dmKBCL`) of every return path, incl. the second agent's gz and
trailer proofs, so adding them needs those proofs to establish them too.

Spec at the top: `DeflatePreW` / `DeflatePostW` (`DeflateMainSpec`). `DeflatePostW` = `FrozenDeflatePostC`
(the merged frozen `DeflatePost`, incl. its `DeflateRestSlack` conjunct, with two corrected clauses —
`DeflateMainPostC`: 12 is withdrawn but its guard `status ≠ FINISH` is kept, 15 the "Z_OK ⇒ progress" clause
guarded by `0 < avail_in ∨ flush ≠ Z_NO_FLUSH` and `status ≠ FINISH`) ∧ `DeflateX` =
`DeflateNoFlushDrains` ∧ `DeflateProgressG` ∧ `DeflateRepeatIdle` ∧ `DeflateMain.DeflatePendingDrained`.
Every proved return path proves all of it.

Continuations: `dmKB` → `dmKBC` (after the entry checks; `dm_kbc_le`) → `dmKBCL … lf` (after the `last_flush`
write; `dm3Tail'_of_rebase`).

Body after INIT_STATE: split in `DeflateMainMid` (`dm7Tail_of_parts`), boundary predicates in
`DeflateMainBoundary` (stable interface): `dmS`, `DMMid`, `DMGzPre`, `DMDispPre`, `DMTrlPre`; parts
`DMGzStates` / `DMDispatch` / `DMTrailer` (`DeflateMainMid`), statement lists `dmGzStmts` (5 status blocks),
`dmDispStmts`, `dmTrlStmts` (shape-checked by `dm_split_check`). Reusable: `dmC_stw` (status write as a partial
call, `DeflateMainMid5`), `dm_slack_of_ne`, `dm_slack_ffp`, `dm_pre_slack`, `dm_pre_congr` (`DeflateMainPreCongr`),
`dm_lf_rf` / `dm_st_rf` (field reads across the `last_flush` / `status` writes).

Proved this round: `DeflatePendingDrained` threaded everywhere; correction 15 adopted; `DMPsmPre`
(`DeflateMainPsmPre`); M11 in `DMExtra` (`m11`); the split; `DMMidOf5` both cases (`DeflateMainMid5`,
`DeflateMainMid5Fl`); dispatch condition and skip branch (`dmDispatch_of`, `DeflateMainDispatch`); the
preset-dictionary `putShortMSB` pair (`dm_dict_if`, `dmInitRest2_of`, `DeflateMainInitDict`; chaining lemmas
`dmPsmPre_step`, `dm_psm_adler` in `DeflateMainPsmStep`, reusable for the gzip header states).

Top-level theorems: newest are `deflateSpecWE` and `deflate_safe_of_tail35` / `36` / `37` in `DeflateMainSafeW3`
(Z10 mechanism: segment annotations existential, operational glue in `DeflateMainSem*`); before that
`deflate_safe_of_tail33` / `tail34` in `DeflateMainSafeW2`; older ones kept. Round 9 proved: `DMInitExitsB` (`dmInitExitsB_proved`, `DeflateMainInitB`,
`DeflateMainInitBF`), `DMTrailer` (second agent, `dmTrailer_proved`), `preImp` (`dm_preImp`,
`DeflateMainPreImp`), the dispatch return down to `DMDBRetMeas5` (`DeflateMainDBRet`, `DeflateMainDBRetT`),
`DMDBFinDone` down to `DMDBGap19` / `DMDBGapM11` (`DeflateMainDBFin`). Composition toolkit: `DMStepIn` /
`dm_compose_in` (`DeflateMainCompIn`), `dm_stepIn_of_blk`, `dm_stepIn_local` (`DeflateMainDBStep`).
Remaining hypotheses of `tail33`: `DMGzStates` (blocked by 25), `DMDBGapC6` (C6), `DMDBGapC8` (18), `DMDBRetMeas5`
(21–23), `DMDBDone` (20, 24, 25), `DMDBGap19` (19), `DMDBGapM11` (24), `DeflateSafeOblW3` (`postImp`, `lfRange`,
`m11`).

Remaining named hypotheses (exact): `DMInitRest3` (`DeflateMainInitDict`: INIT block after the dictionary `if`,
= adler32 / status / `flush_pending` / pending return; must end in `DMGzPre` or return), `DMGzStates`, `DMDispBody` (`DeflateMainDispatch`: block call + `bstate` handling, ends in
`DMTrlPre` or returns), `DMTrailer`, `DeflateSafeOblW` (`preImp`, `postImp`, `extra : … → DMExtraRest`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

/-- `deflate` against `DeflatePreW`; remaining: `DM3Tail'`. -/
noncomputable def deflateSpecW_of_tail3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht3 : DM3Tail' h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateMainSpecW h userExt B (dm_frameW prog gEnv m0 os0) dm_mono dm_xmono
    (deflateMainVC_of_tail1 h userExt B
      (dm1Tail_of h userExt B (dmErr_of_zErrmsg h userExt B)
        (dm2Tail_of h userExt B (dm3Tail_of h userExt B ht3))))

/-- `DMExtra` without `zerr` (which `ZlibInv` already carries): the at-rest stream-state facts. -/
def DMExtraRest (prog : Prog) (gEnv : Env) (m : Mem) (args : List Val) : Prop :=
  (∀ sb soff flush dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ sn se ss bs lvl bv,
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some sn →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" = some se →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl →
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
      sn + 3 ≤ se ∧ (ss : Int) - bs + 86 * ((se : Int) - sn) ≤ 2 ^ 30 + 1 ∧ (lvl = 0 → sn = 0) ∧ bv < 8) ∧
  (∀ sb soff flush dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lf, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf → -2 ≤ lf ∧ lf ≤ 5) ∧
  (∀ sb soff flush dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some 0 →
    readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0)) ∧
  (∀ sb soff (flush : BitVec IntKind.i32.bits) dw, args = [.ptr sb soff, .int .i32 flush] →
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    ∀ lvl mt, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mt →
      (lvl ≠ 0 ∨ mt = 0) → dmM11HeadClause prog.tags m dw)

theorem DMExtra.ofRest {prog : Prog} {gEnv : Env} {m0 m : Mem} {args : List Val}
    (hz : ZErrmsgReady prog.tags gEnv m0) (hr : DMExtraRest prog gEnv m args) : DMExtra prog gEnv m0 m args :=
  ⟨hz, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩

/-- Named hypothesis: the `ZlibInv` bridge, with the strengthened precondition. -/
structure DeflateSafeOblW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userWrite : BlockSet) :
    Prop extends DeflateSafeObl prog gEnv m0 os0 userWrite where
  extra : ∀ v owned m os args,
    ZlibInv prog gEnv m0 os0 v owned m os →
    deflate_contract.pre prog.tags owned v m args →
    Zlib.Spec.ArgsWellTyped prog deflate_contract.paramTys false args →
    DMExtraRest prog gEnv m args

/-- The `deflate_safe` field; remaining: `DM3Tail'`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (ht3 : DM3Tail' h userExt B) (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  (deflateSpecW_of_tail3 h userExt B ht3).to_contractSafe_inv rfl ⟨rfl, rfl⟩ h.prog_fnProtos_deflate rfl
    (fun p hp => by
      simp [deflateTU_fn_deflate] at hp
      rcases hp with rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hi hc hw => ⟨hobl.preImp v owned m os args hi hc hw, DMExtra.ofRest hi.2.2.2.1 (hobl.extra v owned m os args hi hc hw)⟩)
    (fun v owned m os args ret m' os' hi hc hw hpo => hobl.postImp v owned m os args ret m' os' hi hc hw hpo.1.1)

/-- `deflate` against `DeflatePreW`; remaining: `DMLeadRet`, `DMLeadRank`, `DM4Tail`. -/
noncomputable def deflateSpecW_of_tail4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hret : DMLeadRet h userExt B)
    (hrank : DMLeadRank h userExt B) (ht4 : DM4Tail h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail3 h userExt B
    (dm3Tail'_of_rebase h userExt B
      (dm3Tail'_of h userExt B (dmLeadThen_of h userExt B hret) (dmLeadElse_of h userExt B hrank) ht4))

/-- The `deflate_safe` field; remaining: `DMLeadRet`, `DMLeadRank`, `DM4Tail`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hret : DMLeadRet h userExt B) (hrank : DMLeadRank h userExt B) (ht4 : DM4Tail h userExt B)
    (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail3 h B
    (dm3Tail'_of_rebase h userExt B
      (dm3Tail'_of h userExt B (dmLeadThen_of h userExt B hret) (dmLeadElse_of h userExt B hrank) ht4)) hobl

/-- `deflate` against `DeflatePreW`; remaining: `DMLeadRet`, `DM4Tail`. -/
noncomputable def deflateSpecW_of_tail5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hret : DMLeadRet h userExt B) (ht4 : DM4Tail h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail4 h userExt B hret (dmLeadRank_of h userExt B (dmRankErr_of h userExt B)) ht4

/-- The `deflate_safe` field; remaining: `DMLeadRet`, `DM4Tail`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hret : DMLeadRet h userExt B) (ht4 : DM4Tail h userExt B)
    (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail4 h B hret (dmLeadRank_of h userExt B (dmRankErr_of h userExt B)) ht4 hobl

/-- `deflate` against `DeflatePreW`; the leading block is closed; remaining: `DM4Tail`. -/
noncomputable def deflateSpecW_of_tail6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht4 : DM4Tail h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail5 h userExt B (dmLeadRet_of h userExt B (dmRetPost_of h)) ht4

/-- The `deflate_safe` field; remaining: `DM4Tail`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (ht4 : DM4Tail h userExt B) (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail5 h B (dmLeadRet_of h userExt B (dmRetPost_of h)) ht4 hobl

/-- `deflate` against `DeflatePreW`; remaining: `DMFinishErr` (correction 12), `DM5Tail`. -/
noncomputable def deflateSpecW_of_tail7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hfe : DMFinishErr h userExt B) (ht5 : DM5Tail h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail6 h userExt B (dm4Tail_of h userExt B hfe ht5)

/-- The `deflate_safe` field; remaining: `DMFinishErr` (correction 12), `DM5Tail`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hfe : DMFinishErr h userExt B) (ht5 : DM5Tail h userExt B)
    (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail6 h B (dm4Tail_of h userExt B hfe ht5) hobl

/-- `deflate` against `DeflatePreW` / the corrected post; remaining: `DM5Tail`. -/
noncomputable def deflateSpecW_of_tail8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht5 : DM5Tail h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail7 h userExt B (dmFinishErr_of h userExt B (dmFinErrFlushed_of h userExt B)) ht5

/-- The `deflate_safe` field; remaining: `DM5Tail`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (ht5 : DM5Tail h userExt B) (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail7 h B (dmFinishErr_of h userExt B (dmFinErrFlushed_of h userExt B)) ht5 hobl

/-- `deflate` against `DeflatePreW` / the corrected post; remaining: `DMInitBlk`, `DM7Tail`. -/
noncomputable def deflateSpecW_of_tail9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hm5 : DMMidOf5 prog gEnv m0 os0) (hib : DMInitBlk h userExt B)
    (ht7 : DM7Tail h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail8 h userExt B (dm5Tail_of h userExt B (dm6Tail_of h userExt B hm5 hib ht7))

/-- The `deflate_safe` field; remaining: `DMInitBlk`, `DM7Tail`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hm5 : DMMidOf5 prog gEnv m0 os0) (hib : DMInitBlk h userExt B) (ht7 : DM7Tail h userExt B)
    (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail8 h B (dm5Tail_of h userExt B (dm6Tail_of h userExt B hm5 hib ht7)) hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMInitRest`, `DM7Tail`. -/
noncomputable def deflateSpecW_of_tail10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hm5 : DMMidOf5 prog gEnv m0 os0) (hir : DMInitRest h userExt B)
    (ht7 : DM7Tail h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail9 h userExt B hm5 (dmInitBlk_of h userExt B hir) ht7

/-- The `deflate_safe` field; remaining: `DMInitRest`, `DM7Tail`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hm5 : DMMidOf5 prog gEnv m0 os0) (hir : DMInitRest h userExt B) (ht7 : DM7Tail h userExt B)
    (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail9 h B hm5 (dmInitBlk_of h userExt B hir) ht7 hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMPsmPre`, `DMInitRest2`, `DM7Tail`. -/
noncomputable def deflateSpecW_of_tail11 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hm5 : DMMidOf5 prog gEnv m0 os0) (hpp : DMPsmPre prog gEnv m0 os0)
    (hr2 : DMInitRest2 h userExt B) (ht7 : DM7Tail h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail10 h userExt B hm5 (dmInitRest_of h userExt B hpp hr2) ht7

/-- The `deflate_safe` field; remaining: `DMPsmPre`, `DMInitRest2`, `DM7Tail`, `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail11 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hm5 : DMMidOf5 prog gEnv m0 os0) (hpp : DMPsmPre prog gEnv m0 os0) (hr2 : DMInitRest2 h userExt B)
    (ht7 : DM7Tail h userExt B) (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail10 h B hm5 (dmInitRest_of h userExt B hpp hr2) ht7 hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMInitRest2`, `DMMidOf7St`, `DMGzStates`,
`DMDispatch`, `DMTrailer`. -/
noncomputable def deflateSpecW_of_tail12 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hr2 : DMInitRest2 h userExt B)
    (hm5 : DMMidOf5 prog gEnv m0 os0) (hgz : DMGzStates h userExt B) (hdisp : DMDispatch h userExt B)
    (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail11 h userExt B hm5 (dmPsmPre_of h) hr2 (dm7Tail_of_parts h userExt B hgz hdisp htrl)

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail12`, plus `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail12 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hr2 : DMInitRest2 h userExt B) (hm5 : DMMidOf5 prog gEnv m0 os0) (hgz : DMGzStates h userExt B)
    (hdisp : DMDispatch h userExt B) (htrl : DMTrailer h userExt B)
    (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail11 h B hm5 (dmPsmPre_of h) hr2 (dm7Tail_of_parts h userExt B hgz hdisp htrl) hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMMidOf5`, `DMInitRest2`, `DMGzStates`,
`DMDispBody`, `DMTrailer`. -/
noncomputable def deflateSpecW_of_tail13 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hm5 : DMMidOf5 prog gEnv m0 os0) (hr2 : DMInitRest2 h userExt B)
    (hgz : DMGzStates h userExt B) (hdb : DMDispBody h userExt B) (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail12 h userExt B hr2 hm5 hgz (dmDispatch_of h userExt B hdb) htrl

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail13`, plus `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail13 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hm5 : DMMidOf5 prog gEnv m0 os0) (hr2 : DMInitRest2 h userExt B) (hgz : DMGzStates h userExt B)
    (hdb : DMDispBody h userExt B) (htrl : DMTrailer h userExt B)
    (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail12 h B hr2 hm5 hgz (dmDispatch_of h userExt B hdb) htrl hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMMidOf5Fl`, `DMInitRest2`, `DMGzStates`,
`DMDispBody`, `DMTrailer`. -/
noncomputable def deflateSpecW_of_tail14 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hfl : DMMidOf5Fl prog gEnv m0 os0)
    (hr2 : DMInitRest2 h userExt B) (hgz : DMGzStates h userExt B) (hdb : DMDispBody h userExt B)
    (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail13 h userExt B (dmMidOf5_of h hfl) hr2 hgz hdb htrl

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail14`, plus `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail14 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hfl : DMMidOf5Fl prog gEnv m0 os0) (hr2 : DMInitRest2 h userExt B) (hgz : DMGzStates h userExt B)
    (hdb : DMDispBody h userExt B) (htrl : DMTrailer h userExt B)
    (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail13 h B (dmMidOf5_of h hfl) hr2 hgz hdb htrl hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMInitRest2`, `DMGzStates`, `DMDispBody`,
`DMTrailer`. -/
noncomputable def deflateSpecW_of_tail15 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hr2 : DMInitRest2 h userExt B) (hgz : DMGzStates h userExt B)
    (hdb : DMDispBody h userExt B) (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail14 h userExt B (dmMidOf5Fl_of h) hr2 hgz hdb htrl

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail15`, plus `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail15 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hr2 : DMInitRest2 h userExt B) (hgz : DMGzStates h userExt B) (hdb : DMDispBody h userExt B)
    (htrl : DMTrailer h userExt B) (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail14 h B (dmMidOf5Fl_of h) hr2 hgz hdb htrl hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMInitRest3`, `DMGzStates`, `DMDispBody`,
`DMTrailer`. -/
noncomputable def deflateSpecW_of_tail16 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hr3 : DMInitRest3 h userExt B) (hgz : DMGzStates h userExt B)
    (hdb : DMDispBody h userExt B) (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail15 h userExt B (dmInitRest2_of h userExt B hr3) hgz hdb htrl

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail16`, plus `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail16 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hr3 : DMInitRest3 h userExt B) (hgz : DMGzStates h userExt B) (hdb : DMDispBody h userExt B)
    (htrl : DMTrailer h userExt B) (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail15 h B (dmInitRest2_of h userExt B hr3) hgz hdb htrl hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMInitSemR`, `DMGzStates`, `DMDispBody`,
`DMTrailer`. -/
noncomputable def deflateSpecW_of_tail17 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hr : DMInitSemR prog gEnv m0 os0)
    (hgz : DMGzStates h userExt B) (hdb : DMDispBody h userExt B) (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail16 h userExt B (dmInitRest3_of h userExt B (dmInitSem_of h hr)) hgz hdb htrl

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail17`, plus `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail17 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hr : DMInitSemR prog gEnv m0 os0) (hgz : DMGzStates h userExt B) (hdb : DMDispBody h userExt B)
    (htrl : DMTrailer h userExt B) (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail16 h B (dmInitRest3_of h userExt B (dmInitSem_of h hr)) hgz hdb htrl hobl

/-- `deflate` against `DeflatePreW` / `DeflatePostW`; remaining: `DMInitExits`, `DMGzStates`, `DMDispBody`,
`DMTrailer`. -/
noncomputable def deflateSpecW_of_tail18 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hx : DMInitExits prog gEnv m0 os0)
    (hgz : DMGzStates h userExt B) (hdb : DMDispBody h userExt B) (htrl : DMTrailer h userExt B) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate
      (DeflatePreW prog gEnv m0 os0) (DeflatePostWFT prog gEnv m0 os0) :=
  deflateSpecW_of_tail17 h userExt B (dmInitSemR_of h hx) hgz hdb htrl

/-- The `deflate_safe` field; remaining: as `deflateSpecW_of_tail18`, plus `DeflateSafeOblW`. -/
theorem deflate_safe_of_tail18 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hx : DMInitExits prog gEnv m0 os0) (hgz : DMGzStates h userExt B) (hdb : DMDispBody h userExt B)
    (htrl : DMTrailer h userExt B) (hobl : DeflateSafeOblW prog gEnv m0 os0 userWrite) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflate_contract :=
  deflate_safe_of_tail17 h B (dmInitSemR_of h hx) hgz hdb htrl hobl

end Zlib.Proof
