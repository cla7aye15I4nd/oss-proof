import Zlib.Proof.Deflate.Reset.Flush
import Zlib.Proof.Core.FrozenSpecsLazy
import Zlib.Proof.Deflate.LongestMatchVC

/-!
# FROZEN-SPEC CORRECTIONS REQUESTED

Conventions: `s := .ptr dw.stBid 0`; reads as in `Invariant.lean` (`readNatField? tags m s "internal_state" fld`,
`readIntField? …`). Line numbers refer to `Zlib/Code/deflate.c.lean` unless stated otherwise. Each item ends with its status
(VERIFIED = every writer of the fields involved checked against the C; UNCHECKED = not fully checked).

## M6. `dbN1_FrozenBlockPostOld`: pin the footprint witness
- Predicate: `dbN1_FrozenBlockPostOld` (FrozenSpecs.lean, second conjunct).
- Clause: in `∃ dw : DeflateWitness, ∃ sb soff …, args.head? = some (.ptr dw.stBid 0) ∧ …`, add
  `DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw ∧` (as `FrozenFlushPendingPost` does). Today `dw` is constrained
  only by `dw.stBid`, so `b ∈ dw.ownedList` in the touched-block bound admits arbitrary blocks.
- C justification: the block functions touch only the state's owned blocks (window, prev, head, pending buf, state),
  `sb`, and `next_out`. Our posts already prove this with `dw` = the invariant's witness.
- Discharges: none of our hypotheses (this strengthens the post for callers). Status: VERIFIED (our proofs construct
  the post with the invariant witness).

## M7 / M12. `flush_pending` at `deflate_slow`'s lazy-literal `FLUSH_BLOCK_ONLY`
- Site: `deflate_slow` `match_available` arm (1395–1410): `_tr_flush_block`, then `block_start = strstart` (1141),
  then `flush_pending` (1142), all while `match_available = 1`. Then the invariant's
  `match_available = 1 → … ∧ block_start < strstart` (`DeflateBaseRestExtra`) is false until `strstart++`.
- Local predicates (DeflateBlocksSlowM7.lean / DeflateBlocksSlowM7Spec.lean):
  - `DeflateStateInvM7` = `DeflateStateInv` with that one clause weakened to `block_start ≤ strstart`.
  - `FlushPendingPreM7` = `FlushPendingPre2` with `DeflateStateInv` replaced by `DeflateStateInvM7`:
    ```
    LibGlobalsOk prog gEnv m0 os0 m os ∧
    ∃ strmPtr sb soff dw nextOut availOut,
      args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
      TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
      DeflateStateInvM7 prog.tags gEnv m strmPtr dw ∧
      (∃ to_, readNatField? prog.tags m strmPtr "z_stream_s" "total_out" = some to_) ∧
      sb ∉ dw.ownedList ∧
      readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
      readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
      (availOut = 0 ∨ (Writable m nextOut availOut ∧ DisjointFrom nextOut (fun b => b ∈ dw.ownedList ∨ b = sb))) ∧
      (∀ bv, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
        8 ≤ bv → readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    ```
  - `dbP4_FlushPendingPostM7` = `FrozenFlushPendingPost` with `DeflateStateInv` replaced by `DeflateStateInvM7`
    at entry and exit (in the `FlushPendingPost` part and in the frozen extra); every other clause verbatim
    (`ret = void`, `os' = os`, LibGlobalsOk, unchanged `z_stream_s` fields, every `internal_state` field except
    `pending`/`pending_out`/`bi_buf`/`bi_valid` unchanged, the `bv'`/`pending`/`avail_out`/`next_out` arithmetic,
    PreservesOutsideRange / FramePreserved / StackPostPreserved / NoHeapLeak / LocalEffect / touched-block bound).
- Recommended fix: relax the FROZEN `FlushPendingPre` / `FlushPendingPost` for everyone (one contract) rather than a
  second contract. `flush_pending` (688–705) and `_tr_flush_bits` read/write only `strm->state`, `pending`,
  `pending_out`, `bi_buf`, `bi_valid`, `pending_buf` bytes and the output-side `z_stream` fields; they never read
  `block_start`, `strstart` or `match_available`. Every other caller has the full invariant and recovers it after the
  call from `DeflateStateInv m → DeflateStateInvM7 m' ∧ (all fields but the four unchanged)`, via the lemma
  `DeflateStateInvM7 m' ∧ (match_available = 1 → block_start < strstart) at m' → DeflateStateInv m'` (our
  `deflateStateInv_of_M7`); this lemma should be frozen alongside.
- Discharges: slow `hMa` (`dbP6_SlowMaArmVCS`) needs exactly this contract. Status: VERIFIED (field reads of
  flush_pending / _tr_flush_bits checked).

## M11. Head-entry horizon (invariant clause)
- Predicate: `DeflateStrictHeadExtra` (Invariant.lean), in the `level ≠ 0 ∨ matches = 0` branch, add
  ```
  ∀ i < hsize, ∃ hv : BitVec 16,
    Sem.readVal tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
    (hv.toNat = 0 ∨ hv.toNat + 3 ≤ strstart + lookahead)
  ```
  (binders `strstart`, `lookahead` from the existing `readNatField?` reads; add the `lookahead` read). In the
  `level = 0 ∧ matches = 1` branch (`SlidOnceValid` form), the shifted variant
  `hv.toNat ≤ wsize ∨ hv.toNat - wsize + 3 ≤ strstart + lookahead`.
  Same clause in the strong `fill_window` post (`FrozenFillWindowPost`).
- Writers of head / strstart / lookahead and why the clause is re-established:
  - `lm_init` (423–440), `CLEAR_HASH` (63–67; also `deflateSetDictionary` 323, `deflate()` Z_FULL_FLUSH 955–961,
    `deflateParams` 577): all entries 0. ✓
  - `fill_window` (110–176): slide (126–134): `strstart -= wsize` and `slide_hash` (69–87) maps `m ↦ m ≥ wsize ?
    m − wsize : 0`, so `hv − wsize + 3 ≤ (strstart − wsize) + lookahead`. ✓ `read_buf` raises lookahead. ✓ Insert
    loop (141–152) hashes `str = strstart − insert` while `lookahead + insert ≥ 3`, so `str + 3 ≤ strstart + lookahead`. ✓
  - `deflateSetDictionary` (295–360): inserts `str .. strstart + lookahead − 3`, then `strstart += lookahead;
    lookahead = 0`: horizon unchanged. ✓
  - `deflate_fast` / `deflate_slow`: INSERT_STRING at `strstart` only under `lookahead ≥ 3`; insert loops up to
    `strstart + lookahead − 3` (fast: `lookahead − match_length ≥ 3`; slow: `max_insert`); emission moves bytes
    from lookahead to strstart. ✓ (proved per arm in our files: `dbE2_m11_insert`, `dbE2_m11_of_frame`, D4's loop).
  - `deflate_rle` / `deflate_huff`: no insert; horizon constant. ✓
  - `deflate_stored` (level 0): advances strstart without hashing (horizon grows ✓); its window slide (1246–1249)
    does `strstart −= w_size` without `slide_hash` but sets `matches++`, which switches the guard to the
    `level = 0 ∧ matches = 1` (shifted) branch or off (`matches = 2`). ✓
  - `deflateParams` level-0 → non-zero (574–580): `matches = 1` → `slide_hash` (applies the shift); `matches ≥ 2` →
    `CLEAR_HASH`. The shifted form becomes the plain form after `slide_hash`. Entering level 0 is only possible with
    `lookahead = 0` (deflate(Z_BLOCK) at 567–570), so `look0 = 0 ≤` the bytes stored meanwhile. ✓
- Discharges: fast `hM11` (`FastBreakM11`, together with M21), slow `hH` (`SlowEntryHeadObl`) and `hfw`
  (`FillWindowM11`). Status: VERIFIED by this walk; the level-0 shifted branch (now frozen in `DeflateHeadHorizon`)
  CHECKED by the stored agent's per-writer walk (deflate_stored slide, deflateParams slide_hash / CLEAR_HASH).

## M17. `prev_length` rest clause (invariant clause)
- Predicate: `DeflateBaseRestExtra` (Invariant.lean). Clauses (C1), (C2):
  ```
  ∀ ma pl ml,
    readIntField? tags m s "internal_state" "match_available" = some ma →
    readNatField? tags m s "internal_state" "prev_length" = some pl →
    readNatField? tags m s "internal_state" "match_length" = some ml →
    (ma = 0 → pl < 3) ∧ (ma = 1 → 3 ≤ pl → pl < ml)
  ```
  (recorded as `dbM17_PrevLenClause`, DeflateBlocksM17.lean).
- Why: `LongestMatchPre` requires only `prev_length ≤ 258`; `LongestMatchPost` gives
  `1 ≤ strstart − match_start ≤ w_size − 262` only when `prev_length < r` (C `best_len = prev_length; … return
  best_len`, 1078–1133). `deflate_fast` runs with `ma = 0`, so (C1) gives `pl ≤ 2 < r` whenever its match arm runs.
- Exit table (ma / pl):
  | exit | ma | pl |
  |---|---|---|
  | lm_init 438–439, deflateResetKeep 417–418, deflateSetDictionary 354–355 | 0 | 2 |
  | deflate_fast / rle / huff / stored (never write pl, ma) | entry | entry |
  | slow previous-match arm (1380–1397; incl. its FLUSH_BLOCK need_more) | 0 | 0 |
  | slow ma arm `avail_out == 0` need_more (1398–1404) | 1 | `pl ≥ 3 → ml > pl` |
  | slow else arm (1405–1409) | 1 | old ml ≤ 2 (`3 ≤ ml → ma = 1`) |
  | slow break + tail (1355–1358, 1411–1414) | 0 | ≤ 2 |
  | deflateParams slow→fast switch (565–572) | 0 | ≤ 2 (switch needs `strstart − block_start + lookahead = 0`, impossible with ma = 1 since `ma = 1 → block_start < strstart`) |
- (C2) is needed only to re-establish (C1) through slow's break/tail: `ma = 1 ∧ pl ≥ 3` forces `ml > pl ≥ 3`,
  `ml ≤ lookahead + 1`, so `lookahead ≥ 3` and no `lookahead == 0` break occurs.
- Discharges: fast `hPL` (`dbQ3_FastPrevLenClause`). Status: VERIFIED (no C issue).

## M18. `longest_match` writes only `match_start`
- Predicate: `FrozenLongestMatchPost` (FrozenSpecs.lean ~1792). Clause (our `dbM18_LmByteEffect`):
  ```
  ∃ dw : DeflateWitness, args.head? = some (.ptr dw.stBid 0) ∧
    BlkMut m m' dw.stBid (fun i => 176 ≤ i ∧ i < 180)
  ```
  i.e. the whole memory is unchanged except bytes 176..180 (`match_start`) of the state block; no new blocks.
- Why: `longest_match` (1078–1133) assigns only `s->match_start = cur_match` (and locals). The current post's
  field-level frame does not imply it (padding bytes 12..16, 52..56, 73..76, 92..96, 148..152, 5881..5888,
  5908..5912, 5938..5940, 5948..5952, 5964..5968; array fields read as pointers; `LocalEffect` allows new global ro
  blocks: see DeflateBlocksM18.lean).
- Discharges: fast/slow `hLmEff`. Status: VERIFIED (C body read).

## M21. `_tr_flush_block` keeps the hash fields
- Predicate: `TrFlushBlockPost` (FrozenSpecs.lean 1292–1319), unchanged `internal_state` field list: add
  `"head", "prev", "ins_h", "hash_size", "hash_bits", "hash_mask", "hash_shift"` (`strstart`, `lookahead` are
  already there; `FramePreserved m m' (b = sb ∨ b = dw.stBid ∨ b = dw.pbufBid)` already keeps the head/prev blocks).
- Why: the trees code (`Zlib/Code/trees.c.lean`) assigns only `bi_buf`, `bi_used`, `bi_valid`, `heap_len`, `heap_max`,
  `matches` (init_block), `opt_len`, `pending`, `static_len`, `sym_next` and the tree / bl arrays and pending
  bytes; it never names `head`, `prev`, `ins_h` or `hash_*` (grep: 0 occurrences).
- Discharges: with M11, fast `hM11` (`FastBreakM11`) and the in-loop FLUSH_BLOCK M11 step. Status: VERIFIED.

## M22. `deflate_slow`'s precondition and the lazy distance
- (a) Predicate: the slow function's pre `dbN1_LevelPosPreOld` (FrozenSpecs.lean ~1759), NOT the generic block pre.
  Clause: `readIntField? prog.tags m sPtr "internal_state" "level" = some lvl ∧ 4 ≤ lvl ∧
  ∃ stg, readIntField? prog.tags m sPtr "internal_state" "strategy" = some stg ∧ stg ≠ 2 ∧ stg ≠ 3`.
  Why: the dispatch (936–939, also reached from `deflateParams`' `deflate(Z_BLOCK)`) calls the table function
  only when `level ≠ 0`, strategy ≠ Z_HUFFMAN_ONLY (2), ≠ Z_RLE (3); `configuration_table` (44–54) maps levels
  4–9 to `deflate_slow`, 1–3 to `deflate_fast`. It is a fact the DISPATCH establishes.
  Discharges: slow `hLv` (`dbG6_SlowLevelClause`). Status: VERIFIED.
- (b) `match_start < strstart` in plain Nat form (G4's `dbG4_DistClause`): NOT an invariant. After a
  `fill_window` slide (126–130) `match_start -= wsize` wraps when `match_start < wsize`; e.g. `ma = 1`,
  `3 ≤ ml`, `strstart = wsize + MAX_DIST`, `match_start = strstart − 1 − MAX_DIST = wsize − 1` slides to
  `2^32 − 1` while the uInt distance `strstart − 1 − match_start` stays `MAX_DIST`. The C code computes the
  distance in `uInt` (1384), so it is correct and safe. Fix: LOCAL (consume the existing invariant clause
  `ma = 1 ∧ 3 ≤ ml → 1 ≤ (ofNat ss − 1 − ofNat ms).toNat ≤ wsize − 262` in BitVec form in G4's arm), no spec change.
  Status: VERIFIED. The edge is REACHABLE (deflate_slow: else arm with `match_start = S − MAX_DIST = wsize − 1` at
  `S + 1 = wsize + MAX_DIST`, next prologue's fill_window slides) but HARMLESS: the previous-match arm tallies
  `(uInt)(strstart − 1 − prev_match) = MAX_DIST`, the true distance, and nothing reads the window through
  `prev_match`. Keep only the unsigned-distance form (proved as `dbM2_dist_holds`).

## M23. I2 with the pending lazy literal (`dbN1_RestSlackO`)
- Predicate: `dbN1_RestSlackO` (Invariant.lean 2395–2406), I2. Clause (replaces I2; weaker, so existing proofs of
  I2 still apply):
  ```
  (strstart : Int) - blockStart - matchAvail + 86 * ((symEnd : Int) - symNext) ≤ 1073741824
  ```
  with an added binder `matchAvail` from `readIntField? tags m s "internal_state" "match_available"` (add
  `"match_available"` to `restSlackFields`).
- Why the old I2 can fail: slow's else arm (1405–1409) does `strstart++` with no symbol and `ma := 1`; at a tight I2
  the next prologue need_more return violates it by 1 (unreachable in practice: `86·sym_end ≈ 8.5M ≪ 2^30`).
- Per-writer check of I2' (Δ = change of the left side):
  | step | Δ |
  |---|---|
  | literal tally + `strstart++` (fast 1325–1328, rle, huff, slow ma arm 1398–1402) | −258 + 1 |
  | fast match: tally + `strstart += ml` (ml ≤ 258) | −258 + ml ≤ 0 |
  | slow previous-match arm (ma 1→0, `strstart += prev_length − 1`) | −258 + (pl − 1) + 1 ≤ 0 |
  | slow else arm (ma 0→1, `strstart++`) | +1 − 1 = 0 |
  | slow tail pending literal (ma 1→0) | −258 + 1 |
  | FLUSH_BLOCK (`sym_next = 0`, `block_start = strstart`) | left side = −ma + 86·sym_end ≤ 86·3·32767 |
  | fill_window slide (strstart, block_start −= wsize) | 0 |
  | lm_init / deflateResetKeep / deflateSetDictionary (`block_start = strstart`, sn = 0) | as after a flush |
  | deflate_stored (level 0, sn = 0; `block_start` reset to strstart or shifted with it) | `0 ≤ ss − bs ≤ window_size` (CHECKED by the stored agent) |
  | deflateParams | 0 |
- Discharges: slow `hI2` (`dbG6_ElseI2Slack`). Status: VERIFIED (deflate_stored row checked by the stored agent).

## C6. Block functions with `avail_out = 0` at entry
- Our proofs use the pre's `avail_out > 0` (`haO`) only to RE-ESTABLISH the pre (the loop invariant's copy) at a
  later memory where `avail_out` is unchanged (DeflateBlocksEmitStep 119, HuffTailGlue 139, FastTail 311, Fill 132);
  no VC step needs it. If the frozen `DeflateBlockPre` drops `aO > 0`, the loop invariant relaxes identically; the
  FLUSH_BLOCK `avail_out == 0 → return need_more` (1145–1150) already handles `aO = 0`, and `FlushPendingPre`
  allows `availOut = 0`. Change needed: delete the `aO > 0` conjunct from our local `dbA1_BlockPreO` copy and rerun.
  Status: VERIFIED by grep of all `haO` uses (no proof re-run).

## C7. `ret ∈ {block_done, finish_done} → avail_in' = 0`
- fast / slow / rle / huff return block_done / finish_done only after the `lookahead == 0` break that follows
  `fill_window` with `flush != Z_NO_FLUSH`; the strong `fill_window` post gives `262 ≤ lookahead ∨ avail_in = 0`,
  so `avail_in = 0` at the break ("window full with input remaining" is excluded: with `lookahead = 0`,
  `more = window_size − strstart ≥ MIN_LOOKAHEAD` after the slide check, so read_buf would have read). The tail
  writes no input fields. Our break states (`HuffBreakStateS`, `SlowBreakStateS`) already record `avail_in = 0`.
  Status: VERIFIED (argument), not threaded into the posts yet.

## C8. `ret = block_done → flush ≠ Z_NO_FLUSH ∧ flush ≠ Z_FINISH`
- Clause for `dbN1_FrozenBlockPostOld`: `ret = .int .u32 1 → ∀ sp fl, args = [sp, .int .i32 fl] →
  fl.toInt ≠ 0 ∧ fl.toInt ≠ 4` (the `≠ 0` half is already `hr1`).
- C justification: all four functions return `block_done` only at the tail after `if (flush == Z_FINISH)
  { …; return finish_done; }` (false branch gives `≠ 4`), or reach the tail only via the `lookahead == 0` break
  with `flush != Z_NO_FLUSH` (`≠ 0`); mid-loop `FLUSH_BLOCK` returns only `need_more`.
- Proved: the chain post `dbA1_FrozenBlockPostO` carries `dbM3_X` (`≠ 4`); `dbM3_BlockPost` is the frozen post
  plus the full clause, delivered by `dbM3_deflate{Huff,Rle,Fast,Slow}Spec` (DeflateBlocksM3Top.lean).
  Status: VERIFIED (proved for all four).

## C9. `deflate_slow`'s lazy-literal arm flushes at a state violating `DeflateStateInv`
- Site: `else if (s->match_available) { _tr_tally_lit(s, window[strstart-1], bflush); if (bflush)
  FLUSH_BLOCK_ONLY(s, 0); s->strstart++; s->lookahead--; … }`. This iteration's `INSERT_STRING` (when
  `lookahead ≥ 3`) wrote `head[ins_h] = strstart`, and FLUSH_BLOCK_ONLY runs BEFORE `strstart++`: the strict head
  clause `hv = 0 ∨ hv + insert < strstart` fails (`hv = strstart ≥ 1`), and the lazy distance clause
  (`ma = 1 ∧ 3 ≤ ml → 1 ≤ strstart − 1 − match_start`) is not yet re-established. Reachable whenever the symbol
  buffer fills with a lazy literal pending.
- Frozen `TrFlushBlockPre` (FrozenSpecs.lean ~1268) and `FlushPendingPre` require `DeflateStateInv`, so the call
  pre is unsatisfiable there. `_tr_flush_block` / `flush_pending` read neither `head` nor the match fields: SAFE.
- Fix: SPEC. A slow-site contract (as M7 did for `block_start`) over a relaxed invariant: strict head
  `hv + insert ≤ strstart`, distance clause dropped; post re-establishes the same relaxed form. Alternative: an
  exception entry. Blocks: slow `hMa` (`dbP6_SlowMaArmVCS`), narrowed to `dbQ1_MaContObl`. Status: VERIFIED (Q1).

## deflateParams agent's rest clause `(sym_next ≠ 0 → block_start < strstart) ∧ (status = 42 → sym_next = 0)`
- First conjunct, per exit:
  - fast / rle / huff, prologue need_more: every tally since the last flush is followed in the same iteration by
    `strstart += ≥ 1`, and FLUSH_BLOCK sets `sym_next = 0` first → CONFIRMED.
  - fast / rle / huff, FLUSH_BLOCK need_more / finish_started (avail_out == 0 after the flush): `sym_next = 0` →
    CONFIRMED (vacuous).
  - fast / rle / huff, tail block_done / finish_done: FLUSH_BLOCK(…, last) or `if (sym_next) FLUSH_BLOCK` → `sym_next = 0`
    at return → CONFIRMED.
  - slow, prologue need_more: tallies are followed by strstart advances (prev arm advances `prev_length`; ma arm
    `strstart++` after its optional FLUSH_BLOCK_ONLY, which sets `block_start = strstart` before the `++`) →
    CONFIRMED.
  - slow, ma arm `avail_out == 0` need_more: if flushed, `block_start = strstart − 1`; else `block_start < strstart`
    from `ma = 1` and the `++` → CONFIRMED.
  - slow, prev arm FLUSH_BLOCK need_more: `sym_next = 0` → CONFIRMED.
  - slow tail: pending literal tallied with `ma = 1` (`block_start < strstart`), then flushes → CONFIRMED.
  - stored: `sym_next = 0` (level 0, I3) → CONFIRMED.
- Second conjunct: block functions run only with `status = BUSY_STATE (113)` (`DeflateBlockPre`), so it is vacuous for
  them → CONFIRMED.

UNCHECKED items: 0 (M11 level-0 branch and M23 stored row checked by the stored agent; M22(b) reachable, harmless).

# Block compressors (`deflate_huff`, `deflate_rle`, ...): corrected predicates, the
`FLUSH_BLOCK` precondition lemma, and `dbA1_FrozenBlockPostO` framing (`Zlib.Proof.DeflateBlocksSpec`)

## Frozen-predicate discrepancies found while consuming the frozen specs

* **(T1) `_tr_tally_lit` / `_tr_tally_dist` are not calls.** `Zlib/Code/abi.h.lean:418-436`
  defines them as inline statement macros (the non-`ZLIB_DEBUG` zlib variant) writing
  `sym_buf[sym_next++]` three times and incrementing `dyn_ltree[..].Freq` / `dyn_dtree[..].Freq`
  directly. `trTallySpec` is therefore never used by any block function; each loop body must itself
  re-establish `DeflateSymTreeInv` (`symLtreeFreq` / `symDtreeFreq` for the appended entry).
* **(M1) `sym_next` slack.** `DeflateStateInvCore` only has `symNext ≤ symEnd`. If
  `symNext = symEnd` on entry, the inline tally writes `sym_buf[sym_end .. sym_end+2]`, sets
  `sym_next = sym_end + 3` and `bflush = (sym_next == sym_end) = 0`, so `symNext ≤ symEnd` is
  broken after the first symbol (the next symbol would even write past `4 * lit_bufsize`).
  Needed: `symNext + 3 ≤ symEnd` at every block-function entry (true in zlib: every tally either
  leaves `sym_next < sym_end` or triggers a flush that resets it to `0`).
* **(M2) `last_flush` at entry.** `dbA1_BlockPreO` does not record that `deflate()` executed
  `s->last_flush = flush` (`Zlib/Code/deflate.c.lean:745`) before dispatching. With `last_flush = -2`,
  `DeflateIdleLookExtra` forces `lookahead = 0`, so after a `fill_window` that reads input the
  invariant is genuinely false and `FillWindowPostBase` (correctly) only yields `DeflateStateInv m'`
  under `last_flush ≠ -2 ∨ look' = 0`. Needed: `last_flush ≠ -2` in the block precondition.
* **(M3) `strstart - block_start ≤ 2^30` is not inductive.** Each loop step does `strstart++`
  (`strstart += match_length` in rle/fast/slow) without flushing; nothing bounds
  `strstart - block_start` away from `2^30`. Corrected (local) bound:
  `strstart - block_start + 86 * (sym_end - sym_next) ≤ 2^30` (preserved by `fill_window`, which
  keeps the difference and `sym_next`; by a step, which adds at most `258 = 86 * 3` while
  `sym_next` grows by `3`; and re-established by `FLUSH_BLOCK`, giving `86 * sym_end ≤ 8454186`).
* **(M4) `FillWindowPostBase` has no progress clause.** It never states that `fill_window` reads when
  input is available, so `look' = 0 → availIn' = 0` (huff) / `look' ≤ 258 → availIn' = 0` (rle)
  is underivable, and with it `dbA1_BlockPostO`'s `r = 1 ∨ r = 3 → availIn' = 0` and
  `r = 0 → availOut' = 0 ∨ (availIn' = 0 ∧ flush = 0)`. Needed: `262 ≤ look' ∨ availIn' = 0`
  (the `do … while (lookahead < MIN_LOOKAHEAD && avail_in != 0)` exit condition).
* **(M5) `FillWindowPostBase` field list.** `sym_end`, `lit_bufsize` and `sym_buf` are not in the
  preserved `internal_state` field list, so the loop-carried (M1)/(M3) facts (which mention
  `sym_end`) cannot be transported across `fill_window` unless they are part of `DeflateStateInv`.
* **(M6) `dbA1_FrozenBlockPostO`'s footprint witness is unpinned.** Its second conjunct
  quantifies a fresh `dw` constrained only by `dw.stBid`; `b ∈ dw.ownedList` therefore allows
  arbitrary blocks in the `LocalEffect` footprint (compare `FrozenFlushPendingPost`, which pins
  `dw` with `DeflateStateInv m (.ptr sb soff) dw`). Not blocking for the callee proof (the first
  conjunct's `FramePreserved`/`StackPostPreserved` suffice), but weak for callers.

* **(M7)** see `DeflateBlocksFlush`: `deflate_slow`'s `FLUSH_BLOCK_ONLY` runs `flush_pending` with
  `match_available = 1 ∧ block_start = strstart`, outside `DeflateStateInv`.

## File map (all compiled, no `sorry`)
`DeflateBlocksSpec` (this file: corrected predicates, `flushBlock_trFlushBlockPre`, framing of
`dbA1_FrozenBlockPostO` / `DeflateFastPre2`, callee `SpecEnv`, loop annotation, `deflateHuffSpec`),
`DeflateBlocksTally` (`symLtreeFreq` append, `deflateSymTreeInv_tally_lit`, `deflateRleSpec`),
`DeflateBlocksFlush` (`flushBlock_flushPendingPre2`, `flushBlock_after`), `DeflateBlocksExit`
(`block_fill_needMore_post`), `DeflateBlocksStep` (`DeflateBlockStep`, `deflateBlockPost_of_step`),
`DeflateBlocksFill` (`fill_step_and_pre2`), `DeflateBlocksChain` (`validPrevChain_add`,
`blockPostComposes_step`), `DeflateBlocksEmit` (`deflateStateInvCore_emit`, `deflateStateInv_emit`),
`DeflateBlocksEmitStep` (`emit_step_and_pre2`), `DeflateBlocksBlockStart`
(`deflateStateInv_setBlockStart`, `deflateStateInv_setInsert0`), `DeflateBlocksFlushStep`
(`flushBlock_step`, `flushBlock_pre2`), `DeflateBlocksReturn` (`deflateBlockPost_refl`,
`deflateHuffSpec_fp`, `deflateRleSpec_fp`), `DeflateBlocksTallyDist` (`deflateSymTreeInv_tally_dist`).

Remaining named obligations: `DeflateHuffVC` / `DeflateRleVC` (symbolic execution of the bodies against
`blockLoopInv`, discharging each statement's memory effect into the semantic step lemmas above), the
callee specs `FillWindowSpec2` / `TrFlushBlockSpecF`, and for rle the run-length scan invariant.

Local corrections used here: `DeflateBlockLoopExtra` (M1 + M2 + M3), `DeflateFastPre2`
(= `dbA1_FastPreO ∧ DeflateBlockLoopExtra`), and `FillWindowPost2` (M4 + M5). The callee
`flush_pending` is consumed through the proved `FlushPendingPre2` (`Zlib.Proof.DeflateReset`).
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore (stackSlotExt_deflateStateInv stackSlotExt_deflateStateInv_back
  stackSlotExt_drop_deflateStateInv deflateStateInv_congr_all FramePreserved.dropBlks_step)


/-! ## 0. Pre-merge block predicates (A1 adaptation)

The consolidated spec pass added `dbN1_RestSlackO` (and `last_flush ≠ -2`) as final conjuncts of the
frozen `DeflateBlockPre` / `DeflateBlockPost`. The loop-internal reasoning of this chain uses the
pre-merge shapes below (`…O`); `dbA1_frozenPre_toO` / the exit-slack obligations bridge to the frozen
predicates. -/

def dbA1_BlockPreO (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sPtr flush strmPtr sb soff dw nextIn nextOut availIn availOut,
    args = [sPtr, .int .i32 flush] ∧ sPtr = .ptr dw.stBid 0 ∧ strmPtr = .ptr sb soff ∧
    0 ≤ flush.toInt ∧ flush.toInt ≤ 5 ∧
    TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    (∃ status, readIntField? prog.tags m sPtr "internal_state" "status" = some status ∧ 113 ≤ status) ∧
    (∃ ti, readNatField? prog.tags m strmPtr "z_stream_s" "total_in" = some ti) ∧
    (∃ to_, readNatField? prog.tags m strmPtr "z_stream_s" "total_out" = some to_) ∧
    ((∃ lvl, readIntField? prog.tags m sPtr "internal_state" "level" = some lvl ∧ lvl ≤ 0) ∨
      ∃ dt, readIntField? prog.tags m strmPtr "z_stream_s" "data_type" = some dt) ∧
    readField? prog.tags m sPtr "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
    readNatField? prog.tags m sPtr "internal_state" "pending" = some 0 ∧
    sb ∉ dw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 dw.ownedList ∧
    (m0.blocks sb).isNone = true ∧ sb ≠ os0.errnoBlk ∧
    readField? prog.tags m strmPtr "z_stream_s" "next_in" = some nextIn ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "avail_in" = some availIn ∧
    readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
    availOut ≥ 0 ∧ (availOut = 0 ∨ Writable m nextOut availOut) ∧
    (availOut = 0 ∨ DisjointFrom nextOut (fun b => b ∈ dw.ownedList ∨ b = sb)) ∧
    (availIn = 0 ∨ (Readable m nextIn availIn ∧
      DisjointFrom nextIn (fun b => b ∈ dw.ownedList ∨ b = sb) ∧
      (availOut = 0 ∨ PtrBlock nextIn ≠ PtrBlock nextOut)))



def dbA1_FastPreO (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  dbA1_BlockPreO prog gEnv m0 os0 m os args ∧
  ∃ sPtr flush lvl, args = [sPtr, .int .i32 flush] ∧
    readIntField? prog.tags m sPtr "internal_state" "level" = some lvl ∧ 0 < lvl ∧
    readIntField? prog.tags m sPtr "internal_state" "match_available" = some 0

def dbA1_LevelPosPreO (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  dbA1_BlockPreO prog gEnv m0 os0 m os args ∧
  ∃ sPtr flush lvl, args = [sPtr, .int .i32 flush] ∧
    readIntField? prog.tags m sPtr "internal_state" "level" = some lvl ∧ 0 < lvl

/-! ### Pre-Phase-2 local copies (N1)

The chain proves the pre-Phase-2 block post (`dbN1_BlockPostOld`, with the 10-clause rest predicate
`dbN1_RestSlackO`); `DeflateBlocksN1Top` bridges to the Phase-2 frozen text. -/

def dbN1_RestSlackO (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  ∀ symNext symEnd strstart blockStart level biValid matchAvail prevLen matchLen status lastFlush,
    readNatField? tags m s "internal_state" "sym_next" = some symNext →
    readNatField? tags m s "internal_state" "sym_end" = some symEnd →
    readNatField? tags m s "internal_state" "strstart" = some strstart →
    readIntField? tags m s "internal_state" "block_start" = some blockStart →
    readIntField? tags m s "internal_state" "level" = some level →
    readIntField? tags m s "internal_state" "bi_valid" = some biValid →
    readIntField? tags m s "internal_state" "match_available" = some matchAvail →
    readNatField? tags m s "internal_state" "prev_length" = some prevLen →
    readNatField? tags m s "internal_state" "match_length" = some matchLen →
    readIntField? tags m s "internal_state" "status" = some status →
    readIntField? tags m s "internal_state" "last_flush" = some lastFlush →
    symNext + 3 ≤ symEnd ∧
    (strstart : Int) - blockStart - matchAvail + 86 * ((symEnd : Int) - symNext) ≤ 1073741824 ∧
    (level = 0 → symNext = 0) ∧ biValid < 8 ∧
    (symNext ≠ 0 → blockStart < (strstart : Int)) ∧
    (matchAvail = 1 → blockStart < (strstart : Int)) ∧
    (status < 113 → symNext = 0) ∧
    (matchAvail = 0 → prevLen < 3) ∧
    (matchAvail = 1 → 3 ≤ prevLen → prevLen < matchLen) ∧
    (-2 ≤ lastFlush ∧ lastFlush ≤ 5)

theorem dbN1_RestSlackO.congr_block {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hst : m2.blocks dw.stBid = m1.blocks dw.stBid) (h : dbN1_RestSlackO tags m1 dw) :
    dbN1_RestSlackO tags m2 dw := by
  intro a b c d e f g k l n o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  simp only [readNatField?_congr_block tags hst, readIntField?_congr_block tags hst] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact h a b c d e f g k l n o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11

/-- `dbN1_RestSlackO` transfers along any memory change that keeps the ten fields it reads. -/
theorem dbN1_RestSlackO.of_fields {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (hf : ∀ fld, fld ∈ restSlackFields →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (h : dbN1_RestSlackO tags m1 dw) : dbN1_RestSlackO tags m2 dw := by
  intro a b c d e f g k l n o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  unfold readNatField? at h1 h2 h3 h8 h9; unfold readIntField? at h4 h5 h6 h7 h10 h11
  rw [hf "sym_next" (by simp [restSlackFields])] at h1
  rw [hf "sym_end" (by simp [restSlackFields])] at h2
  rw [hf "strstart" (by simp [restSlackFields])] at h3
  rw [hf "block_start" (by simp [restSlackFields])] at h4
  rw [hf "level" (by simp [restSlackFields])] at h5
  rw [hf "bi_valid" (by simp [restSlackFields])] at h6
  rw [hf "match_available" (by simp [restSlackFields])] at h7
  rw [hf "prev_length" (by simp [restSlackFields])] at h8
  rw [hf "match_length" (by simp [restSlackFields])] at h9
  rw [hf "status" (by simp [restSlackFields])] at h10
  rw [hf "last_flush" (by simp [restSlackFields])] at h11
  exact h a b c d e f g k l n o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11

def dbN1_BlockPostOld (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sPtr flush strmPtr sb soff dw nextIn nextIn' nextOut nextOut'
    availIn availIn' availOut availOut' look' mav' pend' r,
    args = [sPtr, .int .i32 flush] ∧ sPtr = .ptr dw.stBid 0 ∧ strmPtr = .ptr sb soff ∧
    ret = .int .u32 r ∧ (r.toInt = 0 ∨ r.toInt = 1 ∨ r.toInt = 2 ∨ r.toInt = 3) ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
    (StreamAccumulatorsInit prog.tags m strmPtr → StreamAccumulatorsInit prog.tags m' strmPtr) ∧
    readField? prog.tags m' strmPtr "z_stream_s" "msg" =
      readField? prog.tags m strmPtr "z_stream_s" "msg" ∧
    readField? prog.tags m strmPtr "z_stream_s" "next_in" = some nextIn ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "avail_in" = some availIn ∧
    readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
    readField? prog.tags m' strmPtr "z_stream_s" "next_in" = some nextIn' ∧
    readNatField? prog.tags m' strmPtr "z_stream_s" "avail_in" = some availIn' ∧
    readField? prog.tags m' strmPtr "z_stream_s" "next_out" = some nextOut' ∧
    readNatField? prog.tags m' strmPtr "z_stream_s" "avail_out" = some availOut' ∧
    readNatField? prog.tags m' sPtr "internal_state" "lookahead" = some look' ∧
    readNatField? prog.tags m' sPtr "internal_state" "match_available" = some mav' ∧
    readNatField? prog.tags m' sPtr "internal_state" "pending" = some pend' ∧
    availIn' ≤ availIn ∧ availOut' ≤ availOut ∧
    (availIn' = availIn → nextIn' = nextIn) ∧
    (availIn' < availIn → ∃ ib ioff, nextIn = .ptr ib ioff ∧
      nextIn' = .ptr ib (Int64.ofInt (ioff.toInt + (availIn - availIn'))) ∧
      (availIn' = 0 ∨ Readable m' nextIn' availIn')) ∧
    (availOut' = availOut → nextOut' = nextOut) ∧
    (availOut' < availOut → ∃ ob ooff, nextOut = .ptr ob ooff ∧
      nextOut' = .ptr ob (Int64.ofInt (ooff.toInt + (availOut - availOut'))) ∧
      Readable m' nextOut (availOut - availOut') ∧
      PreservesOutsideRange m m' ob ooff availOut ∧
      (availOut' = 0 ∨ Writable m' nextOut' availOut') ∧ (ErrnoReadable m os → ErrnoReadable m' os')) ∧
    (r.toInt = 1 ∨ r.toInt = 3 →
      pend' = 0 ∧
      readField? prog.tags m' sPtr "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
      readNatField? prog.tags m' sPtr "internal_state" "sym_next" = some 0 ∧
      (readIntField? prog.tags m' sPtr "internal_state" "level" = some 0 →
        readIntField? prog.tags m' sPtr "internal_state" "block_start" =
          (readNatField? prog.tags m' sPtr "internal_state" "strstart").map Nat.cast) ∧
      availIn' = 0 ∧ look' = 0 ∧ mav' = 0) ∧
    (r.toInt = 1 → flush.toInt ≠ 0) ∧
    (r.toInt = 2 → availOut' = 0) ∧
    (r.toInt = 2 ∨ r.toInt = 3 → flush.toInt = 4) ∧
    (r.toInt = 0 → availOut' = 0 ∨ (availIn' = 0 ∧ flush.toInt = 0)) ∧
    (0 ≤ flush.toInt → flush.toInt ≤ 5 →
      let t0 := deflateEmitTuple prog.tags m dw availIn flush.toInt
      let t1 := deflateEmitTuple prog.tags m' dw availIn' flush.toInt
      (t1.1 < t0.1 ∨ (t1.1 = t0.1 ∧ t1.2.1 ≤ t0.2.1)) ∧
      (r.toInt = 0 ∨ r.toInt = 1 →
        Tuple5Le t1 t0 ∧
        (availOut' < availOut → availOut' = 0 → availOut ≥ 8 → Tuple5Lt t1 t0)) ∧
      (availOut' = availOut → r.toInt = 1 ∨ r.toInt = 3 → availIn' = 0)) ∧
    (∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
        "last_flush"] : List String) →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    FramePreserved m m' (fun b =>
      b = sb ∨ b ∈ dw.ownedList ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b)) ∧
    StackPostPreserved m m' (fun b => b = sb ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b)) ∧
    NoHeapLeak m m' (fun _ => False) ∧
    dbN1_RestSlackO prog.tags m' dw


def dbN1_BlockPreOld (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sPtr flush strmPtr sb soff dw nextIn nextOut availIn availOut,
    args = [sPtr, .int .i32 flush] ∧ sPtr = .ptr dw.stBid 0 ∧ strmPtr = .ptr sb soff ∧
    0 ≤ flush.toInt ∧ flush.toInt ≤ 5 ∧
    TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    (∃ status, readIntField? prog.tags m sPtr "internal_state" "status" = some status ∧ 113 ≤ status) ∧
    (∃ ti, readNatField? prog.tags m strmPtr "z_stream_s" "total_in" = some ti) ∧
    (∃ to_, readNatField? prog.tags m strmPtr "z_stream_s" "total_out" = some to_) ∧
    ((∃ lvl, readIntField? prog.tags m sPtr "internal_state" "level" = some lvl ∧ lvl ≤ 0) ∨
      ∃ dt, readIntField? prog.tags m strmPtr "z_stream_s" "data_type" = some dt) ∧
    readField? prog.tags m sPtr "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
    readNatField? prog.tags m sPtr "internal_state" "pending" = some 0 ∧
    sb ∉ dw.ownedList ∧ HeapBlocksFreshFromLib m0 os0 dw.ownedList ∧
    (m0.blocks sb).isNone = true ∧ sb ≠ os0.errnoBlk ∧
    readField? prog.tags m strmPtr "z_stream_s" "next_in" = some nextIn ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "avail_in" = some availIn ∧
    readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
    availOut ≥ 0 ∧ (availOut = 0 ∨ Writable m nextOut availOut) ∧
    (availOut = 0 ∨ DisjointFrom nextOut (fun b => b ∈ dw.ownedList ∨ b = sb)) ∧
    (availIn = 0 ∨ (Readable m nextIn availIn ∧
      DisjointFrom nextIn (fun b => b ∈ dw.ownedList ∨ b = sb) ∧
      (availOut = 0 ∨ PtrBlock nextIn ≠ PtrBlock nextOut))) ∧
    dbN1_RestSlackO prog.tags m dw ∧
    (∃ lf, readIntField? prog.tags m sPtr "internal_state" "last_flush" = some lf ∧ lf ≠ -2)

/-- `ErrnoReadable` across a frame that does not allow the errno block. -/
theorem dbE_errno_of_frame {m m' : Mem} {os : OSState} {S : BlockId → Prop}
    (hfp : FramePreserved m m' S) (hn : ¬ S os.errnoBlk) (h : ErrnoReadable m os) : ErrnoReadable m' os := by
  obtain ⟨blk, hb, hc⟩ := h
  exact ⟨blk, (hfp.1 _ (by simp [hb]) hn).trans hb, hc⟩

/-- `ErrnoReadable` across a `LocalEffect` (no mutation ranges, no frees) whose block set excludes errno. -/
theorem dbE_errno_of_localEffect {m m' : Mem} {os os' : OSState} {S A : BlockId → Prop}
    (heff : LocalEffect m m' os os' [] S A (fun _ => False)) (hn : ¬ S os.errnoBlk)
    (h : ErrnoReadable m os) : ErrnoReadable m' os := by
  obtain ⟨blk, hb, hc⟩ := h
  exact ⟨blk, (heff.2.2.1 _ (by simp [hb]) (touchesBlock_nil _) hn id).trans hb, hc⟩

/-- The errno block is neither the stream cell nor an owned block. -/
theorem dbE_errno_ne {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {sb : BlockId} {dw : DeflateWitness}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hfresh : HeapBlocksFreshFromLib m0 os0 dw.ownedList)
    (hsberr : sb ≠ os0.errnoBlk) : os.errnoBlk ≠ sb ∧ os.errnoBlk ∉ dw.ownedList := by
  have he : os.errnoBlk = os0.errnoBlk := hlib.2.2.errnoBlkEq
  exact ⟨fun h => hsberr (by rw [← h, he]), fun h => (hfresh _ h).2 he⟩

/-- `ErrnoReadable` transported to the clean memory / dropped exit memory of a stack-slot extension. -/
theorem dbE_errno_drop {m_clean m m_after : Mem} {os os' : OSState} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hos : os' = os)
    (hErr : ErrnoReadable m os → ErrnoReadable m_after os') :
    ErrnoReadable m_clean os → ErrnoReadable (dropBlks m_after bs) os' := fun h0 => by
  have hnot : os.errnoBlk ∉ bs := hslot.not_mem_of_isSome (by obtain ⟨b, hb, _⟩ := h0; simp [hb])
  have hA := hErr (h0.congr (hslot.agree _ hnot)); rw [hos] at hA ⊢
  exact hA.congr (dropBlks_blocks_not_mem _ _ hnot)

/-- C6: the two output disjunctions of the internal pres, combined into the frozen form. -/
theorem dbC6_comb {m : Mem} {nO : Val} {aO : Nat} {S : BlockSet}
    (h1 : aO = 0 ∨ Writable m nO aO) (h2 : aO = 0 ∨ DisjointFrom nO S) :
    aO = 0 ∨ (Writable m nO aO ∧ DisjointFrom nO S) := by
  rcases h1 with h | h1
  · exact Or.inl h
  rcases h2 with h | h2
  · exact Or.inl h
  exact Or.inr ⟨h1, h2⟩

def dbN1_FastPreOld (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  dbN1_BlockPreOld prog gEnv m0 os0 m os args ∧
  ∃ sPtr flush lvl, args = [sPtr, .int .i32 flush] ∧
    readIntField? prog.tags m sPtr "internal_state" "level" = some lvl ∧ 0 < lvl ∧
    readIntField? prog.tags m sPtr "internal_state" "match_available" = some 0

def dbN1_LevelPosPreOld (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  dbN1_BlockPreOld prog gEnv m0 os0 m os args ∧
  ∃ sPtr flush lvl, args = [sPtr, .int .i32 flush] ∧
    readIntField? prog.tags m sPtr "internal_state" "level" = some lvl ∧ 0 < lvl



def dbN1_FrozenBlockPostOld (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  dbN1_BlockPostOld prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ dw : DeflateWitness, ∃ sb soff nextOut availOut availOut' mr mb,
    args.head? = some (.ptr dw.stBid 0) ∧
    readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut ∧
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some availOut' ∧
    LocalEffect m m' os os' mr mb (fun _ => False) (fun _ => False) ∧
    (∀ b, (TouchesBlock mr b ∨ mb b) →
      b = sb ∨ b ∈ dw.ownedList ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b))

/-- The block post: now exactly the frozen merged `DeflateBlockPost` (with the exit slack). -/
abbrev dbA1_BlockPostO (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  dbN1_BlockPostOld prog gEnv m0 os0 m os args ret m' os'

/-- The new block-post clause (Phase 2): a `block_done` return implies `flush ∉ {Z_NO_FLUSH, Z_FINISH}`
(the frozen post already has `≠ 0`; this adds `≠ 4`). -/
def dbM3_X (args : List Val) (ret : Val) : Prop :=
  ret = Val.int IntKind.u32 1 → ∀ (sp : Val) (fl : BitVec IntKind.i32.bits),
    args = [sp, .int .i32 fl] → fl.toInt ≠ 4

/-- The finish-clause facts (`match_available = 0 ∧ sym_next = 0 ∧ block_start = strstart`). -/
def dbP1x_Fin (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  readNatField? tags m (.ptr stBid 0) "internal_state" "match_available" = some 0 ∧
  readNatField? tags m (.ptr stBid 0) "internal_state" "sym_next" = some 0 ∧
  readIntField? tags m (.ptr stBid 0) "internal_state" "block_start" =
    (readNatField? tags m (.ptr stBid 0) "internal_state" "strstart").map Nat.cast

/-- The finish-clause facts with `lookahead = 0` (Phase 2c). -/
def dbP1x_FinL (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  dbP1x_Fin tags m stBid ∧ readNatField? tags m (.ptr stBid 0) "internal_state" "lookahead" = some 0

/-- `sym_next = 0 ∧ block_start = strstart` (after `FLUSH_BLOCK`). -/
def dbP1x_SnBs (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  readNatField? tags m (.ptr stBid 0) "internal_state" "sym_next" = some 0 ∧
  readIntField? tags m (.ptr stBid 0) "internal_state" "block_start" =
    (readNatField? tags m (.ptr stBid 0) "internal_state" "strstart").map Nat.cast

/-- `avail_out = 0` after a `FLUSH_BLOCK`, together with the finish-clause facts. -/
def dbP1x_Ao (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  (∃ sb soff, readField? tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readNatField? tags m (.ptr sb soff) "z_stream_s" "avail_out" = some 0) ∧
  dbP1x_Fin tags m stBid

/-- The Phase-2 block-post clauses beyond `dbN1_FrozenBlockPostOld`: the finish clause (`r ∈ {2,3}`),
clause 21 (`need_more` with output space → nothing pending) and clause 23 (strict emit-tuple decrease when
output was produced and `r ∈ {0,1}`). -/
def dbP1x_Y (prog : Prog) (m : Mem) (args : List Val) (ret : Val) (m' : Mem) : Prop :=
  ∀ (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (r : BitVec IntKind.u32.bits) sb soff,
    args = [.ptr stBid 0, .int .i32 flush] → ret = .int .u32 r →
    readField? prog.tags m' (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
    (r.toInt = 2 ∨ r.toInt = 3 → dbP1x_FinL prog.tags m' stBid) ∧
    (r.toInt = 0 → ∀ aO' p', readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "pending" = some p' → aO' ≠ 0 → p' = 0) ∧
    (∀ (dw : DeflateWitness) aI aI' aO aO', dw.stBid = stBid → 0 ≤ flush.toInt → flush.toInt ≤ 5 →
      (r.toInt = 0 ∨ r.toInt = 1) →
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aI →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' →
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' → aO' < aO →
      Tuple5Lt (deflateEmitTuple prog.tags m' dw aI' flush.toInt) (deflateEmitTuple prog.tags m dw aI flush.toInt))

/-- The frozen block post plus the Phase-2 `block_done` clause `dbM3_X` and the clauses `dbP1x_Y`. -/
abbrev dbA1_FrozenBlockPostO (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  dbN1_FrozenBlockPostOld prog gEnv m0 os0 m os args ret m' os' ∧ (dbM3_X args ret ∧ dbP1x_Y prog m args ret m')

theorem dbP1x_tuple_stBid {tags : TypeEnv} {m : Mem} {dw dw' : DeflateWitness} (h : dw.stBid = dw'.stBid)
    (a : Nat) (f : Int) : deflateEmitTuple tags m dw a f = deflateEmitTuple tags m dw' a f := by
  simp only [deflateEmitTuple, h]

theorem dbP1x_tuple_congr {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness}
    (h : m2.blocks dw.stBid = m1.blocks dw.stBid) (a : Nat) (f : Int) :
    deflateEmitTuple tags m2 dw a f = deflateEmitTuple tags m1 dw a f := by
  simp only [deflateEmitTuple, readNatField?_congr_block tags h, readIntField?_congr_block tags h]

theorem dbP1x_Fin.congr {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId}
    (h : m2.blocks stBid = m1.blocks stBid) (hf : dbP1x_Fin tags m1 stBid) : dbP1x_Fin tags m2 stBid := by
  unfold dbP1x_Fin at *
  simp only [readNatField?_congr_block tags h, readIntField?_congr_block tags h]
  exact hf

theorem dbP1x_FinL.congr {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId}
    (h : m2.blocks stBid = m1.blocks stBid) (hf : dbP1x_FinL tags m1 stBid) : dbP1x_FinL tags m2 stBid :=
  ⟨hf.1.congr h, by rw [readNatField?_congr_block tags h]; exact hf.2⟩

/-- `dbP1x_Y` at a return point whose `avail_out` is unchanged (clause 23 vacuous). -/
theorem dbP1x_Y_intro {prog : Prog} {m m' : Mem} {args : List Val} {ret : Val}
    (hfin : ∀ (stBid : BlockId) (fl : BitVec IntKind.i32.bits) (r : BitVec IntKind.u32.bits),
      args = [.ptr stBid 0, .int .i32 fl] → ret = .int .u32 r → (r.toInt = 2 ∨ r.toInt = 3) →
      dbP1x_FinL prog.tags m' stBid)
    (h21 : ∀ (stBid : BlockId) (fl : BitVec IntKind.i32.bits) (r : BitVec IntKind.u32.bits) sb soff,
      args = [.ptr stBid 0, .int .i32 fl] → ret = .int .u32 r → r.toInt = 0 →
      readField? prog.tags m' (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      ∀ aO' p', readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "pending" = some p' → aO' ≠ 0 → p' = 0)
    (hsame : ∀ (stBid : BlockId) (fl : BitVec IntKind.i32.bits) sb soff,
      args = [.ptr stBid 0, .int .i32 fl] →
      readField? prog.tags m' (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" =
        readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out") :
    dbP1x_Y prog m args ret m' := by
  intro stBid fl r sb soff ha hr hs
  refine ⟨hfin stBid fl r ha hr, fun h0 => h21 stBid fl r sb soff ha hr h0 hs,
    fun dw aI aI' aO aO' _ _ _ _ _ _ h1 h2 hlt => ?_⟩
  have e := Option.some.inj (h2.symm.trans ((hsame stBid fl sb soff ha hs).trans h1))
  omega

/-- `dbP1x_Y` at a concrete return (`r`) from `m` to `m1` with `avail_out` unchanged. -/
theorem dbP1x_Y_mk {prog : Prog} {m m1 : Mem} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {r : BitVec IntKind.u32.bits} {sb : BlockId} {soff : Int64}
    (hstrm1 : readField? prog.tags m1 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hfin : r.toInt = 2 ∨ r.toInt = 3 → dbP1x_FinL prog.tags m1 stBid)
    (h21 : r.toInt = 0 → ∀ aO' p', readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "pending" = some p' → aO' ≠ 0 → p' = 0)
    (hao : readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_out" =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out") :
    dbP1x_Y prog m [.ptr stBid 0, .int .i32 flush] (.int .u32 r) m1 := by
  intro st fl r' sb' soff' ha hr hs
  have e1 : st = stBid ∧ fl = flush := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at ha
    exact ⟨ha.1.symm, ha.2.symm⟩
  obtain ⟨rfl, rfl⟩ := e1
  have e2 : r' = r := by
    simp only [Val.int.injEq, heq_eq_eq, true_and] at hr; exact hr.symm
  subst e2
  have e3 := hs.symm.trans hstrm1
  have e4 : sb' = sb ∧ soff' = soff := by
    injection e3 with e3; injection e3 with e4 e5; exact ⟨e4, e5⟩
  obtain ⟨rfl, rfl⟩ := e4
  refine ⟨hfin, h21, fun dw aI aI' aO aO' _ _ _ _ _ _ h1 h2 hlt => ?_⟩
  have e := Option.some.inj (h2.symm.trans (hao.trans h1))
  omega

/-- For `r ∈ {2,3}` clause 23 is vacuous, so `dbP1x_Y` does not depend on the start memory. -/
theorem dbP1x_Y_retarget {prog : Prog} {m m1 m2 : Mem} {args : List Val} {rv : Val}
    (hrr : rv = .int .u32 2 ∨ rv = .int .u32 3) (hy : dbP1x_Y prog m1 args rv m2) :
    dbP1x_Y prog m args rv m2 := by
  intro stBid fl r sb soff ha hr hs
  obtain ⟨f1, f2, -⟩ := hy stBid fl r sb soff ha hr hs
  refine ⟨f1, f2, fun _ _ _ _ _ _ _ _ hr01 _ _ _ _ _ => ?_⟩
  rcases hrr with rfl | rfl <;>
  · simp only [Val.int.injEq, heq_eq_eq, true_and] at hr
    subst hr
    rcases hr01 with h | h <;> exact absurd h (by decide)

/-- `dbP1x_Y` at a return from `m` to itself (clause 23 vacuous). -/
theorem dbP1x_Y_same {prog : Prog} {m : Mem} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {r : BitVec IntKind.u32.bits}
    (hfin : r.toInt = 2 ∨ r.toInt = 3 → dbP1x_FinL prog.tags m stBid)
    (h21 : r.toInt = 0 → ∀ sb soff,
      readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      ∀ aO' p', readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO' →
      readNatField? prog.tags m (.ptr stBid 0) "internal_state" "pending" = some p' → aO' ≠ 0 → p' = 0) :
    dbP1x_Y prog m [.ptr stBid 0, .int .i32 flush] (.int .u32 r) m := by
  intro st fl r' sb soff ha hr hs
  have e1 : st = stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at ha
    exact ha.1.symm
  subst e1
  have e2 : r' = r := by
    simp only [Val.int.injEq, heq_eq_eq, true_and] at hr; exact hr.symm
  subst e2
  refine ⟨hfin, fun h0 => h21 h0 sb soff hs, fun dw aI aI' aO aO' _ _ _ _ _ _ h1 h2 hlt => ?_⟩
  have e := Option.some.inj (h2.symm.trans h1)
  omega

theorem dbP1x_Y_ext {prog : Prog} {m m1 m2 : Mem} {args : List Val} {ret : Val}
    (hblks : ∀ b, m2.blocks b = m1.blocks b) (hy : dbP1x_Y prog m args ret m1) :
    dbP1x_Y prog m args ret m2 := by
  intro stBid fl r sb soff ha hr hs
  rw [readField?_congr_block _ (hblks _)] at hs
  obtain ⟨f1, f2, f3⟩ := hy stBid fl r sb soff ha hr hs
  refine ⟨fun h => (f1 h).congr (hblks _), fun h aO' p' h1 h2 => f2 h aO' p'
      (by rwa [readNatField?_congr_block _ (hblks _)] at h1) (by rwa [readNatField?_congr_block _ (hblks _)] at h2),
    fun dw aI aI' aO aO' hdw a b c d e g k hlt => ?_⟩
  rw [dbP1x_tuple_congr (hblks _)]
  exact f3 dw aI aI' aO aO' hdw a b c d (by rwa [readNatField?_congr_block _ (hblks _)] at e) g
    (by rwa [readNatField?_congr_block _ (hblks _)] at k) hlt

/-- Transport of `dbP1x_Y` along the stack-slot drop (state and stream blocks are not stack slots). -/
theorem dbP1x_Y_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    {stL sbL : BlockId} {soffL : Int64}
    (hpo : dbN1_FrozenBlockPostOld prog gEnv m0 os0 m os args rv m_after os')
    (hy : dbP1x_Y prog m args rv m_after)
    (hhd : args.head? = some (.ptr stL 0))
    (hstrmL : readField? prog.tags m (.ptr stL 0) "internal_state" "strm" = some (.ptr sbL soffL))
    (hsbL : sbL ∉ bs) (hstL : stL ∉ bs) (hsb_c : m.blocks sbL = m_clean.blocks sbL)
    (hst_c : m.blocks stL = m_clean.blocks stL) :
    dbP1x_Y prog m_clean args rv (dropBlks m_after bs) := by
  rcases hpo with ⟨⟨_, _, sPtr, flush, strmPtr, sb, soff, dw, _, _, _, _, _, _, _, _,
      _, _, _, _, hargs, hsp, hstrm, _, _, hinv, hinv', -⟩, -⟩
  subst hsp hstrm hargs
  have e1 : stL = dw.stBid := by injection hhd with e1; injection e1 with e2; exact e2.symm
  subst stL
  have e3 := hstrmL.symm.trans hinv.1.2.2.2.2.2.2.2.1
  have e4 : sbL = sb ∧ soffL = soff := by
    injection e3 with e3; injection e3 with e4 e5; exact ⟨e4, e5⟩
  obtain ⟨rfl, rfl⟩ := e4
  have hst_d : (dropBlks m_after bs).blocks dw.stBid = m_after.blocks dw.stBid :=
    dropBlks_blocks_not_mem m_after bs hstL
  have hsb_d : (dropBlks m_after bs).blocks sbL = m_after.blocks sbL :=
    dropBlks_blocks_not_mem m_after bs hsbL
  intro stBid fl r sb' soff' ha hr hs
  have eS : stBid = dw.stBid := by
    have := (List.cons.inj ha).1; injection this with e; exact e.symm
  subst eS
  rw [readField?_congr_block _ hst_d] at hs
  have e5 := hs.symm.trans hinv'.1.2.2.2.2.2.2.2.1
  have e6 : sb' = sbL ∧ soff' = soffL := by
    injection e5 with e5; injection e5 with e6 e7; exact ⟨e6, e7⟩
  obtain ⟨rfl, rfl⟩ := e6
  obtain ⟨f1, f2, f3⟩ := hy dw.stBid fl r sb' soff' ha hr hs
  refine ⟨fun h => (f1 h).congr hst_d, fun h aO' p' h1 h2 => f2 h aO' p'
      (by rwa [readNatField?_congr_block _ hsb_d] at h1) (by rwa [readNatField?_congr_block _ hst_d] at h2),
    fun dwx aI aI' aO aO' hdw a b c d e g k hlt => ?_⟩
  have hx_d : (dropBlks m_after bs).blocks dwx.stBid = m_after.blocks dwx.stBid := by rw [hdw]; exact hst_d
  have hx_c : m_clean.blocks dwx.stBid = m.blocks dwx.stBid := by rw [hdw]; exact hst_c.symm
  rw [dbP1x_tuple_congr hx_d, dbP1x_tuple_congr hx_c]
  exact f3 dwx aI aI' aO aO' hdw a b c (by rwa [readNatField?_congr_block _ hsb_c.symm] at d)
    (by rwa [readNatField?_congr_block _ hsb_d] at e) (by rwa [readNatField?_congr_block _ hsb_c.symm] at g)
    (by rwa [readNatField?_congr_block _ hsb_d] at k) hlt

/-! ## 1. Corrected predicates -/

/-- Rest-slack clauses I5–I10 of the merged `dbN1_RestSlackO` (plus `match_available ∈ {0,1}`),
carried at every loop head. -/
def dbA2_LoopX (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  ∀ symNext strstart blockStart matchAvail prevLen status lastFlush,
    readNatField? tags m (.ptr stBid 0) "internal_state" "sym_next" = some symNext →
    readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some strstart →
    readIntField? tags m (.ptr stBid 0) "internal_state" "block_start" = some blockStart →
    readIntField? tags m (.ptr stBid 0) "internal_state" "match_available" = some matchAvail →
    readNatField? tags m (.ptr stBid 0) "internal_state" "prev_length" = some prevLen →
    readIntField? tags m (.ptr stBid 0) "internal_state" "status" = some status →
    readIntField? tags m (.ptr stBid 0) "internal_state" "last_flush" = some lastFlush →
    (matchAvail = 0 ∨ matchAvail = 1) ∧ blockStart ≤ (strstart : Int) ∧
    (symNext ≠ 0 → blockStart < (strstart : Int)) ∧
    (matchAvail = 1 → blockStart < (strstart : Int)) ∧
    (status < 113 → symNext = 0) ∧
    (matchAvail = 0 → prevLen < 3) ∧
    (matchAvail = 1 → 3 ≤ prevLen → ∀ matchLen,
      readNatField? tags m (.ptr stBid 0) "internal_state" "match_length" = some matchLen → prevLen < matchLen) ∧
    (-2 ≤ lastFlush ∧ lastFlush ≤ 5)

theorem dbA2_LoopX.congr_block {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId}
    (h : m2.blocks stBid = m1.blocks stBid) (hx : dbA2_LoopX tags m1 stBid) : dbA2_LoopX tags m2 stBid := by
  simp only [dbA2_LoopX, readNatField?_congr_block tags h, readIntField?_congr_block tags h]
  exact hx

/-- `dbA2_LoopX` transfers along a memory change keeping its eight fields. -/
theorem dbA2_LoopX.of_fields {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId}
    (hf : ∀ fld, fld ∈ (["sym_next", "strstart", "block_start", "match_available", "prev_length",
        "match_length", "status", "last_flush"] : List String) →
      readField? tags m2 (.ptr stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr stBid 0) "internal_state" fld)
    (hx : dbA2_LoopX tags m1 stBid) : dbA2_LoopX tags m2 stBid := by
  have hml : ∀ x, readNatField? tags m2 (.ptr stBid 0) "internal_state" "match_length" = some x →
      readNatField? tags m1 (.ptr stBid 0) "internal_state" "match_length" = some x := by
    intro x h; unfold readNatField? at h ⊢; rw [← hf "match_length" (by simp)]; exact h
  intro a b c d e g k h1 h2 h3 h4 h5 h7 h8
  unfold readNatField? at h1 h2 h5; unfold readIntField? at h3 h4 h7 h8
  rw [hf "sym_next" (by simp)] at h1; rw [hf "strstart" (by simp)] at h2
  rw [hf "block_start" (by simp)] at h3; rw [hf "match_available" (by simp)] at h4
  rw [hf "prev_length" (by simp)] at h5
  rw [hf "status" (by simp)] at h7; rw [hf "last_flush" (by simp)] at h8
  obtain ⟨x0, x1, x5, x6, x7, x8, x9, x10⟩ := hx a b c d e g k h1 h2 h3 h4 h5 h7 h8
  exact ⟨x0, x1, x5, x6, x7, x8, fun q1 q2 ml hm => x9 q1 q2 ml (hml ml hm), x10⟩

/-- `DeflateHeadHorizon` when `head` is unchanged and the horizon `strstart + lookahead` does not decrease. -/
theorem dbA2_hz_shift {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness} {ss look ss2 look2 : Nat}
    (h : DeflateHeadHorizon tags m1 dw)
    (hf : ∀ fld, fld ∈ (["level", "matches", "hash_size", "w_size"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hhd : m2.blocks dw.headBid = m1.blocks dw.headBid)
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss2)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look2)
    (hle : ss + look ≤ ss2 + look2) : DeflateHeadHorizon tags m2 dw := by
  intro lv mt hs ws ss' lk' f1 f2 f3 f4 f5 f6
  unfold readIntField? at f1; unfold readNatField? at f2 f3 f4
  rw [hf "level" (by simp)] at f1; rw [hf "matches" (by simp)] at f2
  rw [hf "hash_size" (by simp)] at f3; rw [hf "w_size" (by simp)] at f4
  have e5 := Option.some.inj (hss2.symm.trans f5); have e6 := Option.some.inj (hlk2.symm.trans f6)
  subst e5 e6
  obtain ⟨hh1, hh2⟩ := h lv mt hs ws ss look f1 f2 f3 f4 hss1 hlk1
  refine ⟨fun ho i hi => ?_, fun ha i hi => ?_⟩
  · obtain ⟨hv, hrv, hlt⟩ := hh1 ho i hi
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv, by omega⟩
  · obtain ⟨hv, hrv, hlt⟩ := hh2 ha i hi
    exact ⟨hv, by rw [readVal_eq_of_blocks_eq tags hhd]; exact hrv, by omega⟩

/-- `DeflateHeadHorizon` after one `INSERT_STRING` of position `p` (entry `hix`), `level ≠ 0`. -/
theorem dbA2_hz_ins {tags : TypeEnv} {m1 m2 : Mem} {dw : DeflateWitness} {ss look ss2 look2 hix p HB : Nat}
    (h : DeflateHeadHorizon tags m1 dw)
    (hf : ∀ fld, fld ∈ (["level", "matches", "hash_size", "w_size"] : List String) →
      readField? tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? tags m1 (.ptr dw.stBid 0) "internal_state" fld)
    (hlv0 : ∀ lv, readIntField? tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lv → lv ≠ 0)
    (hss1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hlk1 : readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (hss2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some ss2)
    (hlk2 : readNatField? tags m2 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look2)
    (hle : ss + look ≤ ss2 + look2)
    (hnew : Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * hix)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 p)))
    (hp : p + 3 ≤ ss2 + look2)
    (hHB : ∀ hs, readNatField? tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs → 2 * hs ≤ HB)
    (hoth : ∀ i, i ≠ hix → 2 * i + 2 ≤ HB →
      Sem.readVal tags m2 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) =
        Sem.readVal tags m1 dw.headBid (Int64.ofNat (2 * i)) (.int .u16)) :
    DeflateHeadHorizon tags m2 dw := by
  intro lv mt hs ws ss' lk' f1 f2 f3 f4 f5 f6
  unfold readIntField? at f1; unfold readNatField? at f2 f3 f4
  rw [hf "level" (by simp)] at f1; rw [hf "matches" (by simp)] at f2
  rw [hf "hash_size" (by simp)] at f3; rw [hf "w_size" (by simp)] at f4
  have e5 := Option.some.inj (hss2.symm.trans f5); have e6 := Option.some.inj (hlk2.symm.trans f6)
  subst e5 e6
  have hlvne := hlv0 lv f1
  have hHB' := hHB hs f3
  obtain ⟨hh1, _⟩ := h lv mt hs ws ss look f1 f2 f3 f4 hss1 hlk1
  refine ⟨fun ho i hi => ?_, fun ha => absurd ha.1 hlvne⟩
  by_cases hii : i = hix
  · subst hii
    refine ⟨BitVec.ofNat 16 p, hnew, Or.inr ?_⟩
    have : (BitVec.ofNat 16 p).toNat ≤ p := by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
    omega
  · obtain ⟨hv, hrv, hlt⟩ := hh1 ho i hi
    exact ⟨hv, by rw [hoth i hii (by omega)]; exact hrv, by omega⟩

/-- `dbA2_LoopX` across an emission step (`sym_next += 3`, `strstart += k`, `k ≥ 1`) with
`match_available = 0`, `status ≥ 113`, and `block_start` / `match_available` / `prev_length` / `status` /
`last_flush` unchanged. -/
theorem dbA2_loopX_emit {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId} {sn ss k : Nat}
    (hx : dbA2_LoopX tags m1 stBid)
    (hf : ∀ fld, fld ∈ (["block_start", "match_available", "prev_length", "status", "last_flush"] : List String) →
      readField? tags m2 (.ptr stBid 0) "internal_state" fld = readField? tags m1 (.ptr stBid 0) "internal_state" fld)
    (hsn1 : readNatField? tags m1 (.ptr stBid 0) "internal_state" "sym_next" = some sn)
    (hsn2 : readNatField? tags m2 (.ptr stBid 0) "internal_state" "sym_next" = some (sn + 3))
    (hss1 : readNatField? tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr stBid 0) "internal_state" "strstart" = some (ss + k))
    (hk : 1 ≤ k)
    (hma : readIntField? tags m1 (.ptr stBid 0) "internal_state" "match_available" = some 0)
    (hst : ∃ st, readIntField? tags m1 (.ptr stBid 0) "internal_state" "status" = some st ∧ 113 ≤ st) :
    dbA2_LoopX tags m2 stBid := by
  intro sn' ss' bs ma pl st lf h1 h2 h3 h4 h5 h7 h8
  unfold readIntField? at h3 h4 h7 h8; unfold readNatField? at h5
  rw [hf "block_start" (by simp)] at h3; rw [hf "match_available" (by simp)] at h4
  rw [hf "prev_length" (by simp)] at h5; rw [hf "status" (by simp)] at h7; rw [hf "last_flush" (by simp)] at h8
  have e1 := Option.some.inj (hsn2.symm.trans h1); have e2 := Option.some.inj (hss2.symm.trans h2)
  subst e1 e2
  obtain ⟨st0, hst0, hst113⟩ := hst
  obtain ⟨x0, xle, _, _, _, x8, _, x10⟩ := hx sn ss bs ma pl st lf hsn1 hss1 h3 h4 h5 h7 h8
  have ema := Option.some.inj (hma.symm.trans h4)
  have est := Option.some.inj (hst0.symm.trans h7)
  subst ema est
  refine ⟨Or.inl rfl, by push_cast; omega, fun _ => by push_cast; omega, fun h => absurd h (by decide),
    fun h => absurd h (by omega), x8, fun h => absurd h (by decide), x10⟩

/-- General emission step for `dbA2_LoopX`: `match_available` becomes (or stays) `0`, `prev_length < 3`
(supplied), `sym_next += 3`, `strstart += k`. -/
theorem dbA2_loopX_emit0 {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId} {sn ss k : Nat}
    (hx : dbA2_LoopX tags m1 stBid)
    (hf : ∀ fld, fld ∈ (["block_start", "prev_length", "status", "last_flush"] : List String) →
      readField? tags m2 (.ptr stBid 0) "internal_state" fld = readField? tags m1 (.ptr stBid 0) "internal_state" fld)
    (hsn1 : readNatField? tags m1 (.ptr stBid 0) "internal_state" "sym_next" = some sn)
    (hsn2 : readNatField? tags m2 (.ptr stBid 0) "internal_state" "sym_next" = some (sn + 3))
    (hss1 : readNatField? tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr stBid 0) "internal_state" "strstart" = some (ss + k))
    (hk : 1 ≤ k)
    (hma1 : ∃ ma, readIntField? tags m1 (.ptr stBid 0) "internal_state" "match_available" = some ma)
    (hma2 : readIntField? tags m2 (.ptr stBid 0) "internal_state" "match_available" = some 0)
    (hpl : ∀ pl, readNatField? tags m1 (.ptr stBid 0) "internal_state" "prev_length" = some pl → pl < 3)
    (hst : ∃ st, readIntField? tags m1 (.ptr stBid 0) "internal_state" "status" = some st ∧ 113 ≤ st) :
    dbA2_LoopX tags m2 stBid := by
  intro sn' ss' bs ma pl st lf h1 h2 h3 h4 h5 h7 h8
  unfold readIntField? at h3 h7 h8; unfold readNatField? at h5
  rw [hf "block_start" (by simp)] at h3
  rw [hf "prev_length" (by simp)] at h5; rw [hf "status" (by simp)] at h7; rw [hf "last_flush" (by simp)] at h8
  have e1 := Option.some.inj (hsn2.symm.trans h1); have e2 := Option.some.inj (hss2.symm.trans h2)
  subst e1 e2
  obtain ⟨st0, hst0, hst113⟩ := hst
  obtain ⟨ma1, hma1⟩ := hma1
  obtain ⟨_, xle, _, _, _, _, _, x10⟩ := hx sn ss bs ma1 pl st lf hsn1 hss1 h3 hma1 h5 h7 h8
  have ema := Option.some.inj (hma2.symm.trans h4)
  have est := Option.some.inj (hst0.symm.trans h7)
  subst ema est
  refine ⟨Or.inl rfl, by push_cast; omega, fun _ => by push_cast; omega, fun h => absurd h (by decide),
    fun h => absurd h (by omega), fun _ => hpl pl h5, fun h => absurd h (by decide), x10⟩

/-- The pending-literal step (`match_available: 1 → 0`, `strstart += k`, `sym_next += 3`). -/
theorem dbA2_loopX_emitMA {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId} {sn ss k : Nat}
    (hx : dbA2_LoopX tags m1 stBid)
    (hf : ∀ fld, fld ∈ (["block_start", "prev_length", "status", "last_flush"] : List String) →
      readField? tags m2 (.ptr stBid 0) "internal_state" fld = readField? tags m1 (.ptr stBid 0) "internal_state" fld)
    (hsn1 : readNatField? tags m1 (.ptr stBid 0) "internal_state" "sym_next" = some sn)
    (hsn2 : readNatField? tags m2 (.ptr stBid 0) "internal_state" "sym_next" = some (sn + 3))
    (hss1 : readNatField? tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hss2 : readNatField? tags m2 (.ptr stBid 0) "internal_state" "strstart" = some (ss + k))
    (hma1 : readIntField? tags m1 (.ptr stBid 0) "internal_state" "match_available" = some 1)
    (hma2 : readIntField? tags m2 (.ptr stBid 0) "internal_state" "match_available" = some 0)
    (hpl : ∀ pl, readNatField? tags m1 (.ptr stBid 0) "internal_state" "prev_length" = some pl → pl < 3)
    (hst : ∃ st, readIntField? tags m1 (.ptr stBid 0) "internal_state" "status" = some st ∧ 113 ≤ st) :
    dbA2_LoopX tags m2 stBid := by
  intro sn' ss' bs ma pl st lf h1 h2 h3 h4 h5 h7 h8
  unfold readIntField? at h3 h7 h8; unfold readNatField? at h5
  rw [hf "block_start" (by simp)] at h3
  rw [hf "prev_length" (by simp)] at h5; rw [hf "status" (by simp)] at h7; rw [hf "last_flush" (by simp)] at h8
  have e1 := Option.some.inj (hsn2.symm.trans h1); have e2 := Option.some.inj (hss2.symm.trans h2)
  subst e1 e2
  obtain ⟨st0, hst0, hst113⟩ := hst
  obtain ⟨_, xle, _, x6, _, _, _, x10⟩ := hx sn ss bs 1 pl st lf hsn1 hss1 h3 hma1 h5 h7 h8
  have hlt := x6 rfl
  have ema := Option.some.inj (hma2.symm.trans h4)
  have est := Option.some.inj (hst0.symm.trans h7)
  subst ema est
  refine ⟨Or.inl rfl, by push_cast; omega, fun _ => by push_cast; omega, fun h => absurd h (by decide),
    fun h => absurd h (by omega), fun _ => hpl pl h5, fun h => absurd h (by decide), x10⟩

theorem dbA2_mem_sub {l1 l2 : List String} {x : String} (hx : x ∈ l1)
    (h : ∀ y ∈ l1, y ∈ l2 := by decide) : x ∈ l2 := h x hx

/-- `last_flush ≠ -2` plus the rest-slack loop clauses, as carried into the flush helpers. -/
def dbA2_LF (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  (∃ lf, readIntField? tags m (.ptr stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) ∧
  dbA2_LoopX tags m stBid

/-- `dbA2_LoopX` after `FLUSH_BLOCK_ONLY` (`sym_next := 0`, `block_start := strstart`) with
`match_available = 0`. -/
theorem dbA2_loopX_flush {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId}
    (hx : dbA2_LoopX tags m1 stBid)
    (hf : ∀ fld, fld ∈ (["strstart", "match_available", "prev_length", "status", "last_flush"] : List String) →
      readField? tags m2 (.ptr stBid 0) "internal_state" fld = readField? tags m1 (.ptr stBid 0) "internal_state" fld)
    (hsn2 : readNatField? tags m2 (.ptr stBid 0) "internal_state" "sym_next" = some 0)
    (hbs2 : ∀ ss bs, readNatField? tags m2 (.ptr stBid 0) "internal_state" "strstart" = some ss →
      readIntField? tags m2 (.ptr stBid 0) "internal_state" "block_start" = some bs → bs = (ss : Int))
    (hma : readIntField? tags m1 (.ptr stBid 0) "internal_state" "match_available" = some 0)
    (hsn1 : ∃ sn, readNatField? tags m1 (.ptr stBid 0) "internal_state" "sym_next" = some sn)
    (hbs1 : ∃ bs, readIntField? tags m1 (.ptr stBid 0) "internal_state" "block_start" = some bs) :
    dbA2_LoopX tags m2 stBid := by
  intro sn' ss bs ma pl st lf h1 h2 h3 h4 h5 h7 h8
  have ebs := hbs2 ss bs h2 h3
  have esn := Option.some.inj (hsn2.symm.trans h1)
  subst ebs esn
  unfold readIntField? at h4 h7 h8; unfold readNatField? at h2 h5
  rw [hf "strstart" (by simp)] at h2; rw [hf "match_available" (by simp)] at h4
  rw [hf "prev_length" (by simp)] at h5; rw [hf "status" (by simp)] at h7; rw [hf "last_flush" (by simp)] at h8
  obtain ⟨sn1, hsn1⟩ := hsn1; obtain ⟨bs1, hbs1⟩ := hbs1
  obtain ⟨_, _, _, _, _, x8, _, x10⟩ := hx sn1 ss bs1 ma pl st lf hsn1 h2 hbs1 h4 h5 h7 h8
  have ema := Option.some.inj (hma.symm.trans h4)
  subst ema
  exact ⟨Or.inl rfl, Int.le_refl _, fun h => absurd rfl h, fun h => absurd h (by decide), fun _ => rfl, x8,
    fun h => absurd h (by decide), x10⟩

/-- `match_available` reads as `0` or `1` under the state invariant. -/
theorem dbM1_ma_of_core {tags : TypeEnv} {gEnv : Env} {m : Mem} {p : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInvCore tags gEnv m p dw) :
    ∃ ma, readIntField? tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some ma ∧
      0 ≤ ma ∧ ma ≤ 1 := by
  rcases hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, maS, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, q4, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, e7, _⟩
  exact ⟨maS, q4, by rcases e7 with rfl | rfl <;> decide, by rcases e7 with rfl | rfl <;> decide⟩

/-- (M1) + (M2) + (M3): loop-carried facts missing from `dbA1_BlockPreO` / `DeflateStateInv`. -/
def DeflateBlockLoopExtra (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  (∃ lf, readIntField? tags m (.ptr stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) ∧
  (∀ symNext symEnd,
    readNatField? tags m (.ptr stBid 0) "internal_state" "sym_next" = some symNext →
    readNatField? tags m (.ptr stBid 0) "internal_state" "sym_end" = some symEnd →
    symNext + 3 ≤ symEnd) ∧
  (∀ strstart blockStart symNext symEnd,
    readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some strstart →
    readIntField? tags m (.ptr stBid 0) "internal_state" "block_start" = some blockStart →
    readNatField? tags m (.ptr stBid 0) "internal_state" "sym_next" = some symNext →
    readNatField? tags m (.ptr stBid 0) "internal_state" "sym_end" = some symEnd →
    ∃ matchAvail, readIntField? tags m (.ptr stBid 0) "internal_state" "match_available" = some matchAvail ∧
      0 ≤ matchAvail ∧ matchAvail ≤ 1 ∧
      (strstart : Int) - blockStart - matchAvail + 86 * ((symEnd : Int) - symNext) ≤ 1073741824) ∧
  (∀ biValid, readIntField? tags m (.ptr stBid 0) "internal_state" "bi_valid" = some biValid → biValid < 8) ∧
  dbA2_LoopX tags m stBid

theorem DeflateBlockLoopExtra.congr_block {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId}
    (h : m2.blocks stBid = m1.blocks stBid) (hx : DeflateBlockLoopExtra tags m1 stBid) :
    DeflateBlockLoopExtra tags m2 stBid := by
  simp only [DeflateBlockLoopExtra, dbA2_LoopX, readNatField?_congr_block tags h, readIntField?_congr_block tags h]
  exact hx

/-- Corrected precondition of `deflate_fast` / `deflate_rle` / `deflate_huff`. -/
def DeflateFastPre2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  dbA1_FastPreO prog gEnv m0 os0 m os args ∧
  ∃ stBid flush, args = [.ptr stBid 0, .int .i32 flush] ∧ DeflateBlockLoopExtra prog.tags m stBid

theorem dbD1_slack_of_extra {tags : TypeEnv} {m : Mem} {stBid : BlockId} {dw : DeflateWitness} {lvl : Int}
    (hx : DeflateBlockLoopExtra tags m stBid) (hst : dw.stBid = stBid)
    (hlvl : readIntField? tags m (.ptr stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl) :
    dbN1_RestSlackO tags m dw := by
  subst hst
  intro sn se ss bs lv bv ma pl ml st lf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have e : lv = lvl := Option.some.inj (h5.symm.trans hlvl)
  obtain ⟨x0, _, x5, x6, x7, x8, x9, x10⟩ := hx.2.2.2.2 sn ss bs ma pl st lf h1 h3 h4 h7 h8 h10 h11
  obtain ⟨ma', hma', _, _, hI2⟩ := hx.2.2.1 ss bs sn se h3 h4 h1 h2
  obtain rfl := Option.some.inj (hma'.symm.trans h7)
  exact ⟨hx.2.1 sn se h1 h2, by rcases x0 with rfl | rfl <;> omega, fun h => by omega, hx.2.2.2.1 bv h6,
    x5, x6, x7, x8, fun q1 q2 => x9 q1 q2 ml h9, x10⟩

/-- The exit slack from the loop-head precondition. -/
theorem dbD1_slack_of_pre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hp : DeflateFastPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush]) :
    ∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m dw := by
  intro dw hst
  rcases hp with ⟨⟨_, sP2, fl2, lvl, hargs2, hlvl, hlvl0, _⟩, stB3, fl3, hargs3, hx⟩
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  exact dbD1_slack_of_extra hx hst hlvl hlvl0

/-- (M4) + (M5): corrected postcondition of `fill_window`. -/
def FillWindowPost2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenFillWindowPostBase prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ stBid sb soff look' availIn', args = [.ptr stBid 0] ∧
    readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "lookahead" = some look' ∧
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some availIn' ∧
    (262 ≤ look' ∨ availIn' = 0) ∧
    (∀ fld, fld ∈ (["sym_end", "lit_bufsize", "sym_buf", "prev_length", "match_length"] : List String) →
      readField? prog.tags m' (.ptr stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr stBid 0) "internal_state" fld)

/-! ## 2. `FLUSH_BLOCK_ONLY`: establishing `TrFlushBlockPre` -/

/-- `FLUSH_BLOCK_ONLY(s, last)` first calls
`_tr_flush_block(s, block_start >= 0 ? &window[block_start] : NULL, strstart - block_start, last)`.
From the block-loop state (`DeflateStateInv`, `level > 0`, `pending = 0`, `pending_out = pending_buf`,
`data_type` initialized) this call satisfies the frozen `TrFlushBlockPre`. -/
theorem flushBlock_trFlushBlockPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {lvl : Int} {strstart : Nat} {bks : Int} {bufPtr : Val}
    {storedLen : BitVec IntKind.u64.bits} {last : BitVec IntKind.i32.bits}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s"))
    (hsb : sb ∉ dw.ownedList)
    (hstatus : ∃ status, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" = some status ∧
      113 ≤ status)
    (hlvl : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl)
    (hdt : ∃ dt, readIntField? prog.tags m (.ptr sb soff) "z_stream_s" "data_type" = some dt)
    (hpo : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0))
    (hpend : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some 0)
    (hss : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart)
    (hbks : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bks)
    (hlen : (storedLen.toNat : Int) = (strstart : Int) - bks)
    (hbuf : bufPtr = .null ∨ (0 ≤ bks ∧ bufPtr = .ptr dw.winBid (Int64.ofInt bks)))
    (hlast : last.toInt = 0 ∨ last.toInt = 1) :
    TrFlushBlockPre prog gEnv m0 os0 m os
      [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 last] := by
  have core := hinv.1
  rcases core.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  rcases core.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs, po, pd, sn, se, ol, sl, mt, bb, bv, bu, pblk,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, pb1, pb2, pb3, pb4, pb5, pb6, pb7⟩
  have hssE : ssS = strstart := Option.some.inj (q5.symm.trans hss)
  have hbsE : bsS = bks := Option.some.inj (q1.symm.trans hbks)
  subst hssE hbsE
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := w11
  rw [wb] at hwb'; cases hwb'
  have hlim := wblk.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hnd := core.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  refine ⟨hlib, .ptr dw.stBid 0, bufPtr, storedLen, last, .ptr sb soff, sb, soff, dw, lvl, 0, bv.toNat, pbs,
    rfl, hlast, rfl, rfl, hinv, htc, hstatus, hlvl, Or.inr hdt, hsb, hpo, hpend,
    readNatField?_of_readIntField?_nonneg r13 k7, r2, by omega, fun h => absurd hlvl0 (by omega),
    fun _ => rfl, ?_⟩
  rcases hbuf with rfl | ⟨hb0, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · right; right
    have hoff : (Int64.ofInt bsS).toInt = bsS := int64_ofInt_toInt (by omega) (by omega)
    refine ⟨⟨dw.winBid, Int64.ofInt bsS, wblk, rfl, wb, inBounds_iff.mpr ⟨by rw [hoff]; omega,
      by rw [hoff]; omega⟩, fun i hi => wbytes _ (by rw [hoff]; omega)⟩, ?_⟩
    intro b hb
    simp only [PtrBlock, Option.some.injEq] at hb
    subst hb
    rintro (h | h | h)
    · exact hnd.1.1 h.symm
    · exact hnd.2.1.2.2 h
    · exact hsb'.2.1 h.symm

/-! ## 3. `dbA1_FrozenBlockPostO` / `DeflateFastPre2` framing (shared by all block functions) -/

theorem deflateBlockPost_ext {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : dbA1_FrozenBlockPostO prog gEnv m0 os0 m os args rv m1 os') :
    dbA1_FrozenBlockPostO prog gEnv m0 os0 m os args rv m2 os' := by
  obtain ⟨hpo, dbM3_hx⟩ := hpo
  refine ⟨?_, dbM3_hx.1, dbP1x_Y_ext hblks dbM3_hx.2⟩
  have rf : ∀ (b : BlockId) (off : Int64) (st fld : String),
      readField? prog.tags m2 (.ptr b off) st fld = readField? prog.tags m1 (.ptr b off) st fld :=
    fun b _ _ _ => readField?_congr_block prog.tags (hblks b)
  have rn : ∀ (b : BlockId) (off : Int64) (st fld : String),
      readNatField? prog.tags m2 (.ptr b off) st fld = readNatField? prog.tags m1 (.ptr b off) st fld :=
    fun b _ _ _ => readNatField?_congr_block prog.tags (hblks b)
  have ri : ∀ (b : BlockId) (off : Int64) (st fld : String),
      readIntField? prog.tags m2 (.ptr b off) st fld = readIntField? prog.tags m1 (.ptr b off) st fld :=
    fun b _ _ _ => readIntField?_congr_block prog.tags (hblks b)
  have te : ∀ (dw : DeflateWitness) (a : Nat) (f : Int),
      deflateEmitTuple prog.tags m2 dw a f = deflateEmitTuple prog.tags m1 dw a f := by
    intro dw a f; simp only [deflateEmitTuple, rn, ri]
  rcases hpo with ⟨⟨hos, hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO',
      look', mav', pend', r, hargs, hsp, hstrm, hret, hr, hinv, hinv', hacc, hmsg, r_ni, r_ai, r_no, r_ao,
      r_ni', r_ai', r_no', r_ao', r_lk', r_mav', r_pd', haI, haO, hni_eq, hni_lt, hno_eq, hno_lt,
      hr13, hr1, hr2, hr23, hr0, htup, hflds, hpres, hfp, hspp, hnhl, hslk⟩, fz⟩
  subst hsp hstrm
  rcases fz with ⟨dw2, sb2, soff2, nO2, aO2, aO2', mr, mb, f1, f2, f3, f4, f5, heff, htouch⟩
  refine ⟨⟨hos, LibGlobalsOk.congr_blocks hblks hlib, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw,
      nI, nI', nO, nO', aI, aI', aO, aO', look', mav', pend', r, hargs, rfl, rfl, hret, hr, hinv,
      deflateStateInv_congr_all hblks hinv', fun h => (hacc h).congr_block (hblks sb),
      by rw [rf]; exact hmsg, r_ni, r_ai, r_no, r_ao,
      by rw [rf]; exact r_ni', by rw [rn]; exact r_ai', by rw [rf]; exact r_no', by rw [rn]; exact r_ao',
      by rw [rn]; exact r_lk', by rw [rn]; exact r_mav', by rw [rn]; exact r_pd', haI, haO, hni_eq,
      fun h => ?_, hno_eq, fun h => ?_, fun h => ?_, hr1, hr2, hr23, hr0, fun h1 h2 => ?_,
      fun fld hm => by rw [rf]; exact hflds fld hm,
      PreservesOutsideRange.congr_blocks_right hblks hpres, FramePreserved.congr_blocks_right hblks hfp,
      StackPostPreserved.congr_blocks_right hle hblks hspp, NoHeapLeak.congr_blocks_right hblks hnhl,
      hslk.congr_block (hblks _)⟩,
    dw2, sb2, soff2, nO2, aO2, aO2', mr, mb, f1, f2, f3, f4, by rw [rn]; exact f5,
    heff.post_ext hle hblks, htouch⟩
  · obtain ⟨ib, ioff, e1, e2, e3⟩ := hni_lt h
    exact ⟨ib, ioff, e1, e2, e3.imp id (readable_congr_dr (fun b _ => hblks b))⟩
  · obtain ⟨ob, ooff, e1, e2, e3, e4, e5⟩ := hno_lt h
    exact ⟨ob, ooff, e1, e2, readable_congr_dr (fun b _ => hblks b) e3,
      PreservesOutsideRange.congr_blocks_right hblks e4, e5.1.imp id (writable_congr_dr (fun b _ => hblks b)),
      fun h0 => (e5.2 h0).congr (hblks _)⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hr13 h
    refine ⟨e1, by rw [rf]; exact e2, by rw [rn]; exact e3, fun hl => ?_, e5, e6, e7⟩
    rw [ri, rn]; exact e4 (by rw [ri] at hl; exact hl)
  · have := htup h1 h2
    simp only [te]
    exact this

theorem deflateFastPre2_mono {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateFastPre2 prog gEnv m0 os0 m_clean os args) :
    DeflateFastPre2 prog gEnv m0 os0 m os args := by
  rcases hp with ⟨⟨⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, ⟨st, hst, hst113⟩, ⟨ti, hti⟩, ⟨to_, hto⟩, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr,
      r_ni, r_ai, r_no, r_ao, haO, hwr, hdisj, hin_or⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩,
      stB3, fl3, hargs3, hx⟩
  subst hsp hstrm hargs
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  obtain ⟨s0, hs0, _⟩ := hinv.1.2.1
  have hst_eq := hslot.agree dw.stBid (hslot.not_mem_of_some hs0)
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_some hsblk)
  refine ⟨⟨⟨hslot.libGlobalsOk hlib, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nO, aI, aO,
      rfl, rfl, rfl, hf0, hf5, ⟨sb, soff, sblk, rfl, hsb_eq.trans hsblk, hsperm, hsin, hsal⟩,
      stackSlotExt_deflateStateInv h hslot hinv,
      ⟨st, by rw [readIntField?_congr_block _ hst_eq]; exact hst, hst113⟩,
      ⟨ti, by rw [readNatField?_congr_block _ hsb_eq]; exact hti⟩,
      ⟨to_, by rw [readNatField?_congr_block _ hsb_eq]; exact hto⟩, ?_,
      by rw [readField?_congr_block _ hst_eq]; exact hpo,
      by rw [readNatField?_congr_block _ hst_eq]; exact hpend, hsb, hfresh, hm0sb, hsberr,
      by rw [readField?_congr_block _ hsb_eq]; exact r_ni,
      by rw [readNatField?_congr_block _ hsb_eq]; exact r_ai,
      by rw [readField?_congr_block _ hsb_eq]; exact r_no,
      by rw [readNatField?_congr_block _ hsb_eq]; exact r_ao,
      haO, hwr.imp id hslot.writable, hdisj, hin_or.imp id (fun ⟨a, b, c⟩ => ⟨hslot.readable a, b, c⟩)⟩,
    .ptr dw.stBid 0, fl2, lvl, hargs2, by rw [readIntField?_congr_block _ hst_eq]; exact hlvl, hlvl0,
    by rw [readIntField?_congr_block _ hst_eq]; exact hma⟩,
    dw.stBid, fl3, hargs3, hx.congr_block hst_eq⟩
  rcases hlvl_or with ⟨l, hl, hl0⟩ | ⟨dt, hdt⟩
  · exact Or.inl ⟨l, by rw [readIntField?_congr_block _ hst_eq]; exact hl, hl0⟩
  · exact Or.inr ⟨dt, by rw [readIntField?_congr_block _ hsb_eq]; exact hdt⟩

theorem readable_drop_blk {m_after : Mem} {bs : List BlockId} {b : BlockId} {o : Int64} {n : Nat}
    (hnot : b ∉ bs) (h : Readable m_after (.ptr b o) n) : Readable (dropBlks m_after bs) (.ptr b o) n :=
  readable_congr_dr (fun b' hb => by cases hb; exact dropBlks_blocks_not_mem m_after bs hnot) h

theorem writable_drop_blk {m_after : Mem} {bs : List BlockId} {b : BlockId} {o : Int64} {n : Nat}
    (hnot : b ∉ bs) (h : Writable m_after (.ptr b o) n) : Writable (dropBlks m_after bs) (.ptr b o) n :=
  writable_congr_dr (fun b' hb => by cases hb; exact dropBlks_blocks_not_mem m_after bs hnot) h

/-- Pre/post linking facts used by `hpost_stack` / `hpost_drop`: the post's `strm` block and
`next_out`/`next_in` values coincide with the pre's, so they are not fresh stack slots. -/
theorem deflateBlock_link {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateFastPre2 prog gEnv m0 os0 m_clean os args) :
    ∃ sb soff stBid nO aO nI aI, args.head? = some (.ptr stBid 0) ∧
      readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO ∧
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
      readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nI ∧
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aI ∧
      sb ∉ bs ∧ stBid ∉ bs ∧ m.blocks sb = m_clean.blocks sb ∧ m.blocks stBid = m_clean.blocks stBid ∧
      (0 < aO → ∀ b, PtrBlock nO = some b → b ∉ bs) ∧ (0 < aI → ∀ b, PtrBlock nI = some b → b ∉ bs) := by
  rcases hp with ⟨⟨⟨_, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, _, _,
      htc, hinv, _, _, _, _, _, _, _, _, _, _, r_ni, r_ai, r_no, r_ao, haO, hwr, _, hin_or⟩, _⟩, _⟩
  subst hsp hstrm hargs
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, _⟩; cases hpeq
  obtain ⟨s0, hs0, _⟩ := hinv.1.2.1
  have hst_not := hslot.not_mem_of_some hs0
  have hsb_not := hslot.not_mem_of_some hsblk
  have hst_eq := hslot.agree dw.stBid hst_not
  have hsb_eq := hslot.agree sb hsb_not
  refine ⟨sb, soff, dw.stBid, nO, aO, nI, aI, rfl,
    by rw [readField?_congr_block _ hst_eq]; exact hinv.1.2.2.2.2.2.2.2.1,
    by rw [readField?_congr_block _ hsb_eq]; exact r_no,
    by rw [readNatField?_congr_block _ hsb_eq]; exact r_ao,
    by rw [readField?_congr_block _ hsb_eq]; exact r_ni,
    by rw [readNatField?_congr_block _ hsb_eq]; exact r_ai,
    hsb_not, hst_not, hsb_eq, hst_eq, ?_, ?_⟩
  · intro hpos
    obtain ⟨ob, ooff, oblk, rfl, hob, _⟩ := hwr.resolve_left (by omega)
    intro b hb; cases hb; exact hslot.not_mem_of_some hob
  · intro hpos
    rcases hin_or with h0 | ⟨⟨ib, ioff, iblk, rfl, hib, _⟩, _⟩
    · omega
    · intro b hb; cases hb; exact hslot.not_mem_of_some hib

theorem deflateBlockPost_stack {prog : Prog} {gEnv : Env} {m0 m_clean m m' : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateFastPre2 prog gEnv m0 os0 m_clean os args)
    (hpo : dbA1_FrozenBlockPostO prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨hpo, -⟩ := hpo
  obtain ⟨sbL, soffL, stL, nOL, aOL, nIL, aIL, hhd, hstrmL, hnoL, haoL, _, _, hsbL, _, _, _, hnoL_not, _⟩ :=
    deflateBlock_link hslot hp
  rcases hpo with ⟨⟨hos, hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO',
      look', mav', pend', r, hargs, hsp, hstrm, hret, hr, hinv, hinv', hacc, hmsg, r_ni, r_ai, r_no, r_ao,
      r_ni', r_ai', r_no', r_ao', r_lk', r_mav', r_pd', haI, haO, hni_eq, hni_lt, hno_eq, hno_lt,
      hr13, hr1, hr2, hr23, hr0, htup, hflds, hpres, hfp, hspp, hnhl, hslk⟩, _⟩
  subst hsp hstrm hargs
  injection hhd with e1; injection e1 with e2; subst e2
  have e3 := hstrmL.symm.trans hinv.1.2.2.2.2.2.2.2.1
  injection e3 with e3; injection e3 with e4 e5; subst e4 e5
  have e6 := Option.some.inj (hnoL.symm.trans r_no); subst e6
  have e7 : aOL = aO := Option.some.inj (haoL.symm.trans r_ao)
  refine ⟨hspp.1, fun b hb blk hblk hk => (hspp.2 b blk hblk hk).1 ?_,
    fun b blk hblk hk => (hspp.2 b blk hblk hk).2⟩
  rintro (rfl | ⟨hlt, hpb⟩)
  · exact hsbL hb
  · exact hnoL_not (by omega) b hpb hb

theorem deflateBlockPost_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateFastPre2 prog gEnv m0 os0 m_clean os args)
    (hpo : dbA1_FrozenBlockPostO prog gEnv m0 os0 m os args rv m_after os') :
    dbA1_FrozenBlockPostO prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  obtain ⟨hpo, dbM3_hx⟩ := hpo
  have hstk := (deflateBlockPost_stack hslot hp ⟨hpo, dbM3_hx⟩).2.1
  have hlib_c := hp.1.1.1
  obtain ⟨sbL, soffL, stL, nOL, aOL, nIL, aIL, hhd, hstrmL, hnoL, haoL, hniL, haiL, hsbL, hstL, hsb_c, hst_c,
    hnoL_not, hniL_not⟩ := deflateBlock_link hslot hp
  refine ⟨?_, dbM3_hx.1, dbP1x_Y_drop hpo dbM3_hx.2 hhd hstrmL hsbL hstL hsb_c hst_c⟩
  rcases hpo with ⟨⟨hos, hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO',
      look', mav', pend', r, hargs, hsp, hstrm, hret, hr, hinv, hinv', hacc, hmsg, r_ni, r_ai, r_no, r_ao,
      r_ni', r_ai', r_no', r_ao', r_lk', r_mav', r_pd', haI, haO, hni_eq, hni_lt, hno_eq, hno_lt,
      hr13, hr1, hr2, hr23, hr0, htup, hflds, hpres, hfp, hspp, hnhl, hslk⟩, fz⟩
  subst hsp hstrm hargs
  have e1 : stL = dw.stBid := by injection hhd with e1; injection e1 with e2; exact e2.symm
  subst stL
  have e3 := hstrmL.symm.trans hinv.1.2.2.2.2.2.2.2.1
  have e4 : sbL = sb ∧ soffL = soff := by
    injection e3 with e3; injection e3 with e4 e5; exact ⟨e4, e5⟩
  obtain ⟨rfl, rfl⟩ := e4
  have e6 : nOL = nO := Option.some.inj (hnoL.symm.trans r_no)
  have e7 : aOL = aO := Option.some.inj (haoL.symm.trans r_ao)
  have e8 : nIL = nI := Option.some.inj (hniL.symm.trans r_ni)
  have e9 : aIL = aI := Option.some.inj (haiL.symm.trans r_ai)
  subst e6 e7 e8 e9
  have hst_d : (dropBlks m_after bs).blocks dw.stBid = m_after.blocks dw.stBid :=
    dropBlks_blocks_not_mem m_after bs hstL
  have hsb_d : (dropBlks m_after bs).blocks sbL = m_after.blocks sbL :=
    dropBlks_blocks_not_mem m_after bs hsbL
  have rnc : ∀ (off : Int64) (st fld : String),
      readNatField? prog.tags m_clean (.ptr dw.stBid off) st fld =
        readNatField? prog.tags m (.ptr dw.stBid off) st fld :=
    fun _ _ _ => readNatField?_congr_block prog.tags hst_c.symm
  have ric : ∀ (off : Int64) (st fld : String),
      readIntField? prog.tags m_clean (.ptr dw.stBid off) st fld =
        readIntField? prog.tags m (.ptr dw.stBid off) st fld :=
    fun _ _ _ => readIntField?_congr_block prog.tags hst_c.symm
  have rnd : ∀ (off : Int64) (st fld : String),
      readNatField? prog.tags (dropBlks m_after bs) (.ptr dw.stBid off) st fld =
        readNatField? prog.tags m_after (.ptr dw.stBid off) st fld :=
    fun _ _ _ => readNatField?_congr_block prog.tags hst_d
  have rid : ∀ (off : Int64) (st fld : String),
      readIntField? prog.tags (dropBlks m_after bs) (.ptr dw.stBid off) st fld =
        readIntField? prog.tags m_after (.ptr dw.stBid off) st fld :=
    fun _ _ _ => readIntField?_congr_block prog.tags hst_d
  rcases fz with ⟨dw2, sb2, soff2, nO2, aO2, aO2', mr, mb, f1, f2, f3, f4, f5, heff, htouch⟩
  have g1 : dw2.stBid = dw.stBid := by injection f1 with g; injection g with g1; exact g1.symm
  rw [g1] at f2
  have g2 : sb2 = sbL ∧ soff2 = soffL := by
    have g := f2.symm.trans hinv.1.2.2.2.2.2.2.2.1
    injection g with g; injection g with g3 g4; exact ⟨g3, g4⟩
  obtain ⟨rfl, rfl⟩ := g2
  refine ⟨⟨hos, hslot.drop_libGlobalsOk hlib_c hlib, .ptr dw.stBid 0, flush, .ptr sb2 soff2, sb2, soff2, dw,
    nIL, nI', nOL, nO', aIL, aI', aOL, aO', look', mav', pend', r, rfl, rfl, rfl, hret, hr,
    stackSlotExt_deflateStateInv_back hslot hsbL hinv, stackSlotExt_drop_deflateStateInv hslot hstk hsbL hinv',
    fun hc => (hacc (hc.congr_block hsb_c)).congr_block hsb_d,
    (readField?_congr_block _ hsb_d).trans (hmsg.trans (readField?_congr_block _ hsb_c)),
    (readField?_congr_block _ hsb_c.symm).trans r_ni, (readNatField?_congr_block _ hsb_c.symm).trans r_ai,
    (readField?_congr_block _ hsb_c.symm).trans r_no, (readNatField?_congr_block _ hsb_c.symm).trans r_ao,
    (readField?_congr_block _ hsb_d).trans r_ni', (readNatField?_congr_block _ hsb_d).trans r_ai',
    (readField?_congr_block _ hsb_d).trans r_no', (readNatField?_congr_block _ hsb_d).trans r_ao',
    (readNatField?_congr_block _ hst_d).trans r_lk', (readNatField?_congr_block _ hst_d).trans r_mav',
    (readNatField?_congr_block _ hst_d).trans r_pd', haI, haO, hni_eq, fun h => ?_, hno_eq, fun h => ?_,
    fun h => ?_, hr1, hr2, hr23, hr0, fun h1 h2 => ?_, fun fld hm => ?_,
    hslot.drop_preservesOutsideRange hsbL hpres, FramePreserved.dropBlks_step hslot hfp, sppDrop_dr hslot hspp,
    hslot.drop_noHeapLeak hnhl, hslk.congr_block (dropBlks_blocks_not_mem _ _ hstL)⟩,
    dw2, sb2, soff2, nO2, aO2, aO2', mr, mb, f1, by rw [g1]; exact (readField?_congr_block _ hst_c.symm).trans f2,
    (readField?_congr_block _ hsb_c.symm).trans f3, (readNatField?_congr_block _ hsb_c.symm).trans f4,
    (readNatField?_congr_block _ hsb_d).trans f5, LocalEffect.post_drop hslot heff (fun _ _ hf => hf), htouch⟩
  · obtain ⟨ib, ioff, e1, e2, e3⟩ := hni_lt h
    have hib := hniL_not (by omega) ib (by simp [e1, PtrBlock])
    subst e1 e2
    exact ⟨ib, ioff, rfl, rfl, e3.imp id (readable_drop_blk hib)⟩
  · obtain ⟨ob, ooff, e1, e2, e3, e4, e5⟩ := hno_lt h
    have hob := hnoL_not (by omega) ob (by simp [e1, PtrBlock])
    subst e1 e2
    exact ⟨ob, ooff, rfl, rfl, readable_drop_blk hob e3, hslot.drop_preservesOutsideRange hob e4,
      e5.1.imp id (writable_drop_blk hob), dbE_errno_drop hslot hos e5.2⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hr13 h
    refine ⟨e1, (readField?_congr_block _ hst_d).trans e2, (readNatField?_congr_block _ hst_d).trans e3,
      fun hl => ?_, e5, e6, e7⟩
    rw [rid, rnd]; exact e4 (by rw [rid] at hl; exact hl)
  · have := htup h1 h2
    simp only [deflateEmitTuple, rnc, ric, rnd, rid] at this ⊢
    exact this
  · exact (readField?_congr_block _ hst_d).trans ((hflds fld hm).trans (readField?_congr_block _ hst_c))

/-! ## 4. Callee environment shared by `deflate_huff` / `deflate_rle` -/

/-- `fill_window` against the corrected post `FillWindowPost2`. -/
abbrev FillWindowSpec2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler) :=
  FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_fill_window
    (FillWindowPre prog gEnv m0 os0) (FillWindowPost2 prog gEnv m0 os0)

/-- `_tr_flush_block` with the relaxed (Lazy) contract (Task 5: the lazy-literal `FLUSH_BLOCK_ONLY`). -/
abbrev TrFlushBlockSpecF (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler) :=
  FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Trees.treesTU_fn__tr_flush_block
    (TrFlushBlockPreLazy prog gEnv m0 os0) (TrFlushBlockPostLazy prog gEnv m0 os0)

/-- `flush_pending` with the relaxed (Lazy) contract. -/
abbrev FlushPendingSpec2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler) :=
  FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_flush_pending
    (FlushPendingPreLazy prog gEnv m0 os0) (FlushPendingPostLazy prog gEnv m0 os0)

theorem dbL_tfbPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {args : List Val} (h : TrFlushBlockPre prog gEnv m0 os0 m os args) :
    TrFlushBlockPreLazy prog gEnv m0 os0 m os args := by
  obtain ⟨hlib, sPtr, bufPtr, storedLen, last, strmPtr, sb, soff, dw, lvl, pend, bv, pbsz, a1, a2, a3, a4, hinv,
    rest⟩ := h
  exact ⟨hlib, sPtr, bufPtr, storedLen, last, strmPtr, sb, soff, dw, lvl, pend, bv, pbsz, a1, a2, a3, a4,
    hinv.toLazy, rest⟩

theorem dbL_fpPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {args : List Val} (h : FlushPendingPre prog gEnv m0 os0 m os args) :
    FlushPendingPreLazy prog gEnv m0 os0 m os args := by
  obtain ⟨hlib, strmPtr, sb, soff, dw, nO, aO, a1, a2, a3, hinv, rest⟩ := h
  obtain ⟨hto, hsbo, hno, hao, hwrite, hbi⟩ := rest
  refine ⟨hlib, strmPtr, sb, soff, dw, nO, aO, a1, a2, a3, hinv.toLazy, hto, hsbo, hno, hao, ?_, hbi⟩
  rcases hwrite with hz | ⟨hw, hd⟩
  · exact Or.inl hz
  · right
    refine ⟨hw, (fun b hp hb => hd b hp (Or.inl hb)), ?_⟩
    intro ob ooff hp
    left
    intro heq
    exact hd ob (by rw [hp]; rfl) (Or.inr heq)

/-- `longest_match` against `LongestMatchPre2` / the frozen post (inhabited by `longestMatchSpec2`). -/
abbrev LongestMatchSpecB (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler) :=
  FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_longest_match
    (LongestMatchPre2 prog gEnv m0 os0) (FrozenLongestMatchPost prog gEnv m0 os0)

noncomputable def deflateBlocksSpecEnv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userExt : ExtHandler}
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert (Zlib.Proof.SpecEnv.insert (Zlib.Proof.SpecEnv.insert (Zlib.Proof.SpecEnv.insert
    (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)) flm.spec) ffw.spec) ftfb.spec) ffp.spec

/-! ## 5. Loop annotation: measure `lookahead + avail_in` and a compositional invariant -/

/-- Termination measure of the `for (;;)` loop: `s->lookahead + s->strm->avail_in`
(preserved by `fill_window`, decreased by every emitted symbol). -/
def blockLoopMeas (tags : TypeEnv) (s : SymState) : Nat :=
  match s.regs.lookup "s" with
  | some (.ptr b o, _) =>
    (readNatField? tags s.mem (.ptr b o) "internal_state" "lookahead").getD 0 +
    (match readField? tags s.mem (.ptr b o) "internal_state" "strm" with
     | some (.ptr sb soff) => (readNatField? tags s.mem (.ptr sb soff) "z_stream_s" "avail_in").getD 0
     | _ => 0)
  | _ => 0

/-- Every block-function post from the current memory `m` is one from the loop-entry memory `mE`. -/
def BlockPostComposes (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (mE : Mem) (osE : OSState) (args : List Val) (m : Mem) : Prop :=
  ∀ rv m' os', dbA1_FrozenBlockPostO prog gEnv m0 os0 m osE args rv m' os' →
    dbA1_FrozenBlockPostO prog gEnv m0 os0 mE osE args rv m' os'

/-- Loop-head invariant: the (corrected) block precondition holds again at the current memory, every
post from here composes back to the loop entry, and `k` is the current measure. -/
def blockLoopInv (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    SymState → Nat → SymState → Prop := fun s0 k s1 =>
  s1.os = s0.os ∧ s1.stack = s0.stack ∧
  (∀ x, x ≠ "bflush" → s1.regs.lookup x = s0.regs.lookup x) ∧
  (∃ v, s1.regs.lookup "bflush" = some (v, .int .i32)) ∧
  ∃ stBid flush,
    s0.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    DeflateFastPre2 prog gEnv m0 os0 s1.mem s1.os [.ptr stBid 0, .int .i32 flush] ∧
    BlockPostComposes prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush] s1.mem ∧
    k = blockLoopMeas prog.tags s1

def blockAnnCfg (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnConfig where
  loops := fun
    | 0 => some { inv := blockLoopInv prog gEnv m0 os0, meas := blockLoopMeas prog.tags }
    | _ => none

def deflateHuffAnn (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  annotateCStmt (blockAnnCfg prog gEnv m0 os0) deflateTU_fn_deflate_huff.body

theorem deflateHuffAnn_erase (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (deflateHuffAnn prog gEnv m0 os0).erase = deflateTU_fn_deflate_huff.body :=
  erase_annotateCStmt _ _

/-- The VC of `deflate_huff` (its body against `blockLoopInv` / `blockLoopMeas`): the remaining
unfinished segment, kept as an explicit named obligation. -/
def DeflateHuffVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  vcFn prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm) deflateTU_fn_deflate_huff
    (deflateHuffAnn prog gEnv m0 os0) (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0)

/-- `deflate_huff` packaged as a `FrozenCallSpec` (corrected precondition `DeflateFastPre2`, frozen
postcondition), given the callee specs and the body VC. All framing side conditions are proved. -/
noncomputable def deflateHuffSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hvc : DeflateHuffVC prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_huff
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (deflateBlocksSpecEnv ffw ftfb ffp flm) deflateTU_fn_deflate_huff
    (deflateHuffAnn prog gEnv m0 os0) (DeflateFastPre2 prog gEnv m0 os0)
    (dbA1_FrozenBlockPostO prog gEnv m0 os0)
    h.prog_fns_deflate_huff (deflateHuffAnn_erase prog gEnv m0 os0)
    (by intro p hp; simp [deflateTU_fn_deflate_huff] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl) deflateBlockPost_ext (deflateFastPre2_mono h) deflateBlockPost_stack
    deflateBlockPost_drop hvc

end Zlib.Proof
