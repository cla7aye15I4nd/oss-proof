import Zlib.Proof.DeflateWinBase

/-!
# `deflateParams`: analysis, findings, and pure hash-chain lemmas (`Zlib.Proof.DeflateApiParams1`)

## Hand-off (newest file: see the highest-numbered `DeflateApiParams*.lean`)

## 1. DSL statement list of `deflateParams` (patched build, `Zlib/Deflate.lean`)

```
S0  deflate_state *s;  compress_func func;
S1  if (deflateStateCheck(strm)) return Z_STREAM_ERROR;
S2  s = strm->state;
S3  if (level == Z_DEFAULT_COMPRESSION) level = 6;
S4  if (level < 0 || level > 9 || strategy < 0 || strategy > Z_FIXED) return Z_STREAM_ERROR;
S5  func = configuration_table[s->level].func;
S6  if ((strategy != s->strategy || func != configuration_table[level].func) && s->last_flush != -2) {
S6a   int err = deflate(strm, Z_BLOCK);
S6b   if (err == Z_STREAM_ERROR) return err;
S6c   if (strm->avail_in || (s->strstart - s->block_start) + s->lookahead) return Z_BUF_ERROR;
    }
S7  if (s->level != level) {
S7a   if (s->level == 0 && s->matches != 0) {
        if (s->matches == 1) slide_hash(s); else CLEAR_HASH(s);
        s->matches = 0;
      }
S7b   s->level = level;
S7c   s->max_lazy_match = configuration_table[level].max_lazy;  (good_match, nice_match, max_chain_length)
    }
S8  s->strategy = strategy;
S9  return Z_OK;
```
`CLEAR_HASH(s)` is the patched macro `s->head[s->hash_size-1] = NIL; zmemzero(s->head, (hash_size-1)*2);
s->slid = 0;`.  Function pointers compare by symbol (`C99/Semantics.lean`, `.fnPtr s1, .fnPtr s2 => s1 == s2`);
`InitLibzAllProps.configuration_table_prop` gives every row of the read-only table, in particular
`func` = `deflate_stored` exactly for row 0, `deflate_fast` for 1..3, `deflate_slow` for 4..9.

## 2. Frozen `DeflateParamsPre` / `FrozenDeflateParamsPost` (`FrozenSpecs.lean`) checked

`DeflateParamsPre` is clause for clause `DeflatePre` with `[strm, level, strategy]`: library globals,
`DeflateStateInv`, accumulators, ownership, `gzhead` readiness/disjointness and `gzindex` bounds, the
`next_in`/`avail_in`/`next_out`/`avail_out` buffer facts and `DeflateRestSlack`.  The public contract
(`deflateParams_contract`) is textually the `deflate_contract` (same `requires` / `modifies` / `ensures`).
zlib.h: "If the compression approach ... or the strategy is changed, and if there have been any deflate()
calls since the state was initialized or reset, then the input available so far is compressed with the old
level and strategy using deflate(strm, Z_BLOCK)" and "Z_BUF_ERROR if there was not enough output space".
So requiring `deflate`'s stream precondition (`next_in`/`avail_in`, `next_out`/`avail_out` valid) is what
the documented `deflate(strm, Z_BLOCK)` call reads: no narrowing beyond the documentation.  zlib.h does not
require `avail_out ≠ 0` (it only says the call may then return `Z_BUF_ERROR`), and neither does the contract.

* P1 (`DeflatePreW` extra facts).  The callee `deflate` is taken against `DeflatePreW = DeflatePre ∧ DMExtra`.
  `DMExtra.zerr`, `.st` and `.pendOut` follow from `InitLibzAllProps`, `DeflateRestSlack` and
  `DeflateStateInv` (as in `DeflateSafeOblW2.toW`); `DMExtra.lastFlushRange` (`-2 ≤ last_flush ≤ 5`) and
  `DMExtra.m11` (M11 head clause) are NOT in `DeflateStateInv` / `DeflateParamsPre` (the `deflate()` agent
  takes them as `DeflateSafeOblW2.lfRange` / `.m11`).  They are taken here as the named hypothesis
  `DapExtra` (same statements over `DeflateParamsPre` states); they are true in zlib (`last_flush` is only
  ever `-2`, `-1` or a validated flush value) and belong in the shared invariant.
* P2 (`level = 0 → sym_next = 0` after a change TO level 0; `DeflateRestSlack` I3 in the post).
  The change 1..9 → 0 changes `func`, so S6a runs unless `last_flush == -2`.
  (a) `last_flush == -2`: `DeflateIdleLookExtra` gives `lookahead = 0 ∧ block_start = strstart`, but no
      clause gives `sym_next = 0`.
  (b) S6a ran, returned `≠ Z_STREAM_ERROR`, and S6c passed: `avail_in = 0`, and (with
      `0 ≤ strstart - block_start` from `DeflateStateInvCore`) `strstart = block_start ∧ lookahead = 0`
      (`dap_test_zero`).  The post of `deflate` (`FrozenDeflatePostC`, `DeflateX`) and `DeflateStateInv`
      give nothing relating `sym_next` to `strstart - block_start`; `DeflateRestSlack` I3 after `deflate`
      is for the OLD level (≠ 0) and is vacuous.
  Concrete path on which the clause is not derivable: `deflateInit(level 1)`, `deflate(Z_NO_FLUSH)` with
  output space exhausted mid-block is excluded by S6c only if `strstart > block_start` is known whenever
  `sym_next > 0`.  In zlib this holds (every tallied symbol covers ≥ 1 byte of `[block_start, strstart)`;
  `FLUSH_BLOCK` resets `sym_next` before `block_start := strstart`), so this is a MISSING INVARIANT CLAUSE,
  not a code issue.  Proposed clause (at rest, e.g. in `DeflateRestSlack`):
  `sym_next ≠ 0 → block_start < strstart` (or `sym_next ≤ 3 * (strstart - block_start)`); with
  `DeflateIdleLookExtra` it also settles (a).  Until then I3 after S7b with `level = 0` is the named
  hypothesis `DapSymZero`.
* P3 (hash chains, level-indexed clauses of `DeflateStateInvCore` / `DeflateStrictHeadExtra`).
  - old level 0, `matches = 1` (`SlidOnceValid`): after `slide_hash` the chains are `ValidPrevChain … strstart`
    and strictly below `strstart - insert` (`dap_chain_after_slide`, proved below).
  - old level 0, `matches ≥ 2` (no chain clause): after `CLEAR_HASH` every head entry is 0, which gives
    `ValidPrevChain` for every bound and the strict bound (`dap_chain_of_zero_head`, proved below).
  - old level ≠ 0, new level 0, `matches = 1`: the new form needs `SlidOnceValid`; it follows from the strict
    head clause (`dap_slidOnce_of_strict`, proved below), so no `level ≠ 0 → matches = 0` clause is needed.
  - `matches = 0` or `matches ≥ 2` with old level ≠ 0: the clauses do not depend on `level`.
  Verdict: the level 0 → non-zero transition is sound against the current invariant.
* P4 (`DeflateBaseRestExtra`: `match_available = 1 → 4 ≤ level ∧ strategy ∉ {2,3} ∧ …`).  Re-established:
  without S6a, `func` and `strategy` are unchanged, and rows with `func = deflate_slow` are exactly 4..9;
  with `last_flush = -2` the clause itself gives `match_available = 0`; after S6a + S6c,
  `strstart = block_start` contradicts `block_start < strstart`, so `match_available = 0`.
* P5 (`DeflateIdleLookExtra`: `level = 0 → lookahead = 0 ∧ 0 ≤ block_start`).  Re-established on both
  paths of P2 (`lookahead = 0`, `block_start = strstart ≥ 0`).
* P6 (`FrozenDeflateParamsPost`).  Matches the C code (the `deflate` frame of the `Z_BLOCK` call plus writes to
  the state block and the owned `head` / `prev` blocks).  Unlike `DeflatePost` it has no `msg` clause
  (`deflate` may set `strm->msg` through `ERR_RETURN`); if `ZlibInv` / `stream_step_post` needs `msg`
  facts, the bridge `DapSafeObl.postImp` cannot be proved from it.  Reported, not edited.
* P7 (parameter fields).  `DeflateStateInv` only requires `max_lazy_match`, `good_match`, `nice_match`,
  `max_chain_length` to be readable (no clause ties them to `configuration_table[level]`), so S7c only
  has to keep them readable.

## 3. Segment plan

1. this file: findings and the pure lemmas for P2 (arithmetic), P3.
2. `DeflateApiParams2`: specs, the named body-VC / frame / bridge hypotheses and `deflateParams_safe_of`
   in the bundle field's type.
3. `DeflateApiParams3`…: body VC segments (entry check S1–S4, flush S5–S6, level block S7, tail S8–S9).
-/

namespace Zlib.Proof.DeflateApiParams

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

/-- S6c arithmetic: the test value is zero only at `strstart = block_start ∧ lookahead = 0`. -/
theorem dap_test_zero {ss look : Nat} {bs : Int} (h0 : 0 ≤ (ss : Int) - bs)
    (h : (ss : Int) - bs + look = 0) : (ss : Int) = bs ∧ look = 0 := by omega

/-- Slide map on a 16-bit entry. -/
private theorem dap_sub16 (w : Nat) (bv : BitVec 16) :
    (BitVec.ofNat 16 (bv.toNat - w)).toNat = bv.toNat - w := by
  have hlt : bv.toNat - w < 65536 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) bv.isLt
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- Reachability after `slide_hash` comes from deferred-slide reachability before it. -/
private theorem dap_reach_after_slide {tags : TypeEnv} {m m' : Mem}
    {headBid prevBid : BlockId} {hsize wsize strstart insert : Nat}
    (hwpos : 0 < wsize)
    (hhd_slide : ∀ i < hsize, ∀ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) →
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) =
        some (.int .u16 (if wsize ≤ hv.toNat then BitVec.ofNat 16 (hv.toNat - wsize) else 0#16)))
    (hpv_slide : ∀ j < wsize, ∀ pv : BitVec 16,
      Sem.readVal tags m prevBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 pv) →
      Sem.readVal tags m' prevBid (Int64.ofNat (2 * j)) (.int .u16) =
        some (.int .u16 (if wsize ≤ pv.toNat then BitVec.ofNat 16 (pv.toNat - wsize) else 0#16)))
    (hso : SlidOnceValid tags m headBid prevBid hsize wsize strstart insert) :
    ∀ p, PrevReachable tags m' headBid prevBid hsize wsize strstart p →
      SlidPrevReachable tags m headBid prevBid hsize wsize strstart p := by
  intro p hpr
  induction hpr with
  | @head i hv' hi hp0 hle hhor hrv' =>
    obtain ⟨hv, hrv, _⟩ := hso.1 i hi
    have e := hhd_slide i hi hv hrv
    rw [hrv'] at e
    injection e with e1; injection e1 with _ e2
    subst e2
    by_cases hge : wsize ≤ hv.toNat
    · simp only [hge, ↓reduceIte, dap_sub16] at hp0 hle hhor ⊢
      exact .head hi (by omega) hle (by omega) hrv
    · simp only [hge, ↓reduceIte] at hp0; exact absurd hp0 (by decide)
  | @step q pv' _ hp0 hle hhor hrv' ih =>
    obtain ⟨pv, hrv, _⟩ := hso.2 q ih
    have e := hpv_slide (q % wsize) (Nat.mod_lt q hwpos) pv hrv
    rw [hrv'] at e
    injection e with e1; injection e1 with _ e2
    subst e2
    by_cases hge : wsize ≤ pv.toNat
    · simp only [hge, ↓reduceIte, dap_sub16] at hp0 hle hhor ⊢
      exact .step ih (by omega) hle (by omega) hrv
    · simp only [hge, ↓reduceIte] at hp0; exact absurd hp0 (by decide)

/-- P3, `matches = 1`: `slide_hash` on a deferred-slide (`SlidOnceValid`) table yields `ValidPrevChain …
strstart` and the strict head bound (the new-level clauses of `DeflateStateInvCore` /
`DeflateStrictHeadExtra`). -/
theorem dap_chain_after_slide {tags : TypeEnv} {m m' : Mem}
    {headBid prevBid : BlockId} {hsize wsize strstart insert : Nat}
    (hwpos : 0 < wsize)
    (hhd_slide : ∀ i < hsize, ∀ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) →
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) =
        some (.int .u16 (if wsize ≤ hv.toNat then BitVec.ofNat 16 (hv.toNat - wsize) else 0#16)))
    (hpv_slide : ∀ j < wsize, ∀ pv : BitVec 16,
      Sem.readVal tags m prevBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 pv) →
      Sem.readVal tags m' prevBid (Int64.ofNat (2 * j)) (.int .u16) =
        some (.int .u16 (if wsize ≤ pv.toNat then BitVec.ofNat 16 (pv.toNat - wsize) else 0#16)))
    (hso : SlidOnceValid tags m headBid prevBid hsize wsize strstart insert) :
    ValidPrevChain tags m' headBid prevBid hsize wsize strstart ∧
    (∀ i < hsize, ∃ hv' : BitVec 16,
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv') ∧
      (hv'.toNat = 0 ∨ hv'.toNat + insert < strstart)) := by
  have hstrict : ∀ i < hsize, ∃ hv' : BitVec 16,
      Sem.readVal tags m' headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv') ∧
      (hv'.toNat = 0 ∨ hv'.toNat + insert < strstart) := by
    intro i hi
    obtain ⟨hv, hrv, hb⟩ := hso.1 i hi
    refine ⟨_, hhd_slide i hi hv hrv, ?_⟩
    by_cases hge : wsize ≤ hv.toNat
    · simp only [hge, ↓reduceIte, dap_sub16]; omega
    · simp only [hge, ↓reduceIte]; exact Or.inl rfl
  refine ⟨⟨fun i hi => ?_, fun p hpr => ?_⟩, hstrict⟩
  · obtain ⟨hv', hrv', hb⟩ := hstrict i hi
    exact ⟨hv', hrv', by omega⟩
  · have hs := dap_reach_after_slide hwpos hhd_slide hpv_slide hso p hpr
    obtain ⟨pv, hrv, hlt⟩ := hso.2 p hs
    refine ⟨_, hpv_slide (p % wsize) (Nat.mod_lt p hwpos) pv hrv, ?_⟩
    by_cases hge : wsize ≤ pv.toNat
    · simp only [hge, ↓reduceIte, dap_sub16] at hlt ⊢; exact hlt
    · simp only [hge, ↓reduceIte] at hlt ⊢; exact hlt

/-- P3, `CLEAR_HASH`: an all-zero head table gives `ValidPrevChain` for every bound and the strict bound. -/
theorem dap_chain_of_zero_head {tags : TypeEnv} {m : Mem}
    {headBid prevBid : BlockId} {hsize wsize bound insert : Nat}
    (hhd : ∀ i < hsize,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 0#16)) :
    ValidPrevChain tags m headBid prevBid hsize wsize bound ∧
    (∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + insert < bound)) := by
  refine ⟨⟨fun i hi => ⟨0#16, hhd i hi, Nat.zero_le _⟩, fun p hpr => ?_⟩,
    fun i hi => ⟨0#16, hhd i hi, Or.inl rfl⟩⟩
  exfalso
  induction hpr with
  | head hi hp0 _ _ hrv =>
    rw [hhd _ hi] at hrv
    injection hrv with e1; injection e1 with _ e2; subst e2
    exact absurd hp0 (by decide)
  | step _ _ _ _ _ ih => exact ih

/-- P3, change to level 0 with `matches = 1`: the strict head bound gives `SlidOnceValid`. -/
theorem dap_slidOnce_of_strict {tags : TypeEnv} {m : Mem}
    {headBid prevBid : BlockId} {hsize wsize strstart insert : Nat}
    (hhd : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      (hv.toNat = 0 ∨ hv.toNat + insert < strstart)) :
    SlidOnceValid tags m headBid prevBid hsize wsize strstart insert := by
  refine ⟨fun i hi => ?_, fun p hpr => ?_⟩
  · obtain ⟨hv, hrv, hb⟩ := hhd i hi
    exact ⟨hv, hrv, by omega⟩
  · exfalso
    induction hpr with
    | @head i hv hi hgt _ hhor hrv =>
      obtain ⟨hv0, hrv0, hb⟩ := hhd i hi
      rw [hrv] at hrv0
      injection hrv0 with e1; injection e1 with _ e2; subst e2
      omega
    | step _ _ _ _ _ ih => exact ih

end Zlib.Proof.DeflateApiParams
