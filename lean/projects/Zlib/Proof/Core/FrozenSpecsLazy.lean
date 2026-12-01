import Zlib.Proof.Core.FrozenSpecs

/-!
# Relaxed ("Lazy") deflate invariant and callee contracts (`Zlib.Proof.FrozenSpecsLazy`)

`deflate_slow`'s lazy-literal arm runs `FLUSH_BLOCK_ONLY(s, 0)` (`_tr_flush_block`, then
`flush_pending`) after this iteration's `INSERT_STRING` stored `head[ins_h] = strstart` and before
`strstart++` (correction C9). There `DeflateStateInv` fails in exactly two sub-clauses:

* (a) `DeflateStrictHeadCore`: `hv = 0 ∨ hv + insert < strstart` (the fresh entry has `hv = strstart`);
  relaxed here to `hv = 0 ∨ hv + insert ≤ strstart` (`DeflateStrictHeadCoreLazy`);
* (b) the lazy distance clause of `DeflateStateInvCore`
  (`matchAvail = 1 ∧ 3 ≤ matchLen → 1 ≤ d ∧ d ≤ wsize - 262`, `d` the 32-bit `strstart - 1 - matchStart`);
  relaxed here to the disjunction of the original conclusion and
  `matchStart < strstart ∧ strstart - 1 - matchStart ≤ wsize - 262` (`DeflateStateInvCoreLazy`).

Every other conjunct, and the conjunct nesting, is verbatim. The callee contracts `…PreLazy` /
`…PostLazy` replace the invariant by its Lazy form; `…PostLazy` additionally carries the full frozen
post whenever the frozen pre held, so a relaxed contract dominates the frozen one
(`FrozenCallSpec.dominate`).

## What each `…PostLazyC` provides (for callers at the relaxed site)

Each `…PostLazyBase` is the frozen `…Post` verbatim with `DeflateStateInv` (`…Core`) replaced by
`DeflateStateInvLazy` (`…CoreLazy`); each `…PostLazyC` is the frozen `Frozen…Post` verbatim over that base.
None of the four frozen posts carries `DeflateRestSlack` facts, so there is nothing of that kind to restate.

| post | invariant | unchanged / accounting | frame / effect | errno |
|---|---|---|---|---|
| `TrFlushBitsPostLazyC` | `CoreLazy m`, `InvLazy m'` | `internal_state` fields except `bi_buf`, `bi_valid`, `pending`; `bv'`, `pend'` formulas; `bv < 8 → bi_buf` kept | `FramePreserved` / `LocalEffect` on `stBid ∨ (8 ≤ bv ∧ pbufBid)`, no ranges; `os' = os` | by footprint (frozen post has no conjunct): `TrFlushBitsPostLazyC.errnoReadable` |
| `FlushPendingPostLazyC` | `InvLazy m`, `InvLazy m'` | `internal_state` fields except `pending`, `pending_out`, `bi_buf`, `bi_valid`; stream `next_in`, `avail_in`, `total_in`, `data_type`, `msg`; `StreamAccumulatorsInit` kept; `bv'`, `avail_out'`, `pend'`, `next_out'` formulas; `pend' = 0 → pending_out = pbuf+0`; `Readable m' next_out len`; out-buffer writability | `PreservesOutsideRange` stream 112 / out buffer; `FramePreserved` on `sb ∨ stBid ∨ (8 ≤ bv ∧ pbufBid) ∨ out block`; `LocalEffect` with touched-block bound; `StackPostPreserved`, `NoHeapLeak`; `os' = os` | conjunct `ErrnoReadable m os → ErrnoReadable m' os'` (memcpy into the caller's buffer) |
| `TrStoredBlockPostLazyC` | `InvLazy m`, `InvLazy m'` | `internal_state` fields except `bi_buf`, `bi_valid`, `bi_used`, `pending`; `pend' = pend + (bv+10)/8 + 4 + len`; `bi_valid = 0` | `FramePreserved` / `LocalEffect` on `stBid ∨ pbufBid`, no ranges; `os' = os` | by footprint: `TrStoredBlockPostLazyC.errnoReadable` |
| `TrFlushBlockPostLazyC` | `InvLazy m`, `InvLazy m'` | `sym_next = 0`; `internal_state` fields `level strategy wrap status gzhead gzindex method last_flush w_size w_bits w_mask window window_size strstart block_start lookahead match_available match_length prev_length match_start prev_match insert slid high_water pending_out pending_buf pending_buf_size sym_buf lit_bufsize sym_end strm head prev ins_h hash_size hash_bits hash_mask hash_shift`; stream `next_in avail_in total_in next_out avail_out total_out adler msg`; `StreamAccumulatorsInit` kept | `PreservesOutsideRange` stream 112; `FramePreserved` on `sb ∨ stBid ∨ pbufBid`; `LocalEffect` with range `(sb, soff, soff+112)` and blocks `stBid ∨ pbufBid`; `os' = os` | by footprint: `TrFlushBlockPostLazyC.errnoReadable h` |

`head` / `prev` / `window` blocks: not in any footprint above, so unchanged by `FramePreserved`
(`DeflateStateInvCoreLazy.head_prev_of_frame` / `head_prev_ne`; `window` via `owned_heap`).
NOT provided (as in the frozen posts): the full `DeflateStateInv` at `m'` (restore after `strstart++`, e.g. with
`DeflateStateInvLazy.toFull`-style reasoning on `lazyClauseFields`); for `_tr_flush_block`, the fields
`matches` (reset to 0 by `init_block`, value not stated), `bi_buf`, `bi_valid`, `bi_used`, `opt_len`,
`static_len`, `heap_len`, `heap_max`, `max_chain_length`, `max_lazy_match`, `good_match`, `nice_match`
are not in the unchanged list (only the invariant's bounds hold for them).
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec

/-! ## The Lazy invariant -/

/-- `DeflateStateInvCore` with the lazy distance clause (b) relaxed (see the module doc). -/
def DeflateStateInvCoreLazy (tags : TypeEnv) (gEnv : Env) (m : Mem)
    (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  dw.ownedList.Nodup ∧
  HeapRwBlock m dw.stBid 5968 8 ∧
  readField? tags m strmPtr "z_stream_s" "state" = some (.ptr dw.stBid 0) ∧
  readField? tags m strmPtr "z_stream_s" "zalloc" = some (.fnPtr "zcalloc") ∧
  readField? tags m strmPtr "z_stream_s" "zfree" = some (.fnPtr "zcfree") ∧
  (∃ op, readField? tags m strmPtr "z_stream_s" "opaque" = some op ∧
    (op = .null ∨ ∃ ob ooff, op = .ptr ob ooff)) ∧
  (∃ ad, readNatField? tags m strmPtr "z_stream_s" "adler" = some ad) ∧
  let s : Val := .ptr dw.stBid 0
  readField? tags m s "internal_state" "strm" = some strmPtr ∧
  (∃ status, readIntField? tags m s "internal_state" "status" = some status ∧
    status ∈ ([42, 57, 69, 73, 91, 103, 113, 666] : List Int)) ∧
  (∃ wrap, readIntField? tags m s "internal_state" "wrap" = some wrap ∧ -2 ≤ wrap ∧ wrap ≤ 2 ∧
    (wrap < 0 → readIntField? tags m s "internal_state" "status" = some 666)) ∧
  (∃ gzhd, readField? tags m s "internal_state" "gzhead" = some gzhd ∧
    (gzhd = .null ∨ ∃ hb hoff, gzhd = .ptr hb hoff)) ∧
  (∃ gzidx method lastFlush level strategy,
    readNatField? tags m s "internal_state" "gzindex" = some gzidx ∧
    readNatField? tags m s "internal_state" "method" = some method ∧ method = 8 ∧
    readIntField? tags m s "internal_state" "last_flush" = some lastFlush ∧
    readIntField? tags m s "internal_state" "level" = some level ∧ 0 ≤ level ∧ level ≤ 9 ∧
    readIntField? tags m s "internal_state" "strategy" = some strategy ∧ 0 ≤ strategy ∧ strategy ≤ 4) ∧
  (∃ wbits wsize wmask winSize,
    readNatField? tags m s "internal_state" "w_bits" = some wbits ∧
    readNatField? tags m s "internal_state" "w_size" = some wsize ∧
    readNatField? tags m s "internal_state" "w_mask" = some wmask ∧
    readNatField? tags m s "internal_state" "window_size" = some winSize ∧
    9 ≤ wbits ∧ wbits ≤ 15 ∧ wsize = 2 ^ wbits ∧ wmask = wsize - 1 ∧ winSize = 2 * wsize ∧
    readField? tags m s "internal_state" "window" = some (.ptr dw.winBid 0) ∧
    HeapRwBlock m dw.winBid winSize 1 ∧
    readField? tags m s "internal_state" "prev" = some (.ptr dw.prevBid 0) ∧
    HeapRwBlock m dw.prevBid (2 * wsize) 2 ∧
    (∀ pblk, m.blocks dw.prevBid = some pblk → pblk.baseAddr.toNat % 2 = 0) ∧
    NonPtrBytes m dw.prevBid (2 * wsize) ∧
    (∃ insH hbits hsize hmask hshift hblk,
      readNatField? tags m s "internal_state" "ins_h" = some insH ∧
      readNatField? tags m s "internal_state" "hash_bits" = some hbits ∧
      readNatField? tags m s "internal_state" "hash_size" = some hsize ∧
      readNatField? tags m s "internal_state" "hash_mask" = some hmask ∧
      readNatField? tags m s "internal_state" "hash_shift" = some hshift ∧
      8 ≤ hbits ∧ hbits ≤ 16 ∧ hsize = 2 ^ hbits ∧ hmask = hsize - 1 ∧
      1 ≤ hshift ∧ hshift ≤ hbits ∧ insH < hsize ∧
      readField? tags m s "internal_state" "head" = some (.ptr dw.headBid 0) ∧
      m.blocks dw.headBid = some hblk ∧ hblk.kind = .heap ∧ hblk.perm = .rw ∧
      2 * hsize ≤ hblk.size ∧ 2 ≤ hblk.align ∧ hblk.baseAddr.toNat % 2 = 0 ∧
      (∀ i < hsize, ∃ hv : BitVec 16,
        Sem.readVal tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        hv.toNat < 2 * wsize)) ∧
    (∃ blockStart matchLen prevMatch matchAvail strstart matchStart lookahead prevLen
        maxChain maxLazy goodMatch niceMatch insert slid highWater wblk,
      readIntField? tags m s "internal_state" "block_start" = some blockStart ∧
      readNatField? tags m s "internal_state" "match_length" = some matchLen ∧
      readNatField? tags m s "internal_state" "prev_match" = some prevMatch ∧
      readIntField? tags m s "internal_state" "match_available" = some matchAvail ∧
      readNatField? tags m s "internal_state" "strstart" = some strstart ∧
      readNatField? tags m s "internal_state" "match_start" = some matchStart ∧
      readNatField? tags m s "internal_state" "lookahead" = some lookahead ∧
      readNatField? tags m s "internal_state" "prev_length" = some prevLen ∧
      readNatField? tags m s "internal_state" "max_chain_length" = some maxChain ∧
      readNatField? tags m s "internal_state" "max_lazy_match" = some maxLazy ∧
      readNatField? tags m s "internal_state" "good_match" = some goodMatch ∧
      readIntField? tags m s "internal_state" "nice_match" = some niceMatch ∧
      readNatField? tags m s "internal_state" "insert" = some insert ∧
      readIntField? tags m s "internal_state" "slid" = some slid ∧
      readNatField? tags m s "internal_state" "high_water" = some highWater ∧
      insert ≤ strstart ∧ strstart + lookahead ≤ winSize ∧ highWater ≤ winSize ∧
      strstart + lookahead ≤ highWater ∧
      0 ≤ (strstart : Int) - blockStart ∧ (strstart : Int) - blockStart ≤ 2 ^ 30 ∧
      (matchAvail = 0 ∨ matchAvail = 1) ∧ (matchAvail = 1 → 1 ≤ strstart) ∧
      prevLen ≤ 258 ∧ matchLen ≤ 258 ∧ (slid = 0 ∨ slid = 1) ∧
      (matchAvail = 1 ∧ 3 ≤ matchLen →
        (let d := (BitVec.ofNat 32 strstart - 1#32 - BitVec.ofNat 32 matchStart).toNat;
          1 ≤ d ∧ d ≤ wsize - 262) ∨
        (matchStart < strstart ∧ strstart - 1 - matchStart ≤ wsize - 262)) ∧
      m.blocks dw.winBid = some wblk ∧
      ∀ j < highWater, ∃ u : UInt8, wblk.bytes j = .byte u)) ∧
  (∃ litBuf pbufSize pOutOff pending symNext symEnd optLen staticLen matches_ biBuf biValid biUsed pblk,
    readNatField? tags m s "internal_state" "lit_bufsize" = some litBuf ∧
    readNatField? tags m s "internal_state" "pending_buf_size" = some pbufSize ∧
    readField? tags m s "internal_state" "pending_buf" = some (.ptr dw.pbufBid 0) ∧
    readField? tags m s "internal_state" "pending_out" = some (.ptr dw.pbufBid (Int64.ofNat pOutOff)) ∧
    readNatField? tags m s "internal_state" "pending" = some pending ∧
    readField? tags m s "internal_state" "sym_buf" = some (.ptr dw.pbufBid (Int64.ofNat litBuf)) ∧
    readNatField? tags m s "internal_state" "sym_next" = some symNext ∧
    readNatField? tags m s "internal_state" "sym_end" = some symEnd ∧
    readNatField? tags m s "internal_state" "opt_len" = some optLen ∧
    readNatField? tags m s "internal_state" "static_len" = some staticLen ∧
    readNatField? tags m s "internal_state" "matches" = some matches_ ∧
    readNatField? tags m s "internal_state" "bi_buf" = some biBuf ∧
    readIntField? tags m s "internal_state" "bi_valid" = some biValid ∧
    readIntField? tags m s "internal_state" "bi_used" = some biUsed ∧
    128 ≤ litBuf ∧ litBuf ≤ 32768 ∧
    pbufSize = 4 * litBuf ∧ symEnd = (litBuf - 1) * 3 ∧ symNext ≤ symEnd ∧
    pOutOff + pending ≤ pbufSize ∧ 0 ≤ biValid ∧ biValid ≤ 16 ∧
    (pending = 0 → pOutOff = 0) ∧
    (8 ≤ biValid → pOutOff = 0) ∧
    (16 ≤ biValid → pending + 2 ≤ pbufSize) ∧
    (8 ≤ biValid → pending + 1 ≤ pbufSize) ∧
    m.blocks dw.pbufBid = some pblk ∧ pblk.kind = .heap ∧ pblk.perm = .rw ∧
    pbufSize ≤ pblk.size ∧ 1 ≤ pblk.align ∧
    (∀ j < pending, ∃ u : UInt8, pblk.bytes (pOutOff + j) = .byte u) ∧
    (∀ j < symNext, ∃ u : UInt8, pblk.bytes (litBuf + j) = .byte u)) ∧
  (∃ b_sld b_sdd b_sbld,
    gEnv.lookup "static_l_desc" = some (b_sld, staticTreeDescConstTy) ∧
    gEnv.lookup "static_d_desc" = some (b_sdd, staticTreeDescConstTy) ∧
    gEnv.lookup "static_bl_desc" = some (b_sbld, staticTreeDescConstTy) ∧
    Sem.readVal tags m dw.stBid 2904 (.ptr ctDataCTy) = some (.ptr dw.stBid 212) ∧
    Sem.readVal tags m dw.stBid 2920 (.ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s")))) =
      some (.ptr b_sld 0) ∧
    Sem.readVal tags m dw.stBid 2928 (.ptr ctDataCTy) = some (.ptr dw.stBid 2504) ∧
    Sem.readVal tags m dw.stBid 2944 (.ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s")))) =
      some (.ptr b_sdd 0) ∧
    Sem.readVal tags m dw.stBid 2952 (.ptr ctDataCTy) = some (.ptr dw.stBid 2748) ∧
    Sem.readVal tags m dw.stBid 2968 (.ptr (.const_ (.typedef "static_tree_desc" (.structTy "static_tree_desc_s")))) =
      some (.ptr b_sbld 0)) ∧
  (∃ lmc dmc blmc heapLen heapMax,
    Sem.readVal tags m dw.stBid 2912 (.int .i32) = some (.int .i32 lmc) ∧
    Sem.readVal tags m dw.stBid 2936 (.int .i32) = some (.int .i32 dmc) ∧
    Sem.readVal tags m dw.stBid 2960 (.int .i32) = some (.int .i32 blmc) ∧
    readIntField? tags m s "internal_state" "heap_len" = some heapLen ∧
    readIntField? tags m s "internal_state" "heap_max" = some heapMax ∧
    0 ≤ heapLen ∧ heapLen ≤ 572 ∧ 0 ≤ heapMax ∧ heapMax ≤ 573) ∧
  (∀ i < 573, ∃ fc dl : BitVec 16,
    Sem.readVal tags m dw.stBid (Int64.ofNat (212 + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
    Sem.readVal tags m dw.stBid (Int64.ofNat (212 + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
  (∀ i < 61, ∃ fc dl : BitVec 16,
    Sem.readVal tags m dw.stBid (Int64.ofNat (2504 + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
    Sem.readVal tags m dw.stBid (Int64.ofNat (2504 + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
  (∀ i < 39, ∃ fc dl : BitVec 16,
    Sem.readVal tags m dw.stBid (Int64.ofNat (2748 + 4 * i)) (.int .u16) = some (.int .u16 fc) ∧
    Sem.readVal tags m dw.stBid (Int64.ofNat (2748 + 4 * i + 2)) (.int .u16) = some (.int .u16 dl)) ∧
  (∀ i < 16, ∃ bv : BitVec 16,
    Sem.readVal tags m dw.stBid (Int64.ofNat (2976 + 2 * i)) (.int .u16) = some (.int .u16 bv)) ∧
  (∀ i < 573, ∃ bv : BitVec 8,
    Sem.readVal tags m dw.stBid (Int64.ofNat (5308 + i)) (.int .u8) = some (.int .u8 bv)) ∧
  (∀ level matches_ wsize hsize strstart insert,
    readIntField? tags m s "internal_state" "level" = some level →
    readNatField? tags m s "internal_state" "matches" = some matches_ →
    readNatField? tags m s "internal_state" "w_size" = some wsize →
    readNatField? tags m s "internal_state" "hash_size" = some hsize →
    readNatField? tags m s "internal_state" "strstart" = some strstart →
    readNatField? tags m s "internal_state" "insert" = some insert →
    ((level ≠ 0 ∨ matches_ = 0) →
      ValidPrevChain tags m dw.headBid dw.prevBid hsize wsize strstart) ∧
    (level = 0 ∧ matches_ = 1 →
      SlidOnceValid tags m dw.headBid dw.prevBid hsize wsize strstart insert)) ∧
  DeflateSymTreeInv tags m dw

/-- `DeflateStrictHeadCore` with the strict bound relaxed to `hv + insert ≤ strstart` (clause (a)). -/
def DeflateStrictHeadCoreLazy (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  ∀ level matches_ hsize wsize strstart insert,
    readIntField? tags m s "internal_state" "level" = some level →
    readNatField? tags m s "internal_state" "matches" = some matches_ →
    readNatField? tags m s "internal_state" "hash_size" = some hsize →
    readNatField? tags m s "internal_state" "w_size" = some wsize →
    readNatField? tags m s "internal_state" "strstart" = some strstart →
    readNatField? tags m s "internal_state" "insert" = some insert →
    ((level ≠ 0 ∨ matches_ = 0) →
      ∀ i < hsize, ∃ hv : BitVec 16,
        Sem.readVal tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
        (hv.toNat = 0 ∨ hv.toNat + insert ≤ strstart)) ∧
    (level = 0 ∧ matches_ = 1 →
      SlidOnceValid tags m dw.headBid dw.prevBid hsize wsize strstart insert)

def DeflateStrictHeadExtraLazy (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) : Prop :=
  DeflateStrictHeadCoreLazy tags m dw ∧ DeflateHeadHorizon tags m dw

def DeflateStateRestExtraLazy (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) : Prop :=
  DeflateBaseRestExtra tags m dw ∧
  DeflateStrictHeadExtraLazy tags m dw ∧
  DeflateIdleLookExtra tags m dw

/-- `DeflateStateInv` with clauses (a) and (b) relaxed; same conjunct nesting. -/
def DeflateStateInvLazy (tags : TypeEnv) (gEnv : Env) (m : Mem)
    (strmPtr : Val) (dw : DeflateWitness) : Prop :=
  DeflateStateInvCoreLazy tags gEnv m strmPtr dw ∧
  DeflateStateRestExtraLazy tags m dw

/-- `DeflateStateRestTail` with the Lazy strict-head clause. -/
def DeflateStateRestTailLazy (tags : TypeEnv) (m : Mem) (dw : DeflateWitness) : Prop :=
  let s : Val := .ptr dw.stBid 0
  ((readField? tags m s "internal_state" "gzhead" = some .null →
      ∀ status, readIntField? tags m s "internal_state" "status" = some status →
        status ∉ ([69, 73, 91, 103] : List Int)) ∧
    (∀ matchLen matchAvail lookahead level strategy lastFlush blockStart strstart insert,
      readNatField? tags m s "internal_state" "match_length" = some matchLen →
      readIntField? tags m s "internal_state" "match_available" = some matchAvail →
      readNatField? tags m s "internal_state" "lookahead" = some lookahead →
      readIntField? tags m s "internal_state" "level" = some level →
      readIntField? tags m s "internal_state" "strategy" = some strategy →
      readIntField? tags m s "internal_state" "last_flush" = some lastFlush →
      readIntField? tags m s "internal_state" "block_start" = some blockStart →
      readNatField? tags m s "internal_state" "strstart" = some strstart →
      readNatField? tags m s "internal_state" "insert" = some insert →
      (3 ≤ matchLen → matchAvail = 1 ∧ matchLen ≤ lookahead + 1) ∧
      (matchAvail = 1 →
        4 ≤ level ∧ strategy ≠ 2 ∧ strategy ≠ 3 ∧ lastFlush ≠ -2 ∧ blockStart ≤ (strstart : Int)) ∧
      (3 ≤ lookahead → insert = 0))) ∧
  DeflateStrictHeadExtraLazy tags m dw ∧
  DeflateIdleLookExtra tags m dw

theorem DeflateStateRestExtraLazy.toRestTail {tags : TypeEnv} {m : Mem} {dw : DeflateWitness}
    (h : DeflateStateRestExtraLazy tags m dw) : DeflateStateRestTailLazy tags m dw :=
  ⟨⟨h.1.2.1, h.1.2.2⟩, h.2.1, h.2.2⟩

/-! ## Weakening to the Lazy invariant -/

theorem DeflateStrictHeadCore.toLazy {tags : TypeEnv} {m : Mem} {dw : DeflateWitness}
    (h : DeflateStrictHeadCore tags m dw) : DeflateStrictHeadCoreLazy tags m dw := by
  intro lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
  obtain ⟨h1, h2⟩ := h lv mt hs ws ss ins f1 f2 f3 f4 f5 f6
  refine ⟨fun ho i hi => ?_, h2⟩
  obtain ⟨hv, hrv, hb⟩ := h1 ho i hi
  exact ⟨hv, hrv, hb.imp id Nat.le_of_lt⟩

theorem DeflateStrictHeadExtra.toLazy {tags : TypeEnv} {m : Mem} {dw : DeflateWitness}
    (h : DeflateStrictHeadExtra tags m dw) : DeflateStrictHeadExtraLazy tags m dw :=
  ⟨h.1.toLazy, h.2⟩

theorem DeflateStateRestExtra.toLazy {tags : TypeEnv} {m : Mem} {dw : DeflateWitness}
    (h : DeflateStateRestExtra tags m dw) : DeflateStateRestExtraLazy tags m dw :=
  ⟨h.1, h.2.1.toLazy, h.2.2⟩

theorem DeflateStateRestTail.toLazy {tags : TypeEnv} {m : Mem} {dw : DeflateWitness}
    (h : DeflateStateRestTail tags m dw) : DeflateStateRestTailLazy tags m dw :=
  ⟨h.1, h.2.1.toLazy, h.2.2⟩

theorem DeflateStateInvCore.toLazy {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val}
    {dw : DeflateWitness} (h : DeflateStateInvCore tags gEnv m strmPtr dw) :
    DeflateStateInvCoreLazy tags gEnv m strmPtr dw := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
    ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
      w16,
      ⟨blockStart, matchLen, prevMatch, matchAvail, strstart, matchStart, lookahead, prevLen,
        maxChain, maxLazy, goodMatch, niceMatch, insert, slid, highWater, wblk,
        r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, hd, q12, q13⟩⟩,
    rest⟩ := h
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
    ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
      w16,
      ⟨blockStart, matchLen, prevMatch, matchAvail, strstart, matchStart, lookahead, prevLen,
        maxChain, maxLazy, goodMatch, niceMatch, insert, slid, highWater, wblk,
        r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
        q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, fun hc => Or.inl (hd hc), q12, q13⟩⟩,
    rest⟩

theorem DeflateStateInv.toLazy {tags : TypeEnv} {gEnv : Env} {m : Mem} {strmPtr : Val}
    {dw : DeflateWitness} (h : DeflateStateInv tags gEnv m strmPtr dw) :
    DeflateStateInvLazy tags gEnv m strmPtr dw :=
  ⟨h.1.toLazy, h.2.toLazy⟩

/-! ## Relaxed callee contracts -/

/-! ### `TrFlushBits` -/

/-- `TrFlushBitsPre` over `DeflateStateInvLazy`. -/
def TrFlushBitsPreLazy (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sPtr strmPtr sb soff dw bv pend pbsz,
    args = [sPtr] ∧ sPtr = .ptr dw.stBid 0 ∧ strmPtr = .ptr sb soff ∧
    DeflateStateInvCoreLazy prog.tags gEnv m strmPtr dw ∧
    DeflateStateRestTailLazy prog.tags m dw ∧
    sb ∉ dw.ownedList ∧
    readNatField? prog.tags m sPtr "internal_state" "bi_valid" = some bv ∧
    readNatField? prog.tags m sPtr "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m sPtr "internal_state" "pending_buf_size" = some pbsz ∧
    (8 ≤ bv → readField? prog.tags m sPtr "internal_state" "pending_out" = some (.ptr dw.pbufBid 0)) ∧
    (8 ≤ bv → readNatField? prog.tags m sPtr "internal_state" "sym_next" = some 0) ∧
    (16 ≤ bv → pend + 2 ≤ pbsz) ∧
    (8 ≤ bv → pend + 1 ≤ pbsz)

/-- `TrFlushBitsPost` over `DeflateStateInvLazy` (pre- and post-state). -/
def TrFlushBitsPostLazyBase (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sPtr strmPtr dw pend pend' bv bv', args = [sPtr] ∧ sPtr = .ptr dw.stBid 0 ∧
    DeflateStateInvCoreLazy prog.tags gEnv m strmPtr dw ∧
    DeflateStateInvLazy prog.tags gEnv m' strmPtr dw ∧
    readNatField? prog.tags m sPtr "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m' sPtr "internal_state" "pending" = some pend' ∧
    readNatField? prog.tags m sPtr "internal_state" "bi_valid" = some bv ∧
    readNatField? prog.tags m' sPtr "internal_state" "bi_valid" = some bv' ∧
    bv' = (if bv = 16 then 0 else if 8 ≤ bv then bv - 8 else bv) ∧
    pend' = pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0) ∧
    (bv < 8 →
      readField? prog.tags m' sPtr "internal_state" "bi_buf" =
        readField? prog.tags m sPtr "internal_state" "bi_buf") ∧
    (∀ fld, fld ∉ (["bi_buf", "bi_valid", "pending"] : List String) →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    FramePreserved m m' (fun b => b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid)) ∧
    StackPostPreserved m m' (fun _ => False) ∧
    NoHeapLeak m m' (fun _ => False)

/-- `FrozenTrFlushBitsPost` over `DeflateStateInvLazy`. -/
def TrFlushBitsPostLazyC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  TrFlushBitsPostLazyBase prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ (dw : DeflateWitness) (bv : Nat), args = [.ptr dw.stBid 0] ∧
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧
    LocalEffect m m' os os' [] (fun b => b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid))
      (fun _ => False) (fun _ => False)

/-- Relaxed post: the Lazy content, and the full frozen post whenever the frozen pre held. -/
def TrFlushBitsPostLazy (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  TrFlushBitsPostLazyC prog gEnv m0 os0 m os args ret m' os' ∧
  (TrFlushBitsPre prog gEnv m0 os0 m os args → FrozenTrFlushBitsPost prog gEnv m0 os0 m os args ret m' os')

/-! ### `FlushPending` -/

/-- `FlushPendingPre` over `DeflateStateInvLazy`. -/
def FlushPendingPreLazy (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ strmPtr sb soff dw nextOut availOut,
    args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
    DeflateStateInvLazy prog.tags gEnv m strmPtr dw ∧
    (∃ to_, readNatField? prog.tags m strmPtr "z_stream_s" "total_out" = some to_) ∧
    sb ∉ dw.ownedList ∧
    readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
    (availOut = 0 ∨ (Writable m nextOut availOut ∧
      DisjointFrom nextOut (fun b => b ∈ dw.ownedList) ∧
      ∀ ob ooff, nextOut = .ptr ob ooff → ob ≠ sb ∨
        ooff.toInt.toNat + availOut ≤ soff.toInt.toNat ∨
        soff.toInt.toNat + zStreamSchema.size ≤ ooff.toInt.toNat)) ∧
    (∀ bv, readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv →
      8 ≤ bv → readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)

/-- A shared stream/output allocation is unchanged outside the two written slices. -/
def FlushPreservesOutsideTwoRanges (m m' : Mem) (b : BlockId)
    (soff ooff : Int64) (outLen : Nat) : Prop :=
  PreservesBlockMeta m m' b ∧ ∀ blk, m.blocks b = some blk →
    ∃ blk', m'.blocks b = some blk' ∧ ∀ i : Nat,
      ((i : Int) < soff.toInt ∨ soff.toInt + 112 ≤ (i : Int)) →
      ((i : Int) < ooff.toInt ∨ ooff.toInt + outLen ≤ (i : Int)) → blk'.bytes i = blk.bytes i

/-- `FlushPendingPost` over `DeflateStateInvLazy` (pre- and post-state). -/
def FlushPendingPostLazyBase (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr sb soff dw nextOut nextOut' availOut availOut' pend pend' bv bv',
    args = [strmPtr] ∧ strmPtr = .ptr sb soff ∧
    DeflateStateInvLazy prog.tags gEnv m strmPtr dw ∧
    DeflateStateInvLazy prog.tags gEnv m' strmPtr dw ∧
    (StreamAccumulatorsInit prog.tags m strmPtr → StreamAccumulatorsInit prog.tags m' strmPtr) ∧
    (∀ fld, fld ∈ (["next_in", "avail_in", "total_in", "data_type", "msg"] : List String) →
      readField? prog.tags m' strmPtr "z_stream_s" fld =
        readField? prog.tags m strmPtr "z_stream_s" fld) ∧
    (∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
    readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
    readField? prog.tags m' strmPtr "z_stream_s" "next_out" = some nextOut' ∧
    readNatField? prog.tags m' strmPtr "z_stream_s" "avail_out" = some availOut' ∧
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending" = some pend' ∧
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧
    readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv' ∧
    bv' = (if bv = 16 then 0 else if 8 ≤ bv then bv - 8 else bv) ∧
    (bv < 8 →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "bi_buf" =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_buf") ∧
    let pendAfterBits := pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)
    let len := min pendAfterBits availOut
    availOut' = availOut - len ∧ pend' = pendAfterBits - len ∧
    (pend' = 0 →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "pending_out" =
        some (.ptr dw.pbufBid 0)) ∧
    (len = 0 → nextOut' = nextOut) ∧
    (len > 0 → ∃ ob ooff, nextOut = .ptr ob ooff ∧
      nextOut' = .ptr ob (Int64.ofInt (ooff.toInt + len)) ∧
      Readable m' nextOut len ∧
      (sb ≠ ob → PreservesOutsideRange m m' ob ooff availOut) ∧
      (availOut' = 0 ∨ Writable m' nextOut' availOut')) ∧
    ((len = 0 ∨ PtrBlock nextOut ≠ some sb) → PreservesOutsideRange m m' sb soff 112) ∧
    (∀ ob ooff, nextOut = .ptr ob ooff → len > 0 → sb = ob →
      FlushPreservesOutsideTwoRanges m m' sb soff ooff availOut) ∧
    FramePreserved m m' (fun b =>
      b = sb ∨ b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid) ∨
        (len > 0 ∧ PtrBlock nextOut = some b)) ∧
    StackPostPreserved m m' (fun b => b = sb ∨ (len > 0 ∧ PtrBlock nextOut = some b)) ∧
    NoHeapLeak m m' (fun _ => False)

/-- `FrozenFlushPendingPost` over `DeflateStateInvLazy`. -/
def FlushPendingPostLazyC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FlushPendingPostLazyBase prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ sb soff dw nextOut availOut pend bv mr mb,
    args = [.ptr sb soff] ∧ DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nextOut ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some availOut ∧
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "bi_valid" = some bv ∧
    LocalEffect m m' os os' mr mb (fun _ => False) (fun _ => False) ∧
    let pendAfterBits := pend + (if bv = 16 then 2 else if 8 ≤ bv then 1 else 0)
    (∀ b, (TouchesBlock mr b ∨ mb b) →
      b = sb ∨ b = dw.stBid ∨ (8 ≤ bv ∧ b = dw.pbufBid) ∨
        (min pendAfterBits availOut > 0 ∧ PtrBlock nextOut = some b)) ∧
    (ErrnoReadable m os → ErrnoReadable m' os')

/-- Relaxed post: the Lazy content, and the full frozen post whenever the frozen pre held. -/
def FlushPendingPostLazy(prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FlushPendingPostLazyC prog gEnv m0 os0 m os args ret m' os' ∧
  (FlushPendingPre prog gEnv m0 os0 m os args → FrozenFlushPendingPost prog gEnv m0 os0 m os args ret m' os')

/-! ### `TrStoredBlock` -/

/-- `TrStoredBlockPre` over `DeflateStateInvLazy`. -/
def TrStoredBlockPreLazy (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sPtr bufPtr storedLen last strmPtr sb soff dw pend bv pbsz,
    args = [sPtr, bufPtr, .int .u64 storedLen, .int .i32 last] ∧
    (last.toInt = 0 ∨ last.toInt = 1) ∧
    sPtr = .ptr dw.stBid 0 ∧ strmPtr = .ptr sb soff ∧
    DeflateStateInvLazy prog.tags gEnv m strmPtr dw ∧
    sb ∉ dw.ownedList ∧
    readField? prog.tags m sPtr "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
    readNatField? prog.tags m sPtr "internal_state" "sym_next" = some 0 ∧
    readNatField? prog.tags m sPtr "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m sPtr "internal_state" "bi_valid" = some bv ∧
    readNatField? prog.tags m sPtr "internal_state" "pending_buf_size" = some pbsz ∧
    pend + (bv + 10) / 8 + 4 + storedLen.toNat ≤ pbsz ∧
    (storedLen.toNat = 0 ∨
      (Readable m bufPtr storedLen.toNat ∧
        DisjointFrom bufPtr (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = sb)))

/-- `TrStoredBlockPost` over `DeflateStateInvLazy` (pre- and post-state). -/
def TrStoredBlockPostLazyBase (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sPtr bufPtr storedLen last strmPtr dw pend bv pend',
    args = [sPtr, bufPtr, .int .u64 storedLen, .int .i32 last] ∧
    sPtr = .ptr dw.stBid 0 ∧
    DeflateStateInvLazy prog.tags gEnv m strmPtr dw ∧
    DeflateStateInvLazy prog.tags gEnv m' strmPtr dw ∧
    readNatField? prog.tags m sPtr "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m sPtr "internal_state" "bi_valid" = some bv ∧
    readNatField? prog.tags m' sPtr "internal_state" "pending" = some pend' ∧
    pend' = pend + (bv + 10) / 8 + 4 + storedLen.toNat ∧
    readIntField? prog.tags m' sPtr "internal_state" "bi_valid" = some 0 ∧
    4 + storedLen.toNat ≤ pend' ∧
    (∀ fld, fld ∉ (["bi_buf", "bi_valid", "bi_used", "pending"] : List String) →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    FramePreserved m m' (fun b => b = dw.stBid ∨ b = dw.pbufBid) ∧
    StackPostPreserved m m' (fun _ => False) ∧
    NoHeapLeak m m' (fun _ => False)

/-- `FrozenTrStoredBlockPost` over `DeflateStateInvLazy`. -/
def TrStoredBlockPostLazyC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  TrStoredBlockPostLazyBase prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ dw : DeflateWitness, args.head? = some (.ptr dw.stBid 0) ∧
    LocalEffect m m' os os' [] (fun b => b = dw.stBid ∨ b = dw.pbufBid) (fun _ => False) (fun _ => False)

/-- Relaxed post: the Lazy content, and the full frozen post whenever the frozen pre held. -/
def TrStoredBlockPostLazy (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  TrStoredBlockPostLazyC prog gEnv m0 os0 m os args ret m' os' ∧
  (TrStoredBlockPre prog gEnv m0 os0 m os args → FrozenTrStoredBlockPost prog gEnv m0 os0 m os args ret m' os')

/-! ### `TrFlushBlock` -/

/-- `TrFlushBlockPre` over `DeflateStateInvLazy`. -/
def TrFlushBlockPreLazy (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sPtr bufPtr storedLen last strmPtr sb soff dw lvl pend bv pbsz,
    args = [sPtr, bufPtr, .int .u64 storedLen, .int .i32 last] ∧
    (last.toInt = 0 ∨ last.toInt = 1) ∧
    sPtr = .ptr dw.stBid 0 ∧ strmPtr = .ptr sb soff ∧
    DeflateStateInvLazy prog.tags gEnv m strmPtr dw ∧
    TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
    (∃ status, readIntField? prog.tags m sPtr "internal_state" "status" = some status ∧ 113 ≤ status) ∧
    readIntField? prog.tags m sPtr "internal_state" "level" = some lvl ∧
    (lvl ≤ 0 ∨ ∃ dt, readIntField? prog.tags m strmPtr "z_stream_s" "data_type" = some dt) ∧
    sb ∉ dw.ownedList ∧
    readField? prog.tags m sPtr "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
    readNatField? prog.tags m sPtr "internal_state" "pending" = some pend ∧
    readNatField? prog.tags m sPtr "internal_state" "bi_valid" = some bv ∧
    readNatField? prog.tags m sPtr "internal_state" "pending_buf_size" = some pbsz ∧
    storedLen.toNat + 4 < 2 ^ 64 ∧
    (lvl ≤ 0 →
      readNatField? prog.tags m sPtr "internal_state" "matches" = some 0 ∧
      (∃ bb bo, bufPtr = .ptr bb bo) ∧
      pend + (bv + 10) / 8 + 4 + storedLen.toNat ≤ pbsz) ∧
    (0 < lvl → pend = 0) ∧
    (storedLen.toNat = 0 ∨ bufPtr = .null ∨
      (Readable m bufPtr storedLen.toNat ∧
        DisjointFrom bufPtr (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = sb)))

/-- `TrFlushBlockPost` over `DeflateStateInvLazy` (pre- and post-state). -/
def TrFlushBlockPostLazyBase (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  ret = .void ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ sPtr bufPtr storedLen last strmPtr sb soff dw,
    args = [sPtr, bufPtr, .int .u64 storedLen, .int .i32 last] ∧
    sPtr = .ptr dw.stBid 0 ∧ strmPtr = .ptr sb soff ∧
    DeflateStateInvLazy prog.tags gEnv m strmPtr dw ∧
    DeflateStateInvLazy prog.tags gEnv m' strmPtr dw ∧
    (StreamAccumulatorsInit prog.tags m strmPtr → StreamAccumulatorsInit prog.tags m' strmPtr) ∧
    readNatField? prog.tags m' sPtr "internal_state" "sym_next" = some 0 ∧
    (∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
        "last_flush", "w_size", "w_bits", "w_mask", "window", "window_size", "strstart",
        "block_start", "lookahead", "match_available", "match_length", "prev_length",
        "match_start", "prev_match", "insert", "slid", "high_water", "pending_out",
        "pending_buf", "pending_buf_size", "sym_buf", "lit_bufsize", "sym_end",
        "strm", "head", "prev", "ins_h", "hash_size", "hash_bits", "hash_mask", "hash_shift"] : List String) →
      readField? prog.tags m' sPtr "internal_state" fld =
        readField? prog.tags m sPtr "internal_state" fld) ∧
    (∀ fld, fld ∈ (["next_in", "avail_in", "total_in", "next_out", "avail_out",
        "total_out", "adler", "msg"] : List String) →
      readField? prog.tags m' strmPtr "z_stream_s" fld =
        readField? prog.tags m strmPtr "z_stream_s" fld) ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    FramePreserved m m' (fun b => b = sb ∨ b = dw.stBid ∨ b = dw.pbufBid) ∧
    StackPostPreserved m m' (fun b => b = sb) ∧
    NoHeapLeak m m' (fun _ => False)

/-- `FrozenTrFlushBlockPost` over `DeflateStateInvLazy`. -/
def TrFlushBlockPostLazyC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  TrFlushBlockPostLazyBase prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ dw : DeflateWitness, ∃ sb soff, args.head? = some (.ptr dw.stBid 0) ∧
    readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    LocalEffect m m' os os' [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b = dw.stBid ∨ b = dw.pbufBid) (fun _ => False) (fun _ => False)

/-- Relaxed post: the Lazy content, and the full frozen post whenever the frozen pre held. -/
def TrFlushBlockPostLazy (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  TrFlushBlockPostLazyC prog gEnv m0 os0 m os args ret m' os' ∧
  (TrFlushBlockPre prog gEnv m0 os0 m os args → FrozenTrFlushBlockPost prog gEnv m0 os0 m os args ret m' os')

/-! ## Errno readability across the relaxed calls (footprint helpers) -/

/-- A heap block is not the (global) `errno` block. -/
theorem errno_ne_heapLz {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hk : blk.kind = .heap) : b ≠ os.errnoBlk := by
  intro he; subst he
  obtain ⟨eblk, heb, _, _, _, hek⟩ := hlib.2.2.errnoValid
  rw [hb] at heb; cases heb; rw [hk] at hek; cases hek

/-- A `z_stream` cell is not the 4-byte `errno` block. -/
theorem errno_ne_zstreamLz {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    {b : BlockId} {off : Int64} (htc : TypedCell prog.tags m (.ptr b off) (.structTy "z_stream_s")) :
    b ≠ os.errnoBlk := by
  obtain ⟨_, _, blk, hp, hb, _, hin, _⟩ := htc
  cases hp
  have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init h).sizeEq
  rw [hsz] at hin
  intro he; subst he
  obtain ⟨eblk, heb, hesz, _⟩ := hlib.2.2.errnoValid
  rw [hb] at heb; cases heb
  have := inBounds_iff.mp hin; omega

/-- `ErrnoReadable` across a `FramePreserved` step whose allowed set misses the `errno` block. -/
theorem ErrnoReadable.of_framePreservedLz {m m' : Mem} {os : OSState} {S : BlockId → Prop}
    (h : ErrnoReadable m os) (hfp : FramePreserved m m' S) (hS : ¬ S os.errnoBlk) :
    ErrnoReadable m' os := by
  have hs : (m.blocks os.errnoBlk).isSome = true := by obtain ⟨b, hb, _⟩ := h; rw [hb]; rfl
  exact h.congr (hfp.1 _ hs hS)

/-! ## Domination: a relaxed contract that also yields the frozen post -/

/-- From a relaxed contract `cL : f PL QL`, the frozen contract `cF : f PF QF` (used only for its
`pre_mono` / `post_drop` fields) and a pointwise implication `QL ∧ PF → QF`, build the relaxed
contract with post `QL ∧ (PF → QF)`. (A purely generic `QL ∧ (PF → QF)` from two `CallSpec`s is not
derivable: `CallSpec.sound` is continuation-passing over a fixed continuation, so the two soundness
proofs cannot be paired without a determinism / continuation-frame property of the semantics.) -/
noncomputable def FrozenCallSpec.dominate {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {fn : FnDef} {PL PF : Mem → OSState → List Val → Prop}
    {QL QF : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (cL : FrozenCallSpec prog cfg ext fn PL QL) (cF : FrozenCallSpec prog cfg ext fn PF QF)
    (himp : ∀ m os args rv m' os', PL m os args → QL m os args rv m' os' → PF m os args →
      QF m os args rv m' os') :
    FrozenCallSpec prog cfg ext fn PL
      (fun m os args rv m' os' => QL m os args rv m' os' ∧ (PF m os args → QF m os args rv m' os')) :=
  { spec := {
      sym := cL.spec.sym, paramTys := cL.spec.paramTys, retTy := cL.spec.retTy,
      variadic := cL.spec.variadic, pre := PL,
      post := fun m os args rv m' os' => QL m os args rv m' os' ∧ (PF m os args → QF m os args rv m' os'),
      pre_mono := fun bs h1 h2 h3 h4 h5 hpre => by
        rw [← cL.pre_eq]; exact cL.spec.pre_mono bs h1 h2 h3 h4 h5 (by rw [cL.pre_eq]; exact hpre),
      post_stack := fun bs h1 h2 h3 h4 h5 hpre hpo =>
        cL.spec.post_stack bs h1 h2 h3 h4 h5 (by rw [cL.pre_eq]; exact hpre) (by rw [cL.post_eq]; exact hpo.1),
      post_drop := fun {m_clean m _m_after os _os' args _rv} bs h1 h2 h3 h4 h5 hpre hpo => by
        refine ⟨?_, fun hF => ?_⟩
        · rw [← cL.post_eq]
          exact cL.spec.post_drop bs h1 h2 h3 h4 h5 (by rw [cL.pre_eq]; exact hpre) (by rw [cL.post_eq]; exact hpo.1)
        · have hFm : PF m os args := by
            rw [← cF.pre_eq]; exact cF.spec.pre_mono bs h1 h2 h3 h4 h5 (by rw [cF.pre_eq]; exact hF)
          have hLm : PL m os args := by
            rw [← cL.pre_eq]; exact cL.spec.pre_mono bs h1 h2 h3 h4 h5 (by rw [cL.pre_eq]; exact hpre)
          rw [← cF.post_eq]
          exact cF.spec.post_drop bs h1 h2 h3 h4 h5 (by rw [cF.pre_eq]; exact hF)
            (by rw [cF.post_eq]; exact himp _ _ _ _ _ _ hLm hpo.1 hFm),
      sound := fun hd hs hp hco hpre hcont => cL.spec.sound hd hs hp hco (by rw [cL.pre_eq]; exact hpre)
        fun rv m' os' hpo => hcont rv m' os' (by
          rw [cL.post_eq] at hpo
          exact ⟨hpo, fun hF => himp _ _ _ _ _ _ hpre hpo hF⟩),
      sound_safe := fun hd hs hp hco hpre hcont => cL.spec.sound_safe hd hs hp hco (by rw [cL.pre_eq]; exact hpre)
        fun rv m' os' hpo => hcont rv m' os' (by
          rw [cL.post_eq] at hpo
          exact ⟨hpo, fun hF => himp _ _ _ _ _ _ hpre hpo hF⟩) },
    sym_eq := cL.sym_eq, paramTys_eq := cL.paramTys_eq, retTy_eq := cL.retTy_eq,
    variadic_eq := cL.variadic_eq, pre_eq := rfl, post_eq := rfl }

end Zlib.Proof
