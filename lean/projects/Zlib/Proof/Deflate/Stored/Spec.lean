import Zlib.Proof.Deflate.Reset.Flush

/-!
# `deflate_stored` (level 0): corrected precondition, framing, callee environment, annotation,
and packaging (`Zlib.Proof.DeflateStoredSpec`)

Segment 1 of the `deflate_stored` proof (`Zlib/Code/deflate.c.lean:1156-1283`).

## Frozen-predicate discrepancies (level-0 parts of the frozen specs)

Numbering continues the block-function list `M1`-`M7` / `T1` of `DeflateBlocksSpec` as `S1, S2, ...`.

* **(S1) `last_flush = -2` at entry makes `FrozenDeflateBlockPost` false** (the level-0 instance of
  `M2`). `DeflateStoredPre` = `DeflateBlockPre ∧ level = 0` does not record that `deflate()` executed
  `s->last_flush = flush` (`Zlib/Code/deflate.c.lean:745`) before dispatching. With `last_flush = -2`,
  `DeflateIdleLookExtra` (inside `DeflateStateInv`) forces `block_start = strstart`. Counterexample to the
  frozen field: a freshly reset stream (`last_flush = -2`, `strstart = block_start = 0`), `flush = Z_NO_FLUSH`,
  `avail_in = 10`, `avail_out = 1000`. The first loop breaks (`len = 10 < min_block`, `flush == Z_NO_FLUSH`),
  `used = 0`, the fill section reads 10 bytes into the window (`strstart = 10`, `block_start = 0`), no
  block is emitted (`left = 10 < min_block`), and `need_more` is returned with
  `block_start ≠ strstart ∧ last_flush = -2`. So `DeflateStateInv m'` (required by `DeflateBlockPost`) fails.
  Needed: `last_flush ≠ -2`.
* **(S2) `sym_next = 0` is not known at level 0.** `TrStoredBlockPre` (called at lines 1182 and 1275)
  requires `sym_next = 0`, and `DeflateBlockPost` requires `sym_next' = 0` when `r ∈ {block_done,
  finish_done}`. `deflate_stored` never writes `sym_next`, and neither `DeflateBlockPre` nor `DeflateStateInv`
  relates `level = 0` to `sym_next = 0` (`DeflateStateInvCore` only has `symNext ≤ symEnd`). A state with
  `level = 0`, `sym_next = 3` (consistent `DeflateSymTreeInv`) satisfies `DeflateStoredPre`; with
  `flush = Z_FINISH` and all input copied in the first loop, the function returns `finish_done` with
  `sym_next' = 3`, so the frozen post is false (and the `_tr_stored_block` call is outside its spec).
  True in zlib (`_tr_init`/`_tr_flush_block` reset it, and `deflateParams` flushes with `Z_BLOCK` before a
  level change). Needed: `sym_next = 0` at entry (or `level = 0 → sym_next = 0` in `DeflateStateInv`).

Clauses that are true but need non-local reasoning (not mismatches, recorded for the later segments):
`r = finish_started → avail_out' = 0` and `r = need_more → avail_out' = 0 ∨ (avail_in' = 0 ∧ flush = 0)`
follow from the first-loop exit reason (`avail_out < have`, or `have_out < min_block ∧ ¬all`) together with
"`used > 0` ⇒ `block_start = strstart` at every loop head" and "after the fill section,
`avail_in > 0 ⇒ strstart - block_start ≥ w_size ≥ min_block`".

* **(S3) `total_out` is not known readable after `flush_pending`.** `FlushPendingPost` reports the
  `z_stream` accumulators only under `StreamAccumulatorsInit` (which needs `data_type`); at level 0
  `DeflateBlockPre` does not give `data_type` (its disjunct `level ≤ 0 ∨ data_type` takes the first
  branch). `flush_pending` updates `total_out`, and `deflate_stored` then executes
  `s->strm->total_out += left` / `+= len`, which reads `total_out`: its readability is not derivable from
  the frozen callee post. Re-checked (round 4): `TypedCell … "z_stream_s"` only gives bounds/alignment/`rw`,
  not initialized bytes; `FlushPendingPost`'s unchanged-field list is `next_in, avail_in, total_in,
  data_type, msg` (it writes `total_out`), and its only `total_out` clause is the
  `StreamAccumulatorsInit m → StreamAccumulatorsInit m'` implication, whose premise needs `data_type`, which
  `DeflateStoredPre` provides only in its `level > 0` disjunct. So the fact is not derivable.
  Preferred fix (callee side): `FlushPendingPost` (`Zlib/Proof/FrozenSpecs.lean`, after the
  `StreamAccumulatorsInit` implication) should add `∃ to', readNatField? m' strmPtr "z_stream_s" "total_out" =
  some to'`; `FlushPendingPre` already requires `total_out` readable and `flush_pending` itself performs
  `total_out += len`. Alternative (caller side): drop the `level ≤ 0 ∨` escape in `DeflateStoredPre`'s
  `data_type` clause; every internal caller (`deflate` via `deflateResetKeep`, which sets
  `strm->data_type = Z_UNKNOWN`) establishes it. Locally carried as `DsAccOk`.

Local corrections: `DsAccOk` (S3), `DeflateStoredPre2 = DeflateStoredPre ∧ DsAccOk`. After the
consolidated spec pass, S1 and S2 are provided by the frozen `DeflateBlockPre` (`last_flush ≠ -2` and
`DeflateRestSlack` I3); `ds_extra_of_pre` derives `DeflateStoredExtra` from `DeflateStoredPre`.
Callees: `_tr_stored_block` via `TreesCore.trStoredBlockSpec'` (frozen `TrStoredBlockPre`), `flush_pending`
via `flushPendingSpec` (`FlushPendingPre2`; `bi_valid = 0` after `_tr_stored_block` discharges the extra
clause), `read_buf` via `readBufSpec` (frozen), `memcpy` via `memcpySpec`.

## First loop: invariant and measure
`storedLoopInv`: registers other than `len/left/have/all/last` are unchanged, `last = 0`, and
`StoredLoopState` relates the loop-entry memory `mE` to the current one (`DeflateStateInv`, the level-0
extras, `pending = 0`, `strstart` and all non-window fields unchanged, `next_in`/`next_out` advanced
in their blocks by exactly the consumed/produced amounts with the produced bytes readable,
`used > 0 → block_start = strstart`, the first component of `deflateEmitTuple` non-increasing, and the frame / stack / heap / `LocalEffect` footprint facts).
Measure `storedLoopMeas = avail_out`: every iteration that reaches `while (last == 0)` with `last = 0`
emitted a stored-block header of `(bi_valid + 42) >> 3 ≥ 5` bytes, all flushed (`avail_out ≥ have`).
`StoredStrict` (strict decrease of that tuple component once output was produced) is carried separately: it
holds at loop heads and `break`s but not after a final `last = 1` iteration emitting an empty block.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore (stackSlotExt_deflateStateInv stackSlotExt_deflateStateInv_back
  stackSlotExt_drop_deflateStateInv deflateStateInv_congr_all FramePreserved.dropBlks_step)

/-! ## 1. Corrected predicates -/

/-- (S1) + (S2): level-0 entry facts missing from `DeflateStoredPre`. -/
def DeflateStoredExtra (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  (∃ lf, readIntField? tags m (.ptr stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) ∧
  readNatField? tags m (.ptr stBid 0) "internal_state" "sym_next" = some 0 ∧
  (∃ bv, readNatField? tags m (.ptr stBid 0) "internal_state" "bi_valid" = some bv ∧ bv < 8)

theorem DeflateStoredExtra.congr_block {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId}
    (h : m2.blocks stBid = m1.blocks stBid) (hx : DeflateStoredExtra tags m1 stBid) :
    DeflateStoredExtra tags m2 stBid := by
  simp only [DeflateStoredExtra, readNatField?_congr_block tags h, readIntField?_congr_block tags h]
  exact hx

/-- Entry facts that later rest points read back from the entry: `match_available = 0` (level 0: the invariant's
`match_available = 1 → 4 ≤ level`), `prev_length < 3` (I8) and the `last_flush` range (I10). `deflate_stored`
writes none of the three fields. -/
def DsRestX (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  (∀ ma pl lf, readIntField? tags m (.ptr stBid 0) "internal_state" "match_available" = some ma →
    readNatField? tags m (.ptr stBid 0) "internal_state" "prev_length" = some pl →
    readIntField? tags m (.ptr stBid 0) "internal_state" "last_flush" = some lf →
    ma = 0 ∧ pl < 3 ∧ -2 ≤ lf ∧ lf ≤ 5) ∧
  (∀ st, readIntField? tags m (.ptr stBid 0) "internal_state" "status" = some st → 113 ≤ st ∧ st ≠ 666)

theorem DsRestX.of_fields {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId}
    (hf : ∀ fld, fld ∈ (["match_available", "prev_length", "last_flush", "status"] : List String) →
      readField? tags m2 (.ptr stBid 0) "internal_state" fld = readField? tags m1 (.ptr stBid 0) "internal_state" fld)
    (h : DsRestX tags m1 stBid) : DsRestX tags m2 stBid := by
  refine ⟨fun ma pl lf h1 h2 h3 => ?_, fun st h1 => ?_⟩
  · unfold readIntField? at h1 h3; unfold readNatField? at h2
    rw [hf "match_available" (by simp)] at h1; rw [hf "prev_length" (by simp)] at h2
    rw [hf "last_flush" (by simp)] at h3
    exact h.1 ma pl lf h1 h2 h3
  · unfold readIntField? at h1
    rw [hf "status" (by simp)] at h1
    exact h.2 st h1

/-- (S3) the `z_stream` accumulators (`total_in`, `total_out`, `adler`, `data_type`) are initialized. -/
def DsAccOk (tags : TypeEnv) (m : Mem) (stBid : BlockId) : Prop :=
  ∀ sb soff, readField? tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
    StreamAccumulatorsInit tags m (.ptr sb soff)

/-- The block precondition the proof uses: the frozen `DeflateBlockPre` with the output clause split into
`(availOut = 0 ∨ Writable …) ∧ (availOut = 0 ∨ DisjointFrom …)`, without the `StreamAccumulatorsInit` conjunct
(carried by `DeflateStoredPre2`'s `DsAccOk`), and with `status ≠ FINISH_STATE` (`DsNotFinish`). -/
def DsBlockPreW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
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
    (∀ st, readIntField? prog.tags m sPtr "internal_state" "status" = some st → st ≠ 666) ∧
    (availOut = 0 ∨ Writable m nextOut availOut) ∧
    (availOut = 0 ∨ DisjointFrom nextOut (fun b => b ∈ dw.ownedList ∨ b = sb)) ∧
    (availIn = 0 ∨ (Readable m nextIn availIn ∧
      DisjointFrom nextIn (fun b => b ∈ dw.ownedList ∨ b = sb) ∧
      SeparatedSlices nextIn availIn nextOut availOut)) ∧
    DeflateRestSlack prog.tags m dw ∧
    (∃ lf, readIntField? prog.tags m sPtr "internal_state" "last_flush" = some lf ∧ lf ≠ -2)

/-- `DeflateStoredPre` over `DsBlockPreW`. -/
def DsStoredPreW (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  DsBlockPreW prog gEnv m0 os0 m os args ∧
  ∃ sPtr flush, args = [sPtr, .int .i32 flush] ∧
    readIntField? prog.tags m sPtr "internal_state" "level" = some 0

/-- The one fact `deflate_stored`'s contract adds to the frozen `DeflateStoredPre`: the state is not
`FINISH_STATE` (666). Needed for I11 of the exit `DeflateRestSlack` and for block-post clause 22. -/
def DsNotFinish (prog : Prog) (m : Mem) (args : List Val) : Prop :=
  ∀ stBid, args.head? = some (.ptr stBid 0) →
    ∀ st, readIntField? prog.tags m (.ptr stBid 0) "internal_state" "status" = some st → st ≠ 666

/-- The `errno` block is not an owned (heap) block of the deflate state. -/
theorem ds_errno_ne_owned {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {strm : Val} {dw : DeflateWitness} (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hinv : DeflateStateInv prog.tags gEnv m strm dw) {b : BlockId} (hb : b ∈ dw.ownedList) :
    b ≠ os.errnoBlk := by
  intro he
  subst he
  obtain ⟨blk, h1, hk, _⟩ := hinv.owned_heap _ hb
  obtain ⟨e, h2, _, _, _, hk2⟩ := hlib.2.2.errnoValid
  rw [h1] at h2; cases h2; rw [hk] at hk2; cases hk2

/-- The `z_stream` cell (112 bytes) is not the 4-byte `errno` block. -/
theorem ds_errno_ne_sb {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (htc : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s")) : sb ≠ os.errnoBlk := by
  intro he
  subst he
  obtain ⟨_, _, blk, hp, hb, _, hin, _⟩ := htc
  cases hp
  have hsz : sizeofTy prog.tags (.structTy "z_stream_s") = 112 := (zStreamLayoutOK_of_init hlib.1).sizeEq
  rw [hsz] at hin
  obtain ⟨e, h2, hs4, _⟩ := hlib.2.2.errnoValid
  rw [hb] at h2; cases h2
  have := inBounds_iff.mp hin
  omega

/-- `ErrnoReadable` across a step that leaves the errno block unchanged. -/
theorem ds_errno_congr {mE m m' : Mem} {os : OSState} (h : ErrnoReadable mE os → ErrnoReadable m os)
    (heq : (m.blocks os.errnoBlk).isSome = true → m'.blocks os.errnoBlk = m.blocks os.errnoBlk) :
    ErrnoReadable mE os → ErrnoReadable m' os := fun h0 => by
  have h1 := h h0
  exact ErrnoReadable.congr h1 (heq (by obtain ⟨blk, hb, _⟩ := h1; rw [hb]; rfl))

theorem ds_preW_of_frozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {args : List Val} (hp : DeflateStoredPre prog gEnv m0 os0 m os args) :
    DsStoredPreW prog gEnv m0 os0 m os args := by
  rcases hp with ⟨⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, a1, a2, a3, a4, a5, a6, a7,
    ⟨st0, hst0, h113, h666⟩, a9, a10, a11,
    a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, hout, a25, a26, a27, _⟩, h2⟩
  refine ⟨⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, a1, a2, a3, a4, a5, a6, a7, ⟨st0, hst0, h113⟩,
    a9, a10, a11,
    a12, a13, a14, a15, a16, a17, a18, a19, a20, a21,
    fun st hst => by rw [hst0] at hst; cases hst; exact h666,
    hout.imp id (fun h => h.1), hout.imp id (fun h => h.2), a25, a26, a27⟩, h2⟩

theorem ds_acc_of_frozen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {args : List Val} (hp : DeflateStoredPre prog gEnv m0 os0 m os args) :
    ∃ stBid flush, args = [.ptr stBid 0, .int .i32 flush] ∧ DsAccOk prog.tags m stBid := by
  rcases hp with ⟨⟨_, sPtr, flush, strmPtr, sb, soff, dw, _, _, _, _, hargs, hsp, hstrm, _, _, _, hinv, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hacc⟩, _⟩
  subst hsp hstrm
  refine ⟨dw.stBid, flush, hargs, fun sb' soff' hs => ?_⟩
  have e := hs.symm.trans hinv.1.2.2.2.2.2.2.2.1
  cases e
  exact hacc

/-- With the consolidated `DeflateBlockPre` (last conjuncts `DeflateRestSlack` and `last_flush ≠ -2`),
the S1/S2 facts follow from the frozen precondition. -/
theorem ds_extra_of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hp : DsStoredPreW prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush]) :
    DeflateStoredExtra prog.tags m stBid := by
  obtain ⟨⟨_, sPtr, fl, strmPtr, sb, soff, dw, _, _, _, _, hargs, hsp, hstrm, _, _, _, hinv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslk0, lf, hlf, hne⟩,
    sP2, fl2, hargs2, hlvl⟩ := hp
  subst hsp
  have e : dw.stBid = stBid := by
    have := (List.cons.inj hargs).1
    simp only [Val.ptr.injEq, and_true] at this
    exact this.symm
  subst e
  have e2 : sP2 = .ptr dw.stBid 0 := ((List.cons.inj hargs2).1).symm
  subst e2
  refine ⟨⟨lf, hlf, hne⟩, ?_⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, sn, se, _, _, _, _, bv, _, _, _, _, _, _, _, _, r7, r8, _, _, _, _, r13, _⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩
  rcases hpos with ⟨bsS, mlS, _, maS, ssS, _, _, plS, _, _, _, _, _, _, _, _, q1, q2, _, q4, q5, _, _, q8, _⟩
  obtain ⟨stS, rst, _⟩ := hinv.1.2.2.2.2.2.2.2.2.1
  have hsl := hslk0 sn se ssS bsS 0 bv maS plS mlS stS lf r7 r8 q5 q1 hlvl r13 q4 q8 q2 rst hlf
  have hbv8 := hsl.2.2.2.1
  have h0 := hsl.2.2.1 rfl
  subst h0
  have hbvnn : 0 ≤ bv := by
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, bv', _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, r13', _, _, _, _, _, _, _, k7, _⟩
    rw [Option.some.inj (r13.symm.trans r13')]; exact k7
  exact ⟨r7, bv.toNat, readNatField?_of_readIntField?_nonneg r13 hbvnn, by omega⟩

/-- Corrected precondition of `deflate_stored`. -/
def DeflateStoredPre2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  DsStoredPreW prog gEnv m0 os0 m os args ∧
  ∃ stBid flush, args = [.ptr stBid 0, .int .i32 flush] ∧ DsAccOk prog.tags m stBid

/-! ## 2. Arithmetic facts -/

theorem ds_restX_of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hp : DsStoredPreW prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush]) :
    DsRestX prog.tags m stBid := by
  obtain ⟨⟨_, sPtr, fl, strmPtr, sb, soff, dw, _, _, _, _, hargs, hsp, hstrm, _, _, _, hinv, ⟨st0, hst0, h113⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, hnf, _, _, _, hslk0, lf, hlf, hne⟩,
    sP2, fl2, hargs2, hlvl⟩ := hp
  subst hsp
  have e : dw.stBid = stBid := by
    have := (List.cons.inj hargs).1
    simp only [Val.ptr.injEq, and_true] at this
    exact this.symm
  subst e
  have e2 : sP2 = .ptr dw.stBid 0 := ((List.cons.inj hargs2).1).symm
  subst e2
  refine ⟨fun ma pl lf' h1 h2 h3 => ?_, fun st h1 => ?_⟩
  rotate_left
  · have e : st = st0 := Option.some.inj (h1.symm.trans hst0)
    subst e
    exact ⟨h113, hnf _ hst0⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, sn, se, _, _, _, _, bv, _, _, _, _, _, _, _, _, r7, r8, _, _, _, _, r13, _⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩
  rcases hpos with ⟨bsS, mlS, _, maS, ssS, _, lkS, plS, _, _, _, _, insS, _, _, _, q1, q2, _, q4, q5, _, q7, q8, _, _, _, _,
    q13, _, _, _, _, _, _, _, _, c7, _⟩
  obtain ⟨stS, rst, _⟩ := hinv.1.2.2.2.2.2.2.2.2.1
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, sgS, _, _, _, _, _, _, _, rsg, _⟩
  have hsl := hslk0 sn se ssS bsS 0 bv maS plS mlS stS lf r7 r8 q5 q1 hlvl r13 q4 q8 q2 rst hlf
  have hm := (hinv.2.1.2.2 mlS maS lkS 0 sgS lf bsS ssS insS q2 q4 q7 hlvl rsg hlf q1 q5 q13).2.1
  have e1 : ma = maS := Option.some.inj (h1.symm.trans q4)
  have e2 : pl = plS := Option.some.inj (h2.symm.trans q8)
  have e3 : lf' = lf := Option.some.inj (h3.symm.trans hlf)
  rw [e1, e2, e3]
  have hma : maS = 0 := by
    rcases c7 with h | h
    · exact h
    · have := (hm h).1; omega
  exact ⟨hma, hsl.2.2.2.2.2.2.2.1 hma, hsl.2.2.2.2.2.2.2.2.2.1⟩

/-- Resolve an `availOut = 0 ∨ p` clause (C6) once output was produced. -/
theorem ds_or0 {a : Nat} {p : Prop} (h : a = 0 ∨ p) (hp : 0 < a) : p :=
  h.resolve_left (fun e => by omega)

/-- The stored-block header size computed by `deflate_stored` (`(bi_valid + 42) >> 3`) is exactly the
`pending` growth of `_tr_stored_block` with `stored_len = 0` (`(bi_valid + 10) / 8 + 4`). -/
theorem ds_hdr_eq (bv : Nat) : (bv + 42) / 8 = (bv + 10) / 8 + 4 := by omega

theorem ds_hdr_ge5 (bv : Nat) : 5 ≤ (bv + 42) / 8 := by omega

/-- `min_block = MIN(pending_buf_size - 5, w_size)` is `w_size` for every valid state
(`pending_buf_size = 4 * lit_bufsize ≥ 512`, `w_size ≥ 512`) and positive. -/
theorem ds_min_block_pos {pbs wsize : Nat} (hp : 512 ≤ pbs) (hw : 512 ≤ wsize) :
    0 < min (pbs - 5) wsize := by omega

/-- Lengths in the first loop: `len ≤ have`, `len ≤ MAX_STORED`, and the header plus `len` fit `avail_out`. -/
theorem ds_loop_len {aOut hdr left aIn : Nat} (hh : hdr ≤ aOut) :
    let len0 := if left < 65535 ∧ aIn < 65535 - left then left + aIn else 65535
    let len := min len0 (aOut - hdr)
    len ≤ aOut - hdr ∧ hdr + len ≤ aOut ∧ len ≤ left + aIn ∧ len ≤ 65535 := by
  intro len0 len; dsimp only [len0, len]; split <;> omega

/-! ## 3. `FrozenDeflateBlockPost` / `DeflateStoredPre2` framing -/

theorem ds_blockPost_ext {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenDeflateBlockPost prog gEnv m0 os0 m os args rv m1 os') :
    FrozenDeflateBlockPost prog gEnv m0 os0 m os args rv m2 os' := by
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
      hr13, hrB, hr1, h21, h22, h23, hr2, hr23, hr0, htup, hflds, hpres, hfp, hspp, hnhl, hslk⟩, fz⟩
  subst hsp hstrm
  rcases fz with ⟨dw2, sb2, soff2, nO2, aO2, aO2', mr, mb, f1, f2, fI, f3, f4, f5, heff, htouch⟩
  refine ⟨⟨hos, LibGlobalsOk.congr_blocks hblks hlib, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw,
      nI, nI', nO, nO', aI, aI', aO, aO', look', mav', pend', r, hargs, rfl, rfl, hret, hr, hinv,
      deflateStateInv_congr_all hblks hinv', fun h => (hacc h).congr_block (hblks sb),
      by rw [rf]; exact hmsg, r_ni, r_ai, r_no, r_ao,
      by rw [rf]; exact r_ni', by rw [rn]; exact r_ai', by rw [rf]; exact r_no', by rw [rn]; exact r_ao',
      by rw [rn]; exact r_lk', by rw [rn]; exact r_mav', by rw [rn]; exact r_pd', haI, haO, hni_eq,
      fun h => ?_, hno_eq, fun h => ?_, fun h => ?_, fun h => ?_, hr1, h21, fun a b c d => ?_, fun a b c d => ?_,
      hr2, hr23, hr0, fun h1 h2 => ?_,
      fun fld hm => by rw [rf]; exact hflds fld hm,
      PreservesOutsideRange.congr_blocks_right hblks hpres, FramePreserved.congr_blocks_right hblks hfp,
      StackPostPreserved.congr_blocks_right hle hblks hspp, NoHeapLeak.congr_blocks_right hblks hnhl,
      hslk.congr_block (hblks _)⟩,
    dw2, sb2, soff2, nO2, aO2, aO2', mr, mb, f1, f2, fI, f3, f4, by rw [rn]; exact f5,
    heff.post_ext hle hblks, htouch.1, fun h0 => (htouch.2 h0).congr (hblks _)⟩
  · obtain ⟨ib, ioff, e1, e2, e3⟩ := hni_lt h
    exact ⟨ib, ioff, e1, e2, e3.imp id (readable_congr_dr (fun b _ => hblks b))⟩
  · obtain ⟨ob, ooff, e1, e2, e3, e4, e5⟩ := hno_lt h
    exact ⟨ob, ooff, e1, e2, readable_congr_dr (fun b _ => hblks b) e3,
      PreservesOutsideRange.congr_blocks_right hblks e4, e5.imp id (writable_congr_dr (fun b _ => hblks b))⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hr13 h
    refine ⟨e1, by rw [rf]; exact e2, by rw [rn]; exact e3, fun hl => ?_, e5, e6, e7⟩
    rw [ri, rn]; exact e4 (by rw [ri] at hl; exact hl)
  · obtain ⟨e1, e2, e3, e4⟩ := hrB h
    exact ⟨e1, e2, by rw [rn]; exact e3, by rw [ri, rn]; exact e4⟩
  · simp only [te]; exact h22 a b c d
  · simp only [te]; exact h23 a b c d
  · have := htup h1 h2
    simp only [te]
    exact this

theorem deflateStoredPre2_mono {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateStoredPre2 prog gEnv m0 os0 m_clean os args) :
    DeflateStoredPre2 prog gEnv m0 os0 m os args := by
  rcases hp with ⟨⟨⟨hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, hf0, hf5,
      htc, hinv, ⟨st, hst, hst113⟩, ⟨ti, hti⟩, ⟨to_, hto⟩, hlvl_or, hpo, hpend, hsb, hfresh, hm0sb, hsberr,
      r_ni, r_ai, r_no, r_ao, hnf, hwr, hdisj, hin_or, hslk0, ⟨lf, hlf, hne⟩⟩, sP2, fl2, hargs2, hlvl⟩,
      stB3, fl3, hargs3, hacc⟩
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
      fun st h => hnf st (by rw [readIntField?_congr_block _ hst_eq] at h; exact h), hwr.imp id hslot.writable, hdisj, hin_or.imp id (fun ⟨a, b, c⟩ => ⟨hslot.readable a, b, c⟩),
      hslk0.congr_block hst_eq, ⟨lf, by rw [readIntField?_congr_block _ hst_eq]; exact hlf, hne⟩⟩,
    .ptr dw.stBid 0, fl2, hargs2, by rw [readIntField?_congr_block _ hst_eq]; exact hlvl⟩,
    dw.stBid, fl3, hargs3, fun sb' soff' hs => ?_⟩
  rotate_left
  · have hs' := (readField?_congr_block _ hst_eq).symm.trans hs
    have e := hs'.symm.trans hinv.1.2.2.2.2.2.2.2.1
    cases e
    exact (hacc _ _ hs').congr_block hsb_eq
  rcases hlvl_or with ⟨l, hl, hl0⟩ | ⟨dt, hdt⟩
  · exact Or.inl ⟨l, by rw [readIntField?_congr_block _ hst_eq]; exact hl, hl0⟩
  · exact Or.inr ⟨dt, by rw [readIntField?_congr_block _ hsb_eq]; exact hdt⟩

theorem ds_readable_drop_blk {m_after : Mem} {bs : List BlockId} {b : BlockId} {o : Int64} {n : Nat}
    (hnot : b ∉ bs) (h : Readable m_after (.ptr b o) n) : Readable (dropBlks m_after bs) (.ptr b o) n :=
  readable_congr_dr (fun b' hb => by cases hb; exact dropBlks_blocks_not_mem m_after bs hnot) h

theorem ds_writable_drop_blk {m_after : Mem} {bs : List BlockId} {b : BlockId} {o : Int64} {n : Nat}
    (hnot : b ∉ bs) (h : Writable m_after (.ptr b o) n) : Writable (dropBlks m_after bs) (.ptr b o) n :=
  writable_congr_dr (fun b' hb => by cases hb; exact dropBlks_blocks_not_mem m_after bs hnot) h

theorem ds_link {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateStoredPre2 prog gEnv m0 os0 m_clean os args) :
    ∃ sb soff stBid nO aO nI aI, args.head? = some (.ptr stBid 0) ∧
      readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO ∧
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
      readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nI ∧
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aI ∧
      sb ∉ bs ∧ stBid ∉ bs ∧ m.blocks sb = m_clean.blocks sb ∧ m.blocks stBid = m_clean.blocks stBid ∧
      (0 < aO → ∀ b, PtrBlock nO = some b → b ∉ bs) ∧ (0 < aI → ∀ b, PtrBlock nI = some b → b ∉ bs) := by
  rcases hp with ⟨⟨⟨_, sPtr, flush, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, _, _,
      htc, hinv, _, _, _, _, _, _, _, _, _, _, r_ni, r_ai, r_no, r_ao, haO, hwr, _, hin_or, _, _⟩, _⟩, _⟩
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
    rcases hwr with h0 | ⟨ob, ooff, oblk, rfl, hob, _⟩
    · omega
    · intro b hb; cases hb; exact hslot.not_mem_of_some hob
  · intro hpos
    rcases hin_or with h0 | ⟨⟨ib, ioff, iblk, rfl, hib, _⟩, _⟩
    · omega
    · intro b hb; cases hb; exact hslot.not_mem_of_some hib

theorem ds_blockPost_stack {prog : Prog} {gEnv : Env} {m0 m_clean m m' : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateStoredPre2 prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenDeflateBlockPost prog gEnv m0 os0 m os args rv m' os') :
    m.nextBlock ≤ m'.nextBlock ∧
    (∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.kind = .stack → m'.blocks b = some blk) ∧
    (∀ b blk, m.blocks b = some blk → blk.kind = .stack →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.kind = .stack) := by
  obtain ⟨sbL, soffL, stL, nOL, aOL, nIL, aIL, hhd, hstrmL, hnoL, haoL, _, _, hsbL, _, _, _, hnoL_not, _⟩ :=
    ds_link hslot hp
  rcases hpo with ⟨⟨hos, hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO',
      look', mav', pend', r, hargs, hsp, hstrm, hret, hr, hinv, hinv', hacc, hmsg, r_ni, r_ai, r_no, r_ao,
      r_ni', r_ai', r_no', r_ao', r_lk', r_mav', r_pd', haI, haO, hni_eq, hni_lt, hno_eq, hno_lt,
      hr13, _, hr1, _, _, _, hr2, hr23, hr0, htup, hflds, hpres, hfp, hspp, hnhl, _⟩, _⟩
  subst hsp hstrm hargs
  injection hhd with e1; injection e1 with e2; subst e2
  have e3 := hstrmL.symm.trans hinv.1.2.2.2.2.2.2.2.1
  injection e3 with e3; injection e3 with e4 e5; subst e4 e5
  have e6 := Option.some.inj (hnoL.symm.trans r_no); subst e6
  refine ⟨hspp.1, fun b hb blk hblk hk => (hspp.2 b blk hblk hk).1 ?_,
    fun b blk hblk hk => (hspp.2 b blk hblk hk).2⟩
  have e7 : aOL = aO := Option.some.inj (haoL.symm.trans r_ao)
  rintro (rfl | ⟨hlt, hpb⟩)
  · exact hsbL hb
  · exact hnoL_not (by omega) b hpb hb

theorem ds_blockPost_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateStoredPre2 prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenDeflateBlockPost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenDeflateBlockPost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  have hstk := (ds_blockPost_stack hslot hp hpo).2.1
  have hlib_c := hp.1.1.1
  obtain ⟨sbL, soffL, stL, nOL, aOL, nIL, aIL, hhd, hstrmL, hnoL, haoL, hniL, haiL, hsbL, hstL, hsb_c, hst_c,
    hnoL_not, hniL_not⟩ := ds_link hslot hp
  rcases hpo with ⟨⟨hos, hlib, sPtr, flush, strmPtr, sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO',
      look', mav', pend', r, hargs, hsp, hstrm, hret, hr, hinv, hinv', hacc, hmsg, r_ni, r_ai, r_no, r_ao,
      r_ni', r_ai', r_no', r_ao', r_lk', r_mav', r_pd', haI, haO, hni_eq, hni_lt, hno_eq, hno_lt,
      hr13, hrB, hr1, h21, h22, h23, hr2, hr23, hr0, htup, hflds, hpres, hfp, hspp, hnhl, hslk⟩, fz⟩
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
  rcases fz with ⟨dw2, sb2, soff2, nO2, aO2, aO2', mr, mb, f1, f2, fI, f3, f4, f5, heff, htouch⟩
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
    fun h => ?_, fun h => ?_, hr1, h21, fun a b c d => ?_, fun a b c d => ?_, hr2, hr23, hr0, fun h1 h2 => ?_,
    fun fld hm => ?_,
    hslot.drop_preservesOutsideRange hsbL hpres, FramePreserved.dropBlks_step hslot hfp, sppDrop_dr hslot hspp,
    hslot.drop_noHeapLeak hnhl, hslk.congr_block (dropBlks_blocks_not_mem _ _ hstL)⟩,
    dw2, sb2, soff2, nO2, aO2, aO2', mr, mb, f1, by rw [g1]; exact (readField?_congr_block _ hst_c.symm).trans f2,
    stackSlotExt_deflateStateInv_back hslot hsbL fI,
    (readField?_congr_block _ hsb_c.symm).trans f3, (readNatField?_congr_block _ hsb_c.symm).trans f4,
    (readNatField?_congr_block _ hsb_d).trans f5, LocalEffect.post_drop hslot heff (fun _ _ hf => hf), htouch.1,
    fun h0 => by
      have hnot : os.errnoBlk ∉ bs := hslot.not_mem_of_isSome (by obtain ⟨b, hb, _⟩ := h0; simp [hb])
      have hA := htouch.2 (h0.congr (hslot.agree _ hnot)); rw [hos] at hA ⊢
      exact hA.congr (dropBlks_blocks_not_mem _ _ hnot)⟩
  · obtain ⟨ib, ioff, e1, e2, e3⟩ := hni_lt h
    have hib := hniL_not (by omega) ib (by simp [e1, PtrBlock])
    subst e1 e2
    exact ⟨ib, ioff, rfl, rfl, e3.imp id (ds_readable_drop_blk hib)⟩
  · obtain ⟨ob, ooff, e1, e2, e3, e4, e5⟩ := hno_lt h
    have hob := hnoL_not (by omega) ob (by simp [e1, PtrBlock])
    subst e1 e2
    exact ⟨ob, ooff, rfl, rfl, ds_readable_drop_blk hob e3, hslot.drop_preservesOutsideRange hob e4,
      e5.imp id (ds_writable_drop_blk hob)⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hr13 h
    refine ⟨e1, (readField?_congr_block _ hst_d).trans e2, (readNatField?_congr_block _ hst_d).trans e3,
      fun hl => ?_, e5, e6, e7⟩
    rw [rid, rnd]; exact e4 (by rw [rid] at hl; exact hl)
  · obtain ⟨e1, e2, e3, e4⟩ := hrB h
    exact ⟨e1, e2, (readNatField?_congr_block _ hst_d).trans e3, by rw [rid, rnd]; exact e4⟩
  · have := h22 a b c ((readIntField?_congr_block _ hst_c.symm).symm.trans d)
    simp only [deflateEmitTuple, rnc, ric, rnd, rid] at this ⊢
    exact this
  · have := h23 a b c d
    simp only [deflateEmitTuple, rnc, ric, rnd, rid] at this ⊢
    exact this
  · have := htup h1 h2
    simp only [deflateEmitTuple, rnc, ric, rnd, rid] at this ⊢
    exact this
  · exact (readField?_congr_block _ hst_d).trans ((hflds fld hm).trans (readField?_congr_block _ hst_c))

/-! ## 4. Callee environment -/

/-- Callee specifications available inside `deflate_stored`: `memcpy` (`zmemcpy`), `_tr_stored_block`,
`flush_pending` (corrected `FlushPendingPre2`), `read_buf`. -/
noncomputable def dsSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert
      (Zlib.Proof.SpecEnv.insert
        (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
          (memcpySpec h.prog_fns_memcpy (zlibExt_memcpy_iff_dw userExt)))
        (TreesCore.trStoredBlockSpec' h userExt).spec)
      (flushPendingSpec h userExt).spec)
    (readBufSpec h userExt).spec

/-! ## 5. First-loop invariant and measure -/

/-- Fields of `internal_state` that the first loop never writes (it writes only `block_start`,
`pending`, `pending_out`, `bi_buf`, `bi_valid`, `bi_used` and `pending_buf` bytes). -/
def dsLoopFrozenFields : List String :=
  ["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method", "last_flush", "strm",
   "w_size", "w_bits", "w_mask", "window_size", "window", "prev", "head", "strstart", "lookahead",
   "insert", "matches", "high_water", "sym_next", "sym_end", "lit_bufsize", "pending_buf",
   "pending_buf_size", "match_available", "prev_length"]

/-- Relational state at the head of the first loop (`mE`: memory at loop entry, `m`: current). -/
def StoredLoopState (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (mE m : Mem) (os : OSState) (stBid : BlockId) (flush : BitVec 32) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ dw : DeflateWitness, ∃ sb soff nInE aInE nOE aOE nIn aIn nOut aOut,
    stBid = dw.stBid ∧
    DeflateStoredPre2 prog gEnv m0 os0 mE os [.ptr dw.stBid 0, .int .i32 flush] ∧
    readField? prog.tags mE (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readField? prog.tags mE (.ptr sb soff) "z_stream_s" "next_in" = some nInE ∧
    readNatField? prog.tags mE (.ptr sb soff) "z_stream_s" "avail_in" = some aInE ∧
    readField? prog.tags mE (.ptr sb soff) "z_stream_s" "next_out" = some nOE ∧
    readNatField? prog.tags mE (.ptr sb soff) "z_stream_s" "avail_out" = some aOE ∧
    TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") ∧
    DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw ∧
    DeflateStoredExtra prog.tags m dw.stBid ∧
    readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
    readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "pending" = some 0 ∧
    (∃ ti, readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "total_in" = some ti) ∧
    (∃ to_, readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "total_out" = some to_) ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nIn ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aIn ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nOut ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aOut ∧
    aIn ≤ aInE ∧ aOut ≤ aOE ∧
    (aIn = aInE → nIn = nInE) ∧
    (aIn < aInE → ∃ ib ioff, nInE = .ptr ib ioff ∧
      nIn = .ptr ib (Int64.ofInt (ioff.toInt + (aInE - aIn))) ∧ Readable m (.ptr ib ioff) aInE) ∧
    (aIn = 0 ∨ Readable m nIn aIn) ∧
    (aOut = aOE → nOut = nOE) ∧
    (aOut < aOE → ∃ ob ooff, nOE = .ptr ob ooff ∧
      nOut = .ptr ob (Int64.ofInt (ooff.toInt + (aOE - aOut))) ∧
      Readable m nOE (aOE - aOut) ∧ PreservesOutsideRange mE m ob ooff aOE) ∧
    (aOut = 0 ∨ Writable m nOut aOut) ∧
    (∀ fld, fld ∈ dsLoopFrozenFields →
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mE (.ptr dw.stBid 0) "internal_state" fld) ∧
    (aIn < aInE → ∀ bks ss,
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bks →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss → bks = ss) ∧
    (deflateEmitTuple prog.tags m dw aIn flush.toInt).1 ≤ (deflateEmitTuple prog.tags mE dw aInE flush.toInt).1 ∧
    (StreamAccumulatorsInit prog.tags mE (.ptr sb soff) → StreamAccumulatorsInit prog.tags m (.ptr sb soff)) ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "msg" =
      readField? prog.tags mE (.ptr sb soff) "z_stream_s" "msg" ∧
    PreservesOutsideRange mE m sb soff 112 ∧
    FramePreserved mE m (fun b =>
      b = sb ∨ b ∈ dw.ownedList ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) ∧
    StackPostPreserved mE m (fun b => b = sb ∨ (aOut < aOE ∧ PtrBlock nOE = some b)) ∧
    NoHeapLeak mE m (fun _ => False) ∧
    sb ∉ dw.ownedList ∧ (aOE = 0 ∨ DisjointFrom nOE (fun b => b ∈ dw.ownedList ∨ b = sb)) ∧
    (aInE = 0 ∨ (DisjointFrom nInE (fun b => b ∈ dw.ownedList ∨ b = sb) ∧
      SeparatedSlices nInE aInE nOE aOE)) ∧
    (∃ mr mb, LocalEffect mE m os os mr mb (fun _ => False) (fun _ => False) ∧
      (∀ b, (TouchesBlock mr b ∨ mb b) →
        b = sb ∨ b ∈ dw.ownedList ∨ (aOut < aOE ∧ PtrBlock nOE = some b))) ∧
    (ErrnoReadable mE os → ErrnoReadable m os)

/-- Strict progress since loop entry once output was produced: holds at every loop head and every `break`
(each iteration that continues emitted `len > 0` bytes), but not after the final iteration with `last = 1`,
which may emit an empty stored block (`flush == Z_FINISH`, `left = avail_in = 0`). -/
def StoredStrict (tags : TypeEnv) (mE m : Mem) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) : Prop :=
  ∀ (dw : DeflateWitness) sb soff aInE aOE aIn aOut, dw.stBid = stBid →
    readField? tags mE (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
    readNatField? tags mE (.ptr sb soff) "z_stream_s" "avail_in" = some aInE →
    readNatField? tags mE (.ptr sb soff) "z_stream_s" "avail_out" = some aOE →
    readNatField? tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aIn →
    readNatField? tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aOut →
    aOut < aOE →
      (deflateEmitTuple tags m dw aIn flush.toInt).1 < (deflateEmitTuple tags mE dw aInE flush.toInt).1

theorem StoredStrict.refl {tags : TypeEnv} {m : Mem} {stBid : BlockId} {flush : BitVec IntKind.i32.bits} :
    StoredStrict tags m m stBid flush := by
  intro dw sb soff aInE aOE aIn aOut _ _ _ h1 _ h2 hlt
  have := Option.some.inj (h1.symm.trans h2)
  omega

/-- Termination measure of the first loop: `s->strm->avail_out`. -/
def storedLoopMeas (tags : TypeEnv) (s : SymState) : Nat :=
  match s.regs.lookup "s" with
  | some (.ptr b o, _) =>
    match readField? tags s.mem (.ptr b o) "internal_state" "strm" with
    | some (.ptr sb soff) => (readNatField? tags s.mem (.ptr sb soff) "z_stream_s" "avail_out").getD 0
    | _ => 0
  | _ => 0

/-- Locals rewritten by the first loop body. -/
def dsLoopLocals : List String := ["len", "left", "have", "all", "last"]

/-- Head invariant of the first loop (`s0`: symbolic state at loop entry). -/
def storedLoopInv (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    SymState → Nat → SymState → Prop := fun s0 k s1 =>
  s1.os = s0.os ∧ s1.stack = s0.stack ∧
  (∀ x, x ∉ dsLoopLocals → s1.regs.lookup x = s0.regs.lookup x) ∧
  s1.regs.lookup "last" = some (.int .i32 0, .int .i32) ∧
  (∀ x, x ∈ (["len", "left", "have"] : List String) → ∃ v, s1.regs.lookup x = some (v, .int .u32)) ∧
  (∃ v, s1.regs.lookup "all" = some (v, .int .i32)) ∧
  ∃ stBid flush,
    s0.regs.lookup "s" = some (.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    StoredLoopState prog gEnv m0 os0 s0.mem s1.mem s1.os stBid flush ∧
    StoredStrict prog.tags s0.mem s1.mem stBid flush ∧
    k = storedLoopMeas prog.tags s1

def dsAnnCfg (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnConfig where
  loops := fun
    | 0 => some { inv := storedLoopInv prog gEnv m0 os0, meas := storedLoopMeas prog.tags }
    | _ => none

/-- The annotated body of `deflate_stored`. -/
def deflateStoredAnn (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  annotateCStmt (dsAnnCfg prog gEnv m0 os0) deflateTU_fn_deflate_stored.body

theorem deflateStoredAnn_erase (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    (deflateStoredAnn prog gEnv m0 os0).erase = deflateTU_fn_deflate_stored.body :=
  erase_annotateCStmt _ _

/-! ## 6. Packaging -/

/-- The body VC of `deflate_stored` against the corrected precondition and the frozen postcondition. -/
def DeflateStoredVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  vcFn prog zlibPointerConfig (dsSpecs h userExt) deflateTU_fn_deflate_stored
    (deflateStoredAnn prog gEnv m0 os0) (DeflateStoredPre2 prog gEnv m0 os0)
    (FrozenDeflateBlockPost prog gEnv m0 os0)

/-- `deflate_stored` as a `FrozenCallSpec` (corrected precondition `DeflateStoredPre2`, frozen
postcondition `FrozenDeflateBlockPost`) given its body VC. All framing obligations are proved. -/
noncomputable def deflateStoredSpecOfVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hvc : DeflateStoredVC h userExt) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_stored
      (DeflateStoredPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (dsSpecs h userExt) deflateTU_fn_deflate_stored
    (deflateStoredAnn prog gEnv m0 os0) (DeflateStoredPre2 prog gEnv m0 os0)
    (FrozenDeflateBlockPost prog gEnv m0 os0)
    h.prog_fns_deflate_stored (deflateStoredAnn_erase prog gEnv m0 os0)
    (by intro p hp; simp [deflateTU_fn_deflate_stored] at hp; rcases hp with rfl | rfl <;> rfl)
    (Or.inl rfl) ds_blockPost_ext (deflateStoredPre2_mono h) ds_blockPost_stack
    ds_blockPost_drop hvc

/-- `Readable` on a slice separated from `[nOE, nOE + aOE)` survives any write confined to
`[ob, ooff, ooff + aOut)` inside `[nOE, nOE + aOE)` (with all other blocks outside `ob` preserved). -/
theorem ds_readable_of_out_write {m m' : Mem} {nIn nOE : Val} {aIn aOE aOut : Nat}
    {ob : BlockId} {ooff : Int64}
    (hrd : Readable m nIn aIn)
    (hsep : SeparatedSlices nIn aIn nOE aOE)
    (hsub : (aOut = aOE ∧ nOE = .ptr ob ooff) ∨
      (∃ ooff0, nOE = .ptr ob ooff0 ∧ ooff0.toInt ≤ ooff.toInt ∧ ooff.toInt + aOut ≤ ooff0.toInt + aOE))
    (hpor : PreservesOutsideRange m m' ob ooff aOut)
    (hother : ∀ b, PtrBlock nIn = some b → b ≠ ob → (m.blocks b).isSome = true → m'.blocks b = m.blocks b) :
    Readable m' nIn aIn := by
  obtain ⟨ib, ioff, iblk, hpi, hib, hiin, hiby⟩ := hrd
  subst hpi
  have hsep' : SeparatedSlices (.ptr ib ioff) aIn (.ptr ob ooff) aOut := by
    rcases hsub with ⟨rfl, rfl⟩ | ⟨ooff0, rfl, hlo, hhi⟩
    · exact hsep
    · exact separatedSlices_subranges' hsep (Int.le_refl _) (Int.le_refl _) hlo hhi
  exact readable_of_preservesOutsideRange ⟨ib, ioff, iblk, rfl, hib, hiin, hiby⟩ hpor
    (fun hne => hother ib rfl hne (by rw [hib]; rfl)) hsep'

theorem ds_out_subrange {mE m : Mem} {nOE : Val} {aOE aOut : Nat} {ob : BlockId} {ooff : Int64}
    (haOle : aOut ≤ aOE)
    (hnoe : aOut = aOE → Val.ptr ob ooff = nOE)
    (hnol : aOut < aOE → ∃ ob0 ooff0, nOE = .ptr ob0 ooff0 ∧
      Val.ptr ob ooff = .ptr ob0 (Int64.ofInt (ooff0.toInt + (aOE - aOut))) ∧
      Readable m nOE (aOE - aOut) ∧ PreservesOutsideRange mE m ob0 ooff0 aOE) :
    (aOut = aOE ∧ nOE = .ptr ob ooff) ∨
    (∃ ooff0, nOE = .ptr ob ooff0 ∧ ooff0.toInt ≤ ooff.toInt ∧ ooff.toInt + aOut ≤ ooff0.toInt + aOE) := by
  rcases Nat.lt_or_ge aOut aOE with hlt | hge
  · obtain ⟨ob0, ooff0, hnoE, hno, hrd, _⟩ := hnol hlt
    simp only [Val.ptr.injEq] at hno; obtain ⟨rfl, rfl⟩ := hno
    rw [hnoE] at hrd
    obtain ⟨_, _, blk, hp, _, hin, _⟩ := hrd
    simp only [Val.ptr.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨h0, hsz⟩ := inBounds_iff.mp hin
    have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
    have hti : (Int64.ofInt (ooff0.toInt + ((aOE : Int) - (aOut : Int)))).toInt =
        ooff0.toInt + ((aOE : Int) - (aOut : Int)) :=
      int64_ofInt_toInt (by omega) (by omega)
    exact Or.inr ⟨ooff0, hnoE, by rw [hti]; omega, by rw [hti]; omega⟩
  · exact Or.inl ⟨by omega, (hnoe (by omega)).symm⟩

theorem ds_in_subrange {m : Mem} {nInE nIn : Val} {aInE aIn : Nat}
    (haIle : aIn ≤ aInE)
    (hnie : aIn = aInE → nIn = nInE)
    (hnil : aIn < aInE → ∃ ib ioff0, nInE = .ptr ib ioff0 ∧
      nIn = .ptr ib (Int64.ofInt (ioff0.toInt + (aInE - aIn))) ∧ Readable m (.ptr ib ioff0) aInE) :
    (aIn = aInE ∧ nIn = nInE) ∨
    (∃ ib ioff0 ioff, nInE = .ptr ib ioff0 ∧ nIn = .ptr ib ioff ∧
      ioff0.toInt ≤ ioff.toInt ∧ ioff.toInt + aIn ≤ ioff0.toInt + aInE) := by
  rcases Nat.lt_or_ge aIn aInE with hlt | hge
  · obtain ⟨ib, ioff0, hniE, hni, hrd⟩ := hnil hlt
    obtain ⟨_, _, blk, hp, _, hin, _⟩ := hrd
    simp only [Val.ptr.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨h0, hsz⟩ := inBounds_iff.mp hin
    have hlim := blk.sizeLt; rw [ptrDiffLimit_val] at hlim
    have hti : (Int64.ofInt (ioff0.toInt + ((aInE : Int) - (aIn : Int)))).toInt =
        ioff0.toInt + ((aInE : Int) - (aIn : Int)) :=
      int64_ofInt_toInt (by omega) (by omega)
    exact Or.inr ⟨ib, ioff0, _, hniE, hni, by rw [hti]; omega, by rw [hti]; omega⟩
  · exact Or.inl ⟨by omega, hnie (by omega)⟩

end Zlib.Proof
