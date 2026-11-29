import Zlib.Proof.DeflateResetFlush
import Zlib.Proof.DeflateLongestMatchVC

/-!
# Block compressors (`deflate_huff`, `deflate_rle`, ...): corrected predicates, the
`FLUSH_BLOCK` precondition lemma, and `dbA1_FrozenBlockPostO` framing (`Zlib.Proof.DeflateBlocksSpec`)

## Frozen-predicate discrepancies found while consuming the frozen specs

* **(T1) `_tr_tally_lit` / `_tr_tally_dist` are not calls.** `Zlib/Headers/Common.lean:418-436`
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
  `s->last_flush = flush` (`Zlib/Deflate.lean:745`) before dispatching. With `last_flush = -2`,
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

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore (stackSlotExt_deflateStateInv stackSlotExt_deflateStateInv_back
  stackSlotExt_drop_deflateStateInv deflateStateInv_congr_all FramePreserved.dropBlks_step)


/-! ## 0. Pre-merge block predicates (A1 adaptation)

The consolidated spec pass added `DeflateRestSlack` (and `last_flush ≠ -2`) as final conjuncts of the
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
    availOut > 0 ∧ Writable m nextOut availOut ∧
    DisjointFrom nextOut (fun b => b ∈ dw.ownedList ∨ b = sb) ∧
    (availIn = 0 ∨ (Readable m nextIn availIn ∧
      DisjointFrom nextIn (fun b => b ∈ dw.ownedList ∨ b = sb) ∧
      PtrBlock nextIn ≠ PtrBlock nextOut))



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

/-- The block post: now exactly the frozen merged `DeflateBlockPost` (with the exit slack). -/
abbrev dbA1_BlockPostO (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  DeflateBlockPost prog gEnv m0 os0 m os args ret m' os'

/-- The frozen block post (merged). -/
abbrev dbA1_FrozenBlockPostO (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenDeflateBlockPost prog gEnv m0 os0 m os args ret m' os'

/-! ## 1. Corrected predicates -/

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
    (strstart : Int) - blockStart + 86 * ((symEnd : Int) - symNext) ≤ 1073741824) ∧
  (∀ biValid, readIntField? tags m (.ptr stBid 0) "internal_state" "bi_valid" = some biValid → biValid < 8)

theorem DeflateBlockLoopExtra.congr_block {tags : TypeEnv} {m1 m2 : Mem} {stBid : BlockId}
    (h : m2.blocks stBid = m1.blocks stBid) (hx : DeflateBlockLoopExtra tags m1 stBid) :
    DeflateBlockLoopExtra tags m2 stBid := by
  simp only [DeflateBlockLoopExtra, readNatField?_congr_block tags h, readIntField?_congr_block tags h]
  exact hx

/-- Corrected precondition of `deflate_fast` / `deflate_rle` / `deflate_huff`. -/
def DeflateFastPre2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  dbA1_FastPreO prog gEnv m0 os0 m os args ∧
  ∃ stBid flush, args = [.ptr stBid 0, .int .i32 flush] ∧ DeflateBlockLoopExtra prog.tags m stBid

theorem dbD1_slack_of_extra {tags : TypeEnv} {m : Mem} {stBid : BlockId} {dw : DeflateWitness} {lvl : Int}
    (hx : DeflateBlockLoopExtra tags m stBid) (hst : dw.stBid = stBid)
    (hlvl : readIntField? tags m (.ptr stBid 0) "internal_state" "level" = some lvl) (hlvl0 : 0 < lvl) :
    DeflateRestSlack tags m dw := by
  subst hst
  intro sn se ss bs lv bv h1 h2 h3 h4 h5 h6
  have e : lv = lvl := Option.some.inj (h5.symm.trans hlvl)
  exact ⟨hx.2.1 sn se h1 h2, hx.2.2.1 ss bs sn se h3 h4 h1 h2, fun h => by omega, hx.2.2.2 bv h6⟩

/-- The exit slack from the loop-head precondition. -/
theorem dbD1_slack_of_pre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hp : DeflateFastPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush]) :
    ∀ dw : DeflateWitness, dw.stBid = stBid → DeflateRestSlack prog.tags m dw := by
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
    (∀ fld, fld ∈ (["sym_end", "lit_bufsize", "sym_buf"] : List String) →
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
      PreservesOutsideRange.congr_blocks_right hblks e4, e5.imp id (writable_congr_dr (fun b _ => hblks b))⟩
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
      haO, hslot.writable hwr, hdisj, hin_or.imp id (fun ⟨a, b, c⟩ => ⟨hslot.readable a, b, c⟩)⟩,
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
      (∀ b, PtrBlock nO = some b → b ∉ bs) ∧ (0 < aI → ∀ b, PtrBlock nI = some b → b ∉ bs) := by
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
  · obtain ⟨ob, ooff, oblk, rfl, hob, _⟩ := hwr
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
  refine ⟨hspp.1, fun b hb blk hblk hk => (hspp.2 b blk hblk hk).1 ?_,
    fun b blk hblk hk => (hspp.2 b blk hblk hk).2⟩
  rintro (rfl | ⟨_, hpb⟩)
  · exact hsbL hb
  · exact hnoL_not b hpb hb

theorem deflateBlockPost_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateFastPre2 prog gEnv m0 os0 m_clean os args)
    (hpo : dbA1_FrozenBlockPostO prog gEnv m0 os0 m os args rv m_after os') :
    dbA1_FrozenBlockPostO prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  have hstk := (deflateBlockPost_stack hslot hp hpo).2.1
  have hlib_c := hp.1.1.1
  obtain ⟨sbL, soffL, stL, nOL, aOL, nIL, aIL, hhd, hstrmL, hnoL, haoL, hniL, haiL, hsbL, hstL, hsb_c, hst_c,
    hnoL_not, hniL_not⟩ := deflateBlock_link hslot hp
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
    have hob := hnoL_not ob (by simp [e1, PtrBlock])
    subst e1 e2
    exact ⟨ob, ooff, rfl, rfl, readable_drop_blk hob e3, hslot.drop_preservesOutsideRange hob e4,
      e5.imp id (writable_drop_blk hob)⟩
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

/-- `_tr_flush_block` with exactly the frozen field type. -/
abbrev TrFlushBlockSpecF (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler) :=
  FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Trees.treesTU_fn__tr_flush_block
    (TrFlushBlockPre prog gEnv m0 os0) (FrozenTrFlushBlockPost prog gEnv m0 os0)

/-- `flush_pending` against the proved corrected precondition `FlushPendingPre2`. -/
abbrev FlushPendingSpec2 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler) :=
  FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_flush_pending
    (FlushPendingPre2 prog gEnv m0 os0) (FrozenFlushPendingPost prog gEnv m0 os0)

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
