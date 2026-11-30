import Zlib.Proof.Deflate.Blocks.Slow.S2H
import Zlib.Proof.Deflate.Blocks.Slow.S2E3
import Zlib.Proof.Deflate.Blocks.Slow.S2K

/-!
# `deflate_slow` lazy-literal arm: the relaxed invariant at the flush site (`Zlib.Proof.DeflateBlocksSlowS2M`)

At the `FLUSH_BLOCK_ONLY(s, 0)` of the lazy-literal arm (post-tally memory `m4`, `strstart` not yet
incremented) the state satisfies `DeflateStateInvLazy` (`dbS2_at4`): the head bucket written by this
iteration's `INSERT_STRING` holds `strstart` (Lazy head clause `≤`, chain clause at bound `strstart` by
`dbS2_stage_vpc`), and the `longest_match` distance is the Lazy disjunction (`dbS2_lazyDist0`). Together with
the stream-side facts of `_tr_flush_block`'s precondition.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-- `dbA1_BlockPreO`, `dbA1_LevelPosPreO` and `DeflateBlockStep` over the relaxed invariant. -/
def dbS2_BlockPreL (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ sPtr flush strmPtr sb soff dw nextIn nextOut availIn availOut,
    args = [sPtr, .int .i32 flush] ∧ sPtr = .ptr dw.stBid 0 ∧ strmPtr = .ptr sb soff ∧
    0 ≤ flush.toInt ∧ flush.toInt ≤ 5 ∧
    TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
    DeflateStateInvLazy prog.tags gEnv m strmPtr dw ∧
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

def dbS2_FastPreL (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  dbS2_BlockPreL prog gEnv m0 os0 m os args ∧
  ∃ sPtr flush lvl, args = [sPtr, .int .i32 flush] ∧
    readIntField? prog.tags m sPtr "internal_state" "level" = some lvl ∧ 0 < lvl

def dbS2_StepL (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (m' : Mem) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m' os ∧
  ∃ flush sb soff dw nI nI' nO nO' aI aI' aO aO',
    args = [.ptr dw.stBid 0, .int .i32 flush] ∧
    DeflateStateInvLazy prog.tags gEnv m (.ptr sb soff) dw ∧
    DeflateStateInvLazy prog.tags gEnv m' (.ptr sb soff) dw ∧
    (StreamAccumulatorsInit prog.tags m (.ptr sb soff) → StreamAccumulatorsInit prog.tags m' (.ptr sb soff)) ∧
    readField? prog.tags m' (.ptr sb soff) "z_stream_s" "msg" =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" "msg" ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_in" = some nI ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aI ∧
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
    readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_in" = some nI' ∧
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_in" = some aI' ∧
    readField? prog.tags m' (.ptr sb soff) "z_stream_s" "next_out" = some nO' ∧
    readNatField? prog.tags m' (.ptr sb soff) "z_stream_s" "avail_out" = some aO' ∧
    aI' ≤ aI ∧ aO' ≤ aO ∧
    (aI' = aI → nI' = nI) ∧
    (aI' < aI → ∃ ib ioff, nI = .ptr ib ioff ∧
      nI' = .ptr ib (Int64.ofInt (ioff.toInt + (aI - aI'))) ∧ (aI' = 0 ∨ Readable m' nI' aI')) ∧
    (aO' = aO → nO' = nO) ∧
    (aO' < aO → ∃ ob ooff, nO = .ptr ob ooff ∧
      nO' = .ptr ob (Int64.ofInt (ooff.toInt + (aO - aO'))) ∧
      Readable m' nO (aO - aO') ∧ PreservesOutsideRange m m' ob ooff aO ∧
      (aO' = 0 ∨ Writable m' nO' aO') ∧ (ErrnoReadable m os → ErrnoReadable m' os)) ∧
    (Tuple5Lt (deflateEmitTuple prog.tags m' dw aI' flush.toInt) (deflateEmitTuple prog.tags m dw aI flush.toInt) ∨
      (deflateEmitTuple prog.tags m' dw aI' flush.toInt = deflateEmitTuple prog.tags m dw aI flush.toInt ∧
        aO' = aO)) ∧
    (∀ fld, fld ∈ (["level", "strategy", "wrap", "status", "gzhead", "gzindex", "method",
        "last_flush"] : List String) →
      readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧
    PreservesOutsideRange m m' sb soff 112 ∧
    StackPostPreserved m m' (fun b => b = sb ∨ (aO' < aO ∧ PtrBlock nO = some b)) ∧
    LocalEffect m m' os os [] (fun b => b = sb ∨ b ∈ dw.ownedList ∨ (aO' < aO ∧ PtrBlock nO = some b))
      (fun _ => False) (fun _ => False)

/-- The facts linking the flush site `m4` to the loop-head memory `m`. -/
def dbS2_At4X (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m m4 : Mem) (os : OSState)
    (dw : DeflateWitness) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits) (ss look ml ml6 sn : Nat) :
    Prop :=
  let st : Val := .ptr dw.stBid 0
  dbS2_FastPreL prog gEnv m0 os0 m4 os [.ptr dw.stBid 0, .int .i32 flush] ∧
  DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw ∧
  LocalEffect m m4 os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid)
    (fun _ => False) (fun _ => False) ∧
  m4.blocks sb = m.blocks sb ∧
  (∀ fld, fld ∉ dbS2_L10 → readField? prog.tags m4 st "internal_state" fld = readField? prog.tags m st "internal_state" fld) ∧
  readNatField? prog.tags m4 st "internal_state" "strstart" = some ss ∧
  readNatField? prog.tags m4 st "internal_state" "lookahead" = some look ∧ 1 ≤ look ∧ look < 2 ^ 32 ∧ ss < 2 ^ 32 ∧
  readNatField? prog.tags m4 st "internal_state" "match_length" = some ml6 ∧
  readNatField? prog.tags m4 st "internal_state" "prev_length" = some ml ∧
  readIntField? prog.tags m4 st "internal_state" "match_available" = some 1 ∧
  (∃ ms', readNatField? prog.tags m4 st "internal_state" "match_start" = some ms' ∧
    ∀ ws, readNatField? prog.tags m4 st "internal_state" "w_size" = some ws → 3 ≤ ml6 →
      1 ≤ (BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms').toNat ∧
      (BitVec.ofNat 32 (ss + 1) - 1#32 - BitVec.ofNat 32 ms').toNat ≤ ws - 262) ∧
  (∀ hs ws, readNatField? prog.tags m4 st "internal_state" "hash_size" = some hs →
    readNatField? prog.tags m4 st "internal_state" "w_size" = some ws →
    ValidPrevChain prog.tags m4 dw.headBid dw.prevBid hs ws (ss + 1)) ∧
  (3 ≤ ml6 → ml6 ≤ look) ∧ (3 ≤ ml → ml < ml6) ∧
  dbTF_M22 prog.tags m4 dw.stBid ∧
  (∃ lf, readIntField? prog.tags m4 st "internal_state" "last_flush" = some lf ∧ -2 ≤ lf ∧ lf ≤ 5) ∧
  os.errnoBlk ∉ dw.ownedList ∧
  (∀ nO aO, readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" = some nO →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aO →
    aO = 0 ∨ (Writable m nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb))) ∧
  readNatField? prog.tags m st "internal_state" "lookahead" = some look ∧
  readNatField? prog.tags m st "internal_state" "match_available" = some 1 ∧
  (∃ lvl, readIntField? prog.tags m st "internal_state" "level" = some lvl ∧ 0 < lvl) ∧
  readNatField? prog.tags m4 st "internal_state" "sym_next" = some (sn + 3) ∧
  readField? prog.tags m4 st "internal_state" "strm" = some (.ptr sb soff)

/-- The facts at the lazy-literal flush site. -/
def dbS2_At4 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m4 : Mem) (os : OSState)
    (dw : DeflateWitness) : Prop :=
  ∃ (sb : BlockId) (soff : Int64) (nO : Val) (aO : Nat) (lvl : Int),
    DeflateStateInvLazy prog.tags gEnv m4 (.ptr sb soff) dw ∧ LibGlobalsOk prog gEnv m0 os0 m4 os ∧
    TypedCell prog.tags m4 (.ptr sb soff) (.structTy "z_stream_s") ∧ sb ∉ dw.ownedList ∧
    (∃ status, readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "status" = some status ∧
      113 ≤ status) ∧
    readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "level" = some lvl ∧ 0 < lvl ∧
    (∃ dt, readIntField? prog.tags m4 (.ptr sb soff) "z_stream_s" "data_type" = some dt) ∧
    readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "pending_out" = some (.ptr dw.pbufBid 0) ∧
    readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "pending" = some 0 ∧
    StreamAccumulatorsInit prog.tags m4 (.ptr sb soff) ∧
    readField? prog.tags m4 (.ptr sb soff) "z_stream_s" "next_out" = some nO ∧
    readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
    (aO = 0 ∨ (Writable m4 nO aO ∧ DisjointFrom nO (fun b => b ∈ dw.ownedList ∨ b = sb))) ∧
    (∃ lf, readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2)

theorem dbS2_at4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
      (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits),
      dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
      dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → ¬ (3 ≤ ml ∧ ml6 ≤ ml) → ma6 ≠ 0 →
      dbG7_LmDist prog m m6 stBid ss ml ml6 →
      ∀ (dw : DeflateWitness) (sn se ss6 look6 : Nat), dw.stBid = stBid → dbQ1_MaFacts prog m6 dw sn se ss6 look6 →
      ∀ (m4 : Mem) (ccv : BitVec IntKind.u8.bits) (litBuf : Nat) (pblk0 : Machine.Block),
      readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf →
      m6.blocks dw.pbufBid = some pblk0 →
      TwoBlkMut m6 m4 dw.stBid dw.pbufBid
        (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * ccv.toNat ≤ i ∧ i < 212 + 4 * ccv.toNat + 2))
        (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
      Sem.readVal prog.tags m4 dw.stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat + 0)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk0 litBuf (sn / 3) ccv.toNat + 1))) →
      (∀ pblk4, m4.blocks dw.pbufBid = some pblk4 →
        pblk4.bytes (litBuf + sn) = .byte (UInt8.ofNat 0) ∧ pblk4.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat 0) ∧
        pblk4.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat ccv.toNat)) →
      ∃ (dw' : DeflateWitness) (sb : BlockId) (soff : Int64), dw'.stBid = dw.stBid ∧
        dbS2_At4 prog gEnv m0 os0 m4 os dw' ∧ dbS2_At4X prog gEnv m0 os0 m m4 os dw' sb soff flush ss look ml ml6 sn ∧
        ss6 = ss ∧ look6 = look := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost hnp hma hLD dwF sn se ss6 look6
    hstF hf m4 ccv litBuf pblk0 hlb hpb htbm hsn4 hfr4 hby
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hl1, hl2, _, _, _, hmid, hlk, hss, hml, hmsC, hins, _, _, _, hbm35, hrd184, hrd164, _, _, _, _, _⟩ := hctx
  obtain ⟨_, _, _, _, stB, flB, hl1', hl2', hspre, _, _, _, _, _, hlazy⟩ := hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hspre hlazy
  have hspre0 := hspre
  rcases hspre with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, hf0, hf5,
      htcS, hinv, hstatusA, htiS, htoS, hlvl_or, hpoS, hpend, hsbo, hfresh, hm0sb, hsberr, r_ni, r_ai, r_no, r_ao, haO,
      hwrS, hdisjS, hin_or⟩,
      sP2, fl2, lvl, hargs2, hlvl, hlvl0⟩, stB3, fl3, hargs3, hx, hM22⟩
  subst hsp hstrmp
  have hfl : flp = flush := by
    have := (List.cons.inj (List.cons.inj hargs).2).1
    simp only [Val.int.injEq, heq_eq_eq, true_and] at this
    exact this.symm
  subst flp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; first | exact hargs.1 | exact hargs
  subst hst
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  -- invariant facts at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, _, rws, rwm, rwz, wb1, wb2, wb3, wb4,
    wb5, _, _, r6', hpbR, hpba, hpnp, hhash, hpos⟩
  obtain ⟨ihS, hbits, hsS, hmS, hshS, hblkS, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f6', hmbS, k1, k2, k3,
    k4, k5, _⟩ := hhash
  obtain ⟨bsS, mlS, pmS, maS, ssS, msS, lkS, plS, _, _, _, _, insS, _, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, _, _, _, _, q13, _, q15, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12,
    hwb, hwbytes⟩ := hpos
  have e5 : ssS = ss := Option.some.inj (q5.symm.trans hss)
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  have e2 : mlS = ml := Option.some.inj (q2.symm.trans hml)
  subst ssS lkS mlS
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlushS, levelS, strategyS, _, _, _, r3l, r5l, _, _, r6l, _, _⟩
  have hmatch := hinv.2.1.2.2 ml maS look levelS strategyS lastFlushS bsS ss insS q2 q4 q7 r5l r6l r3l q1 q5 q13
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbS, _, _, _, snS, seS, _, _, mtS, _, _, _, pblook,
      rlb, _, _, _, _, rsym, r7, r8, _, _, rmt, _, _, _, kk1, kk2, _, kk4, kk5, _, _, _, _, _, _, _,
      pb1, _, _, _, _, _, pb7⟩
  have hlf : ∃ lf, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2 :=
    hx.1
  -- the post-`longest_match` facts, the arm entry facts
  obtain ⟨hbm56, hrd160, ⟨ms6, hms6⟩, hml6look, hml6_258, hml258, _, _, hma6f, ⟨sblk6, hsb6, _⟩, hss6rv,
    hlk6rv, hlk1, hlk32⟩ := hpost
  obtain ⟨litBufF, _, _, _, _, _, _, _, _, _, _, _, _, _, hlbF, hsymbF, _, _, hseq, _, _, _, _, hsnF,
    hseF, hroomF, hssF, hlkF, _, _⟩ := hf
  -- the optional `INSERT_STRING`
  have hFHB : FastHeadBound prog.tags m dw := (hlazy sb soff dw rfl hinv).2
  obtain ⟨hfr, hhdB3, hprvB3, hnp3, ⟨ih3, hih3, hihlt⟩, hHG3, hhd3, _, heff3⟩ :=
    dbG3_stage h hinv hlibm hlvl hlvl0 rmt f3 rws q5 q7 hlk1 q13 hFHB hins
  -- identifications at `m6`
  rw [hstF] at hlbF hsymbF hsnF hseF hssF hlkF hlb htbm hsn4 hfr4
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  obtain ⟨s3, hs3, hm3, _⟩ := hfr.2 sblk0 hsb0
  obtain ⟨s5, hs5, hm5, _⟩ := hbm35.blkRel s3 hs3
  have hF6 : ∀ fld, fld ∉ dbS2_L10 →
      readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hnf
    have hih : fld ≠ "ins_h" := fun e => hnf (by rw [e]; decide)
    rw [hbm56.readField?_unchanged hok hcs hs5
        (dbS2_untouched10 hnf (fun i => (160 ≤ i ∧ i < 164) ∨ (176 ≤ i ∧ i < 180)) (fun i h => by omega)),
      hbm35.readField?_unchanged hok hcs hs3
        (dbS2_untouched10 hnf (fun i => (184 ≤ i ∧ i < 188) ∨ (164 ≤ i ∧ i < 168) ∨ (160 ≤ i ∧ i < 164))
          (fun i h => by omega)),
      hfr.readField?_st hok hcs hsb0 (fif_field_untouched hih)]
  have hN6 : ∀ fld, fld ∉ dbS2_L10 →
      readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hF6 fld hf]
  have RV6 : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy prog.tags ty, ¬ (128 ≤ off + j ∧ off + j < 132) ∧ ¬ (160 ≤ off + j ∧ off + j < 188)) →
      Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty := by
    intro off ty hlt hd
    rw [hbm56.readVal_nat_unchanged hs5 hlt (fun j hj hP => (hd j hj).2 (by omega)),
      hbm35.readVal_nat_unchanged hs3 hlt (fun j hj hP => (hd j hj).2 (by omega)),
      hfr.readVal_st hsb0 hlt (fun j hj hP => (hd j hj).1 hP)]
  have hsymm : readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "sym_buf" =
      some (.ptr dw.pbufBid (Int64.ofNat lbS)) := (hF6 "sym_buf" (by decide)).trans rsym
  rw [hsymm] at hsymbF
  simp only [Option.some.injEq, Val.ptr.injEq] at hsymbF
  obtain ⟨epbuf, elbB⟩ := hsymbF
  rw [← epbuf] at hpb htbm hby
  have elb1 : litBufF = lbS := by
    have := Option.some.inj ((hlbF.symm.trans (hN6 "lit_bufsize" (by decide))).trans rlb)
    exact this
  have elb2 : litBuf = lbS := Option.some.inj (hlb.symm.trans (hlbF.trans (by rw [elb1])))
  subst litBufF
  subst lbS
  obtain ⟨hsn32, hsnm⟩ := dbS2h_rv_of_nat hok (by deflate_schema_field_tac) r7
  obtain ⟨hsn32', hsn6v⟩ := dbS2h_rv_of_nat hok (by deflate_schema_field_tac) hsnF
  have esn : snS = sn := by
    have h1 := RV6 5900 (.int .u32) (by omega) (fun j hj => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; exact ⟨by omega, by omega⟩)
    rw [hsnm] at h1
    exact dbS2h_rf_u32 hsn32 hsn32' h1 hsn6v
  rw [esn] at r7 pb7
  have ese : seS = se := Option.some.inj (r8.symm.trans ((hN6 "sym_end" (by decide)).symm.trans hseF))
  rw [ese] at r8 kk4
  obtain ⟨hss32, hss6v⟩ := dbS2h_rv_of_nat hok (by deflate_schema_field_tac) hssF
  have ess : ss6 = ss := dbS2h_rf_u32 hss32 (dbS2h_rv_of_nat hok (by deflate_schema_field_tac) q5).1 hss6v hss6rv
  subst ss6
  obtain ⟨hlk32', hlk6v⟩ := dbS2h_rv_of_nat hok (by deflate_schema_field_tac) hlkF
  have elk : look6 = look := dbS2h_rf_u32 hlk32' hlk32 hlk6v hlk6rv
  subst look6
  -- `match_available = 1` at `m`
  have hma6' : readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "match_available" =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_available" := hF6 _ (by decide)
  have hma_m : maS = 1 := by
    have h2 : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some ma6.toInt := by
      unfold readIntField?; rw [← hma6', hma6f]; rfl
    have e := Option.some.inj (q4.symm.trans h2)
    rcases x7 with h0 | h0
    · subst h0
      exact absurd (BitVec.eq_of_toInt_eq (by rw [← e]; rfl)) hma
    · exact h0
  subst hma_m
  -- the state block along the chain
  obtain ⟨s6', hs6', hm6, _⟩ := hbm56.blkRel s5 hs5
  obtain ⟨s4, hs4, hm4, _⟩ := htbm.blk1Rel s6' hs6'
  have hmS : BlockMetaEq sblk0 s4 := hm3.trans (hm5.trans (hm6.trans hm4))
  have hcc : ccv.toNat < 256 := ccv.isLt
  have hF7 : ∀ fld, fld ∉ dbS2_L10 →
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hnf
    rw [htbm.readField?1_unchanged hok hcs hs6'
        (dbS2_untouched10 hnf (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * ccv.toNat ≤ i ∧ i < 212 + 4 * ccv.toNat + 2))
          (fun i h => by omega)), hF6 fld hnf]
  have RV7 : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy prog.tags ty, ¬ (128 ≤ off + j ∧ off + j < 132) ∧ ¬ (160 ≤ off + j ∧ off + j < 188) ∧
        ¬ (5900 ≤ off + j ∧ off + j < 5904) ∧ ¬ (212 + 4 * ccv.toNat ≤ off + j ∧ off + j < 212 + 4 * ccv.toNat + 2)) →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty := by
    intro off ty hlt hd
    rw [htbm.readVal1_nat_unchanged hs6' hlt (fun j hj hP => by
        rcases hP with hP | hP
        · exact (hd j hj).2.2.1 hP
        · exact (hd j hj).2.2.2 hP),
      RV6 off ty hlt (fun j hj => ⟨(hd j hj).1, (hd j hj).2.1⟩)]
  have T67 : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy prog.tags ty, ¬ (172 ≤ off + j ∧ off + j < 176) ∧ ¬ (180 ≤ off + j ∧ off + j < 184) ∧
        ¬ (5900 ≤ off + j ∧ off + j < 5904) ∧ ¬ (212 ≤ off + j ∧ off + j < 2504)) →
      Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat off) ty := by
    intro off ty hlt hd
    rw [htbm.readVal1_nat_unchanged hs6' hlt (fun j hj hP => by
        rcases hP with hP | hP
        · exact (hd j hj).2.2.1 hP
        · exact (hd j hj).2.2.2 ⟨by omega, by omega⟩)]
  have hsz : sizeofTy prog.tags (.int .u32) = 4 := by rw [sizeofTy_int]; rfl
  have hsz16 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
  -- the fields at `m4`
  have hws16 : wsize ≤ 32768 := by
    have : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) wb2
    omega
  have hss7 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + 0) := by
    refine dbS2h_u32 hok (by deflate_schema_field_tac) ?_ (by omega)
    rw [htbm.readVal1_nat_unchanged hs6' (by omega) (fun j hj hP => by
      rw [hsz] at hj; rcases hP with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)]; exact hss6rv
  have hlk7 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - 0) := by
    refine dbS2h_u32 hok (by deflate_schema_field_tac) ?_ (by omega)
    rw [htbm.readVal1_nat_unchanged hs6' (by omega) (fun j hj hP => by
      rw [hsz] at hj; rcases hP with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)]; exact hlk6rv
  have hsn7 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (sn + 3) :=
    dbS2h_u32 hok (by deflate_schema_field_tac) hsn4 (by omega)
  have hml7 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "match_length" = some ml6 := by
    refine dbS2h_u32 hok (by deflate_schema_field_tac) ?_ (by omega)
    rw [T67 160 _ (by omega) (fun j hj => by rw [hsz] at hj; omega)]; exact hrd160
  have hpl7 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "prev_length" = some ml := by
    refine dbS2h_u32 hok (by deflate_schema_field_tac) ?_ (by omega)
    rw [T67 184 _ (by omega) (fun j hj => by rw [hsz] at hj; omega),
      hbm56.readVal_nat_unchanged (off := 184) (ty := .int .u32) hs5 (by omega) (fun j hj hP => by
        rw [hsz] at hj; omega)]
    exact hrd184
  have hms32 : ms < 2 ^ 32 := (dbS2h_rv_of_nat hok (by deflate_schema_field_tac) hmsC).1
  have hpm7 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "prev_match" = some ms := by
    refine dbS2h_ipos hok ?_ hms32
    rw [T67 164 _ (by omega) (fun j hj => by rw [hsz] at hj; omega),
      hbm56.readVal_nat_unchanged (off := 164) (ty := .int .u32) hs5 (by omega) (fun j hj hP => by
        rw [hsz] at hj; omega)]
    exact hrd164
  have hms6' : Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat 176) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 (ms6 % 2 ^ 32))) := by
    rw [hms6, show BitVec.ofNat 32 (ms6 % 2 ^ 32) = BitVec.ofNat 32 ms6 from by
      apply BitVec.eq_of_toNat_eq; simp]
  have hms7 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "match_start" = some (ms6 % 2 ^ 32) := by
    refine dbS2h_u32 hok (by deflate_schema_field_tac) ?_ (Nat.mod_lt _ (by decide))
    rw [T67 176 _ (by omega) (fun j hj => by rw [hsz] at hj; omega)]; exact hms6'
  have hma7 : readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "match_available" = some 1 := by
    unfold readIntField?; rw [hF7 _ (by decide)]; exact q4
  -- `ins_h`, `head` / `prev` at `m4`
  have hih7 : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "ins_h" = some ih3 := by
    obtain ⟨hih32, hih_t⟩ := dbS2h_rv_of_nat hok (by deflate_schema_field_tac) hih3
    refine dbS2h_u32 hok (by deflate_schema_field_tac) ?_ hih32
    rw [T67 128 _ (by omega) (fun j hj => by rw [hsz] at hj; omega),
      hbm56.readVal_nat_unchanged (off := 128) (ty := .int .u32) hs5 (by omega) (fun j hj hP => by
        rw [hsz] at hj; omega),
      hbm35.readVal_nat_unchanged (off := 128) (ty := .int .u32) hs3 (by omega) (fun j hj hP => by
        rw [hsz] at hj; omega)]
    exact hih_t
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hne_sp : dw.stBid ≠ dw.prevBid := hnd.1.2.1
  have hne_sh : dw.stBid ≠ dw.headBid := hnd.1.2.2.1
  have hne_sP : dw.stBid ≠ dw.pbufBid := hnd.1.2.2.2
  have hne_hP : dw.headBid ≠ dw.pbufBid := hnd.2.2.2.1
  have hne_pP : dw.prevBid ≠ dw.pbufBid := hnd.2.2.1.2
  have e73 : ∀ b, b ≠ dw.stBid → b ≠ dw.pbufBid → m4.blocks b = m3.blocks b := fun b h1 h2 =>
    ((htbm.otherEq b h1 h2).trans ((hbm56.otherEq b h1).trans (hbm35.otherEq b h1)))
  have eh7 := e73 _ (Ne.symm hne_sh) hne_hP
  have ep7 := e73 _ (Ne.symm hne_sp) hne_pP
  have hpb6m : m6.blocks dw.pbufBid = m.blocks dw.pbufBid :=
    (hbm56.otherEq _ (Ne.symm hne_sP)).trans ((hbm35.otherEq _ (Ne.symm hne_sP)).trans
      (hfr.1 _ (Ne.symm hne_sP) (Ne.symm hne_hP) (Ne.symm hne_pP)))
  obtain ⟨pblk4, hpb4, hpme4, hpby4⟩ := htbm.blk2Rel pblk0 hpb
  have epbk : pblook = pblk0 := Option.some.inj (pb1.symm.trans (hpb6m.symm.trans hpb))
  rw [epbk] at pb7
  have hpb7 : m4.blocks dw.pbufBid = some pblk4 := hpb4
  have hb4 := hby pblk4 hpb4
  -- the symbol-tree invariant at `m4`
  have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsym_inv' := hsym_inv
  dsimp only [DeflateSymTreeInv] at hsym_inv'
  rcases hsym_inv' with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, hol, hsl, hpb_s, hol0, hsl0, hsn_mod, _, hlt_m, _, _⟩
  rw [rlb, Option.some.injEq] at hlb_s; subst hlb_s; rw [r7, Option.some.injEq] at hsn_s; subst hsn_s
  rw [← hpb6m, hpb, Option.some.injEq] at hpb_s; subst hpb_s
  subst hol0 hsl0
  have hnE : ∀ fld, fld ∉ dbS2_L10 →
      readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hF7 fld hf]
  have hi7 : ∀ fld, fld ∉ dbS2_L10 →
      readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hF7 fld hf]
  have hu16 : ∀ (P : Nat → Prop) off, (∀ j < 2, ¬ P (off + j)) → ∀ j < sizeofTy prog.tags (.int .u16), ¬ P (off + j) := by
    intro P off hd j hj; rw [hsz16] at hj; exact hd j hj
  have hlslotm : Sem.readVal prog.tags m dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk0 litBuf (sn / 3) ccv.toNat))) := hlt_m _ (by omega)
  have hlslot7 : Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblk0 litBuf (sn / 3) ccv.toNat + 1))) := by
    simpa using hfr4
  have hsym7 : DeflateSymTreeInv prog.tags m4 dw := by
    refine deflateSymTreeInv_tally_lit (lc := UInt8.ofNat ccv.toNat) hsym_inv rlb r7 (hpb6m.symm.trans hpb)
      ((hnE _ (by decide)).trans rlb) hsn7 ((hnE _ (by decide)).trans hol) ((hnE _ (by decide)).trans hsl) hpb7
      (fun j hj => hpby4 _ (by omega)) (by simpa using hb4.1) (by simpa using hb4.2.1) hb4.2.2
      (fun i hi hne' => RV7 _ _ (by omega) (fun j hj => by
        rw [hsz16] at hj
        have : (UInt8.ofNat ccv.toNat).toNat = ccv.toNat := uint8_ofNat_toNat_bl hcc
        rw [this] at hne'
        refine ⟨by omega, by omega, by omega, by omega⟩))
      (fun v hv => by
        have : (UInt8.ofNat ccv.toNat).toNat = ccv.toNat := uint8_ofNat_toNat_bl hcc
        rw [this] at hv ⊢
        rw [hlslotm] at hv
        have hv2 := eq_of_heq (Val.int.inj (Option.some.inj hv)).2
        subst hv2
        rw [hlslot7, bv16_ofNat_succ])
      (fun i hi => RV7 _ _ (by omega) (fun j hj => by rw [hsz16] at hj; exact ⟨by omega, by omega, by omega, by omega⟩))
      (fun i hi => RV7 _ _ (by omega) (fun j hj => by rw [hsz16] at hj; exact ⟨by omega, by omega, by omega, by omega⟩))
  -- the core and full invariant at `m4`
  have hsb' := hsbo
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have hother : ∀ b, b ≠ dw.stBid → b ≠ dw.pbufBid → b ≠ dw.headBid → b ≠ dw.prevBid →
      m4.blocks b = m.blocks b := fun b h1 h2 h3' h4 => by rw [e73 b h1 h2, hfr.1 b h1 h3' h4]
  have hroom3 : sn + 3 ≤ se := hx.2.1 sn se r7 r8
  have hdiff : ∀ bks, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bks →
      ((ss + 0 : Nat) : Int) - bks ≤ 2 ^ 30 := by
    intro bks hb
    obtain ⟨ma, hm', _, _, hI2⟩ := hx.2.2.1 ss bks sn se hss hb r7 r8
    have ema := Option.some.inj (q4.symm.trans hm')
    subst ema
    push_cast; omega
  obtain ⟨hblk3, hhb3, hhme3⟩ := hhdB3 hblkS hmbS
  obtain ⟨pblkM, hpbM, _, _, _, _⟩ := hpbR
  obtain ⟨pblk3, hpb3, hpme3⟩ := hprvB3 pblkM hpbM
  obtain ⟨d0v, hd0v⟩ : ∃ v : BitVec 16, Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat (2504 + 4 * 0)) (.int .u16) =
      some (.int .u16 v) := by
    rcases hsym7 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdt7, _⟩
    exact ⟨_, hdt7 0 (by decide)⟩
  have hcore : DeflateStateInvCoreLazy prog.tags gEnv m4 (.ptr sb soff) dw := by
    refine dbS2_coreEmitMaL0 (k := 0) (lc := ccv.toNat) (dc := 0) hinv.1
      (hother sb hsb'.1 hsb'.2.2.2.2 hsb'.2.2.2.1 hsb'.2.2.1)
      (hother _ (Ne.symm hnd.1.1) hnd.2.1.2.2 hnd.2.1.2.1 hnd.2.1.1)
      (fun pblk' hp' => by
        rw [hpbM, Option.some.injEq] at hp'; subst hp'
        exact ⟨pblk3, ep7.trans hpb3, hpme3⟩)
      (fun hblk' hh' => by
        rw [hmbS, Option.some.injEq] at hh'; subst hh'
        exact ⟨hblk3, eh7.trans hhb3, hhme3⟩)
      (fun ws hws => by
        have e := Option.some.inj (rws.symm.trans hws); subst e
        exact hnp3.congr_block ep7)
      ⟨s4, hs4, hmS.2.2.2.1.trans hk0, hmS.2.2.1.trans hrw0, by rw [hmS.1]; exact hsz0,
        by rw [hmS.2.1]; exact hal0⟩
      hF7 hml hml7 hml6_258 hms7 hpm7 hpl7 hml258
      (fun ma ws hma' hws' hc => by
        obtain ⟨_, h3'⟩ := hc
        have hlt' : ml < ml6 := Nat.lt_of_not_le (fun hle => hnp ⟨Nat.le_trans h3' hle, hle⟩)
        have := hLD ms6 hms6 h3' hlt' ws hws'
        exact dbS2_lazyDist0 hss32 (x8 rfl) this.1 this.2)
      hlk hlk7 hss hss7 r7 hsn7 r8 hroom3 (Nat.zero_le _) hdiff
      hlvl hlvl0 hpend (fun pblk hp => ?_) (by omega)
      (fun off h1 h2 ty hsz' => RV7 off ty (by omega) (fun j hj => ⟨by omega, by omega, by omega, by omega⟩))
      (fun i hi hne' => RV7 _ _ (by omega) (fun j hj => by rw [hsz16] at hj; exact ⟨by omega, by omega, by omega, by omega⟩))
      (fun i hi => RV7 _ _ (by omega) (fun j hj => by rw [hsz16] at hj; exact ⟨by omega, by omega, by omega, by omega⟩))
      ⟨_, hlslot7⟩ (by decide)
      (fun i hi hne' => RV7 _ _ (by omega) (fun j hj => by rw [hsz16] at hj; exact ⟨by omega, by omega, by omega, by omega⟩))
      (fun i hi => RV7 _ _ (by omega) (fun j hj => by rw [hsz16] at hj; exact ⟨by omega, by omega, by omega, by omega⟩))
      ⟨d0v, by simpa using hd0v⟩ hsym7 (ih' := ih3)
      (fun hs' hhs' => by have e := Option.some.inj (f3.symm.trans hhs'); subst e; exact hihlt) hih7
      (fun hs' ws' hhs' hws' => by
        have e1 := Option.some.inj (f3.symm.trans hhs'); have e2 := Option.some.inj (rws.symm.trans hws')
        subst e1 e2
        refine ⟨(dbS2_stage_vpc h hinv hlibm hlvl hlvl0 rmt f3 rws q5 q7 hlk1 q13 hFHB hins).congr_blocks eh7 ep7,
          fun i hi => ?_⟩
        obtain ⟨hv', hr', _, h2'⟩ := hHG3.2 i hi
        exact ⟨hv', by rw [readVal_eq_of_blocks_eq prog.tags eh7]; exact hr', h2'⟩)
    rw [← hpb6m, hpb, Option.some.injEq] at hp; subst hp
    refine ⟨pblk4, hpb7, hpme4.2.2.2.1, hpme4.2.2.1, hpme4.1, hpme4.2.1, fun lb hlb' j hj => ?_⟩
    have elb : lb = litBuf := Option.some.inj (hlb'.symm.trans rlb)
    subst elb
    by_cases hjs : j < sn
    · rw [hpby4 _ (by omega)]; exact pb7 j hjs
    · by_cases hj0 : j = sn
      · subst hj0; exact ⟨_, hb4.1⟩
      · by_cases hj1 : j = sn + 1
        · subst hj1; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.1⟩
        · have hj2 : j = sn + 2 := by omega
          subst hj2; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.2⟩
  have hrest : DeflateStateRestExtraLazy prog.tags m4 dw :=
    dbS2_restEmitMaL (k := 0) hinv.2 hF7 q13
      (fun hs' hhs' i hi => by
        have e := Option.some.inj (f3.symm.trans hhs'); subst e
        obtain ⟨x, hrx, hx1, hx2⟩ := hhd3 i hi
        refine ⟨x, by rw [readVal_eq_of_blocks_eq prog.tags eh7]; exact hrx, ?_⟩
        rcases hx1 with h0 | h0
        · exact Or.inl h0
        · rcases hx2 with h0' | h0'
          · exact Or.inl h0'
          · exact Or.inr ⟨by omega, h0'⟩)
      (Nat.zero_le _) hml hml7 (fun h3' => by have := hml6look h3'; omega) hlk hlk7 hss hss7 q4 hlvl hlvl0 hlf
  have hinv7 : DeflateStateInvLazy prog.tags gEnv m4 (.ptr sb soff) dw := ⟨hcore, hrest⟩
  -- the arm's `LocalEffect` and `LibGlobalsOk`
  obtain ⟨_, hhbk, hhk0, _⟩ := hinv.1.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])
  obtain ⟨_, hpvk, hpvk0, _⟩ := hinv.1.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])
  obtain ⟨_, hpbk, hpk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
  have heff7 : LocalEffect m m4 os os []
      (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid) (fun _ => False) (fun _ => False) := by
    refine dbS2_localEffect_of ?_ (fun b hb => ?_) (fun b blk hA hb => ?_) (fun b hA => ?_)
    · exact Nat.le_trans heff3.1 (Nat.le_trans hbm35.nextLe (Nat.le_trans hbm56.nextLe htbm.nextLe))
    · simp only [not_or] at hb
      obtain ⟨h1, h2, h3', h4⟩ := hb
      exact hother b h1 h2 h3' h4
    · rcases hA with rfl | rfl | rfl | rfl
      · rw [hsb0, Option.some.injEq] at hb; subst hb; exact ⟨s4, hs4, hmS⟩
      · rw [← hpb6m, hpb, Option.some.injEq] at hb; subst hb; exact ⟨pblk4, hpb7, hpme4⟩
      · rw [hmbS, Option.some.injEq] at hb; subst hb; exact ⟨hblk3, eh7.trans hhb3, hhme3⟩
      · rw [hpbM, Option.some.injEq] at hb; subst hb; exact ⟨pblk3, ep7.trans hpb3, hpme3⟩
    · rcases hA with rfl | rfl | rfl | rfl
      · rw [hsb0]; rfl
      · rw [hpbk]; rfl
      · rw [hmbS]; rfl
      · rw [hpbM]; rfl
  have hlib7 : LibGlobalsOk prog gEnv m0 os0 m4 os := by
    refine LocalEffect.to_libGlobalsOk hlibm heff7
      (fun x hm0x hne' => ⟨fun ht => touchesBlock_nil x ht, ?_, fun hf => hf⟩)
    rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
    have hro0 := hlibm.2.1.1 x blk0 hblk0 hne'
    have hinit := (hlibm.2.2.roGlobals x hm0x hne').trans hblk0
    rintro (e | e | e | e) <;> subst e
    · rw [hsb0, Option.some.injEq] at hinit; subst hinit; rw [hk0] at hro0; cases hro0.2
    · rw [hpbk, Option.some.injEq] at hinit; subst hinit; rw [hpk0] at hro0; cases hro0.2
    · rw [hhbk, Option.some.injEq] at hinit; subst hinit; rw [hhk0] at hro0; cases hro0.2
    · rw [hpvk, Option.some.injEq] at hinit; subst hinit; rw [hpvk0] at hro0; cases hro0.2
  -- the flush-site facts at `m4`
  have hsbS : m4.blocks sb = m.blocks sb := hother sb hsb'.1 hsb'.2.2.2.2 hsb'.2.2.2.1 hsb'.2.2.1
  have hzs : ∀ fld, readField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hsbS
  have hdt : ∃ dt, readIntField? prog.tags m (.ptr sb soff) "z_stream_s" "data_type" = some dt := by
    rcases hlvl_or with ⟨l, hl, hl0⟩ | hd
    · rw [hlvl, Option.some.injEq] at hl; omega
    · exact hd
  have hacc : StreamAccumulatorsInit prog.tags m (.ptr sb soff) := ⟨htiS, htoS, hinv.1.2.2.2.2.2.2.1, hdt⟩
  have hout := dbC6_comb hwrS hdisjS
  have hstatusA' := hstatusA
  have hlf' := hlf
  have hout' := hout
  refine ⟨dw, sb, soff, hstF.symm, ⟨sb, soff, nO, aO, lvl, hinv7, hlib7, ?_, hsbo, ?_, (hi7 "level" (by decide)).trans hlvl, hlvl0, ?_,
    (hF7 "pending_out" (by decide)).trans hpoS, (hnE "pending" (by decide)).trans hpend, hacc.congr_block hsbS,
    (hzs "next_out").trans r_no, by unfold readNatField? at r_ao ⊢; rw [hzs]; exact r_ao, ?_, ?_⟩, ?_, rfl, rfl⟩
  · rcases htcS with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
    exact ⟨sb, soff, sblk, rfl, hsbS.trans hsblk, hsperm, hsin, hsal⟩
  · obtain ⟨st, h1, h2⟩ := hstatusA
    exact ⟨st, (hi7 "status" (by decide)).trans h1, h2⟩
  · obtain ⟨dt, hdt'⟩ := hdt
    exact ⟨dt, by unfold readIntField? at hdt' ⊢; rw [hzs]; exact hdt'⟩
  · rcases hout with h0 | ⟨⟨ob, ooff, oblk, hnOeq, hob, hoperm, hoin⟩, hd⟩
    · exact Or.inl h0
    · subst hnOeq
      have hob_n := hd ob rfl
      simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob_n
      have hob2 : m4.blocks ob = m.blocks ob :=
        hother ob hob_n.1.1 hob_n.1.2.2.2.2 hob_n.1.2.2.2.1 hob_n.1.2.2.1
      exact Or.inr ⟨⟨ob, ooff, oblk, rfl, hob2.trans hob, hoperm, hoin⟩, hd⟩
  · obtain ⟨lf, h1, h2⟩ := hlf
    exact ⟨lf, (hi7 "last_flush" (by decide)).trans h1, h2⟩

  -- the linking facts
  have hzsN : ∀ fld, readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hsbS
  have hzsI : ∀ fld, readIntField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld =
      readIntField? prog.tags m (.ptr sb soff) "z_stream_s" fld := fun _ => readIntField?_congr_block _ hsbS
  have hwr2 : aO = 0 ∨ Writable m4 nO aO := by
    rcases hwrS with h0 | ⟨ob, ooff, oblk, hnOeq, hob, hoperm, hoin⟩
    · exact Or.inl h0
    rcases hdisjS with h0 | hdisj
    · exact Or.inl h0
    subst hnOeq
    have hob_n := hdisj ob rfl
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob_n
    exact Or.inr ⟨ob, ooff, oblk, rfl, (hother ob hob_n.1.1 hob_n.1.2.2.2.2 hob_n.1.2.2.2.1 hob_n.1.2.2.1).trans hob,
      hoperm, hoin⟩
  have hFPL : dbS2_FastPreL prog gEnv m0 os0 m4 os [.ptr dw.stBid 0, .int .i32 flush] := by
    rcases htcS with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
    refine ⟨⟨hlib7, .ptr dw.stBid 0, flush, .ptr sb soff, sb, soff, dw, nI, nO, aI, aO,
        rfl, rfl, rfl, hf0, hf5, ⟨sb, soff, sblk, rfl, hsbS.trans hsblk, hsperm, hsin, hsal⟩, hinv7,
        ?_, ?_, ?_, ?_, (hF7 "pending_out" (by decide)).trans hpoS, (hnE "pending" (by decide)).trans hpend,
        hsbo, hfresh, hm0sb, hsberr, (hzs _).trans r_ni, (hzsN _).trans r_ai, (hzs _).trans r_no,
        (hzsN _).trans r_ao, haO, hwr2, hdisjS, ?_⟩,
      .ptr dw.stBid 0, flush, lvl, rfl, (hi7 "level" (by decide)).trans hlvl, hlvl0⟩
    · obtain ⟨st, h1, h2⟩ := hstatusA'
      exact ⟨st, (hi7 "status" (by decide)).trans h1, h2⟩
    · obtain ⟨t, ht⟩ := htiS; exact ⟨t, (hzsN _).trans ht⟩
    · obtain ⟨t, ht⟩ := htoS; exact ⟨t, (hzsN _).trans ht⟩
    · rcases hlvl_or with ⟨l, hl, hl0⟩ | ⟨dt, hdt⟩
      · exact Or.inl ⟨l, (hi7 "level" (by decide)).trans hl, hl0⟩
      · exact Or.inr ⟨dt, (hzsI _).trans hdt⟩
    · rcases hin_or with h0 | ⟨⟨ib, ioff, iblk, hpi, hib, hiin, hiby⟩, hdI, hne⟩
      · exact Or.inl h0
      · subst hpi
        have hib_n := hdI ib rfl
        simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hib_n
        exact Or.inr ⟨⟨ib, ioff, iblk, rfl,
          (hother ib hib_n.1.1 hib_n.1.2.2.2.2 hib_n.1.2.2.2.1 hib_n.1.2.2.1).trans hib, hiin, hiby⟩, hdI, hne⟩
  have hlfR : ∃ lf, readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧
      -2 ≤ lf ∧ lf ≤ 5 := by
    obtain ⟨stv, hstv, _⟩ := hstatusA'
    obtain ⟨lf, hlf1, _⟩ := hlf'
    have := (hx.2.2.2.2 sn ss bsS 1 plS stv lf r7 hss q1 q4 q8 hstv hlf1).2.2.2.2.2.2.2
    exact ⟨lf, (hi7 "last_flush" (by decide)).trans hlf1, this⟩
  refine ⟨hFPL, hinv, heff7, hsbS, hF7, hss7, hlk7, hlk1, hlk32, hss32, hml7, hpl7, hma7, ⟨ms6 % 2 ^ 32, hms7,
    fun ws hws h3' => ?_⟩, fun hs ws hhs hws => ?_, hml6look,
    fun h3' => Nat.lt_of_not_le (fun hle => hnp ⟨h3', hle⟩),
    dbTF_M22.of_fields ((hi7 "level" (by decide))) ((hi7 "strategy" (by decide))) hM22, hlfR,
    (dbE_errno_ne hlibm hfresh hsberr).2, fun nO' aO' h1 h2 => ?_, hlk,
    readNatField?_of_readIntField?_nonneg q4 (by decide), ⟨lvl, hlvl, hlvl0⟩, hsn7,
    (hF7 "strm" (by decide)).trans hinv.1.2.2.2.2.2.2.2.1⟩
  · have hws' := (hnE "w_size" (by decide)).symm.trans hws
    have hlt' : ml < ml6 := Nat.lt_of_not_le (fun hle => hnp ⟨by omega, hle⟩)
    have := hLD ms6 hms6 h3' hlt' ws hws'
    simpa [show BitVec.ofNat 32 (ms6 % 2 ^ 32) = BitVec.ofNat 32 ms6 from by
      apply BitVec.eq_of_toNat_eq; simp] using this
  · have e1 := Option.some.inj (f3.symm.trans ((hnE "hash_size" (by decide)).symm.trans hhs))
    have e2 := Option.some.inj (rws.symm.trans ((hnE "w_size" (by decide)).symm.trans hws))
    subst e1 e2
    exact hHG3.1.congr_blocks eh7 ep7
  · have e1 := Option.some.inj (r_no.symm.trans h1)
    have e2 := Option.some.inj (r_ao.symm.trans h2)
    subst e1 e2
    exact hout'

end Zlib.Proof
