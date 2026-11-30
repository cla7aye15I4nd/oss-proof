import Zlib.Proof.Deflate.Blocks.Slow.Q1Ma

/-!
# `deflate_slow` lazy-literal arm: the C9 callee obligation split out (`Zlib.Proof.DeflateBlocksSlowR1`)

`dbQ1_MaContObl` (the arm after `_tr_tally_lit`) follows from
* `dbR1_C9CalleeObl` — exactly the two callee PRECONDITIONS at the `FLUSH_BLOCK_ONLY(s, 0)` call of this arm
  (`TrFlushBlockPre` at the post-tally memory, `FlushPendingPre2` after `_tr_flush_block` and the
  `block_start = strstart` write). Both require `DeflateStateInv`, which is false here (the head bucket
  written by this iteration's `INSERT_STRING` holds `strstart`; correction C9). It is discharged by a direct
  application of the relaxed-state contracts that Phase 2c will freeze;
* `dbR1_MaRestObl` — everything else: the field reads the `fbOnlyList_vc` step needs, the facts taken from the
  two callee POSTS, and the re-entry after `strstart++; lookahead--` (`dbQ1_MaIncObl`), in both `bflush`
  branches.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesBuild (BlkMut)
open Zlib.Proof.TreesTallyDetect (TwoBlkMut)

/-- `dbQ1_MaFlushObl` without the two callee preconditions. -/
def dbR1_MaFlushRest (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (K : ContPost) (r : RegEnv)
    (stBid : BlockId) (m : Mem) (os : OSState) (ss look : Nat) : Prop :=
  ∃ (winBid : BlockId) (bs : Int) (ssB : Nat),
    readIntField? prog.tags m (.ptr stBid 0) "internal_state" "block_start" = some bs ∧
    bs ≤ ssB ∧ (ssB : Int) - bs < 2 ^ 32 ∧
    readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0) ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ssB ∧
    (∃ wblk, m.blocks winBid = some wblk ∧ (0 ≤ bs → bs ≤ (wblk.size : Int))) ∧
    ∀ (bufPtr : Val) (storedLen : BitVec IntKind.u64.bits),
      (bufPtr = .null ∨ (0 ≤ bs ∧ bufPtr = .ptr winBid (Int64.ofInt bs))) →
      (storedLen.toNat : Int) = (ssB : Int) - bs →
      ∀ m1 os1, TrFlushBlockPostLazy prog gEnv m0 os0 m os
        [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 (BitVec.ofInt 32 0)] .void m1 os1 →
        ∃ sblk1 sb soff, m1.blocks stBid = some sblk1 ∧ sblk1.perm = .rw ∧ 5968 ≤ sblk1.size ∧
          sblk1.baseAddr.toNat % 8 = 0 ∧
          readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ssB ∧
          ∀ m2, BlkMut m1 m2 stBid (fun i => 152 ≤ i ∧ i < 152 + 8) →
            Sem.readVal prog.tags m2 stBid (Int64.ofNat 152) (.int .i64) =
              some (.int .i64 (BitVec.ofInt 64 ssB)) →
            readField? prog.tags m2 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
            ∀ rv m3 os3, FlushPendingPostLazy prog gEnv m0 os0 m2 os1 [.ptr sb soff] rv m3 os3 →
              dbQ1_MaIncObl prog K r stBid m3 os3 ss look

/-- `dbQ1_MaCont` with the flush branch's callee preconditions removed. -/
def dbR1_MaContRest (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (K : ContPost) (r' : RegEnv)
    (m6 : Mem) (os : OSState) (dw : DeflateWitness) (sn se ss6 look6 : Nat) : Prop :=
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
    (sn + 3 ≠ se → dbQ1_MaIncObl prog K (r'.set "bflush" (.int .i32 0) (.int .i32)) dw.stBid m4 os ss6 look6) ∧
    (sn + 3 = se →
      dbR1_MaFlushRest prog gEnv m0 os0 K (r'.set "bflush" (.int .i32 1) (.int .i32)) dw.stBid m4 os ss6 look6)

/-- Residual (own work): the arm after the tally, minus the C9 callee preconditions. -/
def dbR1_MaRestObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 m6 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ml6 : Nat) (ma6 : BitVec IntKind.i32.bits),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6 → ¬ (3 ≤ ml ∧ ml6 ≤ ml) → ma6 ≠ 0 →
    dbG7_LmDist prog m m6 stBid ss ml ml6 →
    ∀ (dw : DeflateWitness) (sn se ss6 look6 : Nat), dw.stBid = stBid → dbQ1_MaFacts prog m6 dw sn se ss6 look6 →
      dbR1_MaContRest prog gEnv m0 os0 K r' m6 os dw sn se ss6 look6

/-- C9 (waits on Phase 2c): at the lazy-literal arm's `FLUSH_BLOCK_ONLY(s, 0)` (post-tally memory `m4`, symbol
buffer full), the `_tr_flush_block` precondition holds for the call's arguments, and after its post and the
`block_start = strstart` write, the `flush_pending` precondition holds. -/
def dbR1_C9CalleeObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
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
    sn + 3 = se →
    ∀ (winBid : BlockId) (bs : Int) (ssB : Nat) (bufPtr : Val) (storedLen : BitVec IntKind.u64.bits),
      readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "block_start" = some bs →
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "window" = some (.ptr winBid 0) →
      readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strstart" = some ssB →
      (bufPtr = .null ∨ (0 ≤ bs ∧ bufPtr = .ptr winBid (Int64.ofInt bs))) →
      (storedLen.toNat : Int) = (ssB : Int) - bs →
      TrFlushBlockPreLazy prog gEnv m0 os0 m4 os
        [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 (BitVec.ofInt 32 0)] ∧
      ∀ m1 os1, TrFlushBlockPostLazy prog gEnv m0 os0 m4 os
        [.ptr dw.stBid 0, bufPtr, .int .u64 storedLen, .int .i32 (BitVec.ofInt 32 0)] .void m1 os1 →
      ∀ m2 sb soff, BlkMut m1 m2 dw.stBid (fun i => 152 ≤ i ∧ i < 152 + 8) →
        Sem.readVal prog.tags m2 dw.stBid (Int64.ofNat 152) (.int .i64) = some (.int .i64 (BitVec.ofInt 64 ssB)) →
        readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
        FlushPendingPreLazy prog gEnv m0 os0 m2 os1 [.ptr sb soff]

theorem dbR1_maCont_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (hC9 : dbR1_C9CalleeObl prog gEnv m0 os0) (hR : dbR1_MaRestObl prog gEnv m0 os0) :
    dbQ1_MaContObl prog gEnv m0 os0 := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost hnp hma hLD dw sn se ss6 look6
    hst hf m4 ccv litBuf pblk0 hlb hpb htbm hsn4 hfr hby
  obtain ⟨hNF, hFR⟩ := hR K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost hnp hma hLD
    dw sn se ss6 look6 hst hf m4 ccv litBuf pblk0 hlb hpb htbm hsn4 hfr hby
  refine ⟨hNF, fun hfull => ?_⟩
  obtain ⟨winBid, bs, ssB, hbs, hle, hlt, hwin, hssB, hwb, hk⟩ := hFR hfull
  refine ⟨winBid, bs, ssB, hbs, hle, hlt, hwin, hssB, hwb, fun bufPtr sl hb hsl => ?_⟩
  have hc := hC9 K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost hnp hma hLD
    dw sn se ss6 look6 hst hf m4 ccv litBuf pblk0 hlb hpb htbm hsn4 hfr hby hfull winBid bs ssB bufPtr sl
    hbs hwin hssB hb hsl
  refine ⟨hc.1, fun m1 os1 hp => ?_⟩
  obtain ⟨sblk1, sb, soff, a1, a2, a3, a4, a5, hk2⟩ := hk bufPtr sl hb hsl m1 os1 hp
  refine ⟨sblk1, sb, soff, a1, a2, a3, a4, a5, fun m2 hbm hrd => ?_⟩
  obtain ⟨hstrm, hk3⟩ := hk2 m2 hbm hrd
  exact ⟨hstrm, hc.2 m1 os1 hp m2 sb soff hbm hrd hstrm, hk3⟩

end Zlib.Proof
