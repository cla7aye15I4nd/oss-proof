import Zlib.Proof.Deflate.Blocks.Slow.S2Fl
import Zlib.Proof.Deflate.Blocks.Slow.Q1Ma

/-!
# `deflate_slow` lazy-literal arm, `bflush = 0`: plumbing (`Zlib.Proof.DeflateBlocksSlowS2Ma`)

After `_tr_tally_lit` with room left (`sym_next + 3 ≠ sym_end`), the arm runs `strstart++; lookahead--;
if (s->strm->avail_out == 0) return need_more;`. `dbQ1_MaIncObl` (what `dbR1_MaContRest` asks in that
branch) is proved here (`dbS2_maNoFlush_of`) from the memory-level obligation `dbS2_MaNoFlushMemObl`
(at the memory `m7` after the two writes: the `DeflateBlockStep` from the loop-head memory, the slow
precondition `DeflateSlowPre2`, and the strictly smaller `lookahead`). The need_more return uses
`dbS2_blockPost_refl0` (`blockPost_refl_of_step` for `r = 0` without the finish clause: the lazy state keeps
`match_available = 1`).

Note for the memory obligation: its window clause needs, when `3 ≤ match_length` at `m7`, the lazy distance
`1 ≤ (strstart + 1) - 1 - match_start ≤ w_size - 262` for the `longest_match` result, which
`dbP6_SlowPostLm` does not record (the else arm's chain `dbG2_SlowElseChainW` does).
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

/-- A `need_more` return (`r = 0`) right after a step that left `avail_out = 0` (no finish clause). -/
theorem dbS2_blockPost_refl0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m3 : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hstep : DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m3)
    (hao : ∃ sb soff, readField? prog.tags m3 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some 0)
    (hslkX : ∀ dw : DeflateWitness, dw.stBid = stBid → dbN1_RestSlackO prog.tags m3 dw) :
    dbA1_FrozenBlockPostO prog gEnv m0 os0 m3 os [.ptr stBid 0, .int .i32 flush] (.int .u32 0) m3 os := by
  refine ⟨?_, fun h => absurd h (by decide), by
    obtain ⟨sb, soff, hs, h0⟩ := hao
    exact dbP1x_Y_mk hs (fun h => by rcases h with h | h <;> exact absurd h (by decide))
      (fun _ aO' _ h1 _ hne => absurd (Option.some.inj (h1.symm.trans h0)) hne) rfl⟩
  rcases hstep with ⟨hlib3, flush', sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', hargs, hinv0, hinv1, _, _,
    _, _, _, _, s_ni1, s_ai1, s_no1, s_ao1, -⟩
  have hA : stBid = dw.stBid ∧ flush = flush' := by
    simp only [List.cons.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hargs
    exact hargs
  obtain ⟨hA1, hA2⟩ := hA
  subst stBid flush'
  obtain ⟨sb', soff', hst', hao'⟩ := hao
  have es := hinv1.1.2.2.2.2.2.2.2.1.symm.trans hst'
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨rfl, rfl⟩ := es
  have ea : aO' = 0 := Option.some.inj (s_ao1.symm.trans hao')
  subst ea
  rcases hinv1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10, w11, w12, w13, w14, w15, _hh,
    bsS, mlS, pmS, maS, ssS, msS, lkS, plS, mcS, mlzS, gmS, nmS, insS, slS, hwS, wblk,
    q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, wb, wbytes⟩
  obtain ⟨_, _, _, pdS, _, _, _, _, _, _, _, _, _, _, _, _, _, rpd, _⟩ :=
    hinv1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmav : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "match_available" = some maS.toNat :=
    readNatField?_of_readIntField?_nonneg q4 (by omega)
  exact deflateBlockPost_refl hlib3 hinv1 s_ni1 s_ai1 s_no1 s_ao1 q7 hmav rpd (hslk := hslkX dw rfl)
    (by decide)
    (fun h => by rcases h with h | h <;> exact absurd h (by decide))
    (fun h => absurd h (by decide))
    (fun h => absurd h (by decide))
    (fun h => by rcases h with h | h <;> exact absurd h (by decide))
    (fun _ => Or.inl rfl)

/-- The memory-level facts after `strstart++; lookahead--` (memory `m7`), relative to the loop-head memory `m`. -/
def dbS2_MaEmit (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m m7 : Mem) (os : OSState)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look : Nat) : Prop :=
  DeflateBlockStep prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] m7 ∧
  DeflateSlowPre2 prog gEnv m0 os0 m7 os [.ptr stBid 0, .int .i32 flush] ∧
  ∃ l7, readNatField? prog.tags m7 (.ptr stBid 0) "internal_state" "lookahead" = some l7 ∧ l7 < look

/-- The memory-level obligation of the lazy-literal arm's `bflush = 0` branch. -/
def dbS2_MaNoFlushMemObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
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
    sn + 3 ≠ se →
    ∀ m7, BlkMut m4 m7 stBid (fun i => (172 ≤ i ∧ i < 176) ∨ (180 ≤ i ∧ i < 184)) →
      Sem.readVal prog.tags m7 stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (ss6 + 1))) →
      Sem.readVal prog.tags m7 stBid (Int64.ofNat 180) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (look6 - 1))) →
      dbS2_MaEmit prog gEnv m0 os0 m m7 os stBid flush look

/-- The `bflush = 0` branch of `dbR1_MaContRest` (i.e. `dbQ1_MaIncObl`) from the memory-level obligation. -/
theorem dbS2_maNoFlush_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hM : dbS2_MaNoFlushMemObl prog gEnv m0 os0) :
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
      sn + 3 ≠ se →
      dbQ1_MaIncObl prog K (r'.set "bflush" (.int .i32 0) (.int .i32)) dw.stBid m4 os ss6 look6 := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost hnp hma hLD dw sn se ss6 look6
    hst hf m4 ccv litBuf pblk0 hlb hpb htbm hsn4 hfr hby hroom
  have hok := internalStateLayoutOK_of_init h
  have hk := hM K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost hnp hma hLD dw sn se ss6
    look6 hst hf m4 ccv litBuf pblk0 hlb hpb htbm hsn4 hfr hby hroom
  obtain ⟨_, _, sblk0, _, _, _, hsb0, hrw0, hsz0, hba0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hss6, hlk6, _, _⟩ := hf
  subst hst
  obtain ⟨hl1, hl2, hr0, hs0, _, hmid, hlk, _, _, _, _, _, hhh, hr', _, _, _, _, hKN, _, _, hKR⟩ := hctx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hlkrv6, hlk1, hlk32⟩ := hpost
  obtain ⟨hos, _, hregs, ⟨vb0, hbfr⟩, stB, flB, hl1', hl2', hpreM, hcomp, _, hmeas, _, hty, _⟩ := hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hregs hpreM hcomp hmeas
  subst hos
  -- the `m4` facts
  obtain ⟨sblk4, hsb4, hms4, _⟩ := htbm.blk1Rel sblk0 hsb0
  obtain ⟨hss32, hss_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
    (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hss6
  obtain ⟨hlk6_32, hlk_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
    (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hlk6
  have hss6rv : Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ss6)) := by simpa [Sem.readVal, CTy.unqual] using hss_t
  have hlk6rv : Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look6)) := by simpa [Sem.readVal, CTy.unqual] using hlk_t
  have elk : look6 = look := by
    rw [hlkrv6] at hlk6rv
    have := congrArg BitVec.toNat (eq_of_heq (Val.int.inj (Option.some.inj hlk6rv)).2)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlk32, Nat.mod_eq_of_lt hlk6_32] at this
    exact this.symm
  subst elk
  have hss4 : Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ss6)) := by
    rw [htbm.readVal1_nat_unchanged hsb0 (by omega) (fun j hj => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj
      rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega)]
    exact hss6rv
  have hlk4 : Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look6)) := by
    rw [htbm.readVal1_nat_unchanged hsb0 (by omega) (fun j hj => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj
      rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega)]
    exact hlkrv6
  refine ⟨⟨sblk4, hsb4, hms4.2.2.1.trans hrw0, hms4.1.symm ▸ hsz0, hms4.2.2.2.2.symm ▸ hba0⟩, hss4, hlk4, hlk1,
    hlk32, fun m7 hbm7 hrd172 hrd180 => ?_⟩
  obtain ⟨hstep, hpre7, l7, hl7, hl7lt⟩ := hk m7 hbm7 hrd172 hrd180
  -- registers
  have hs_r : r.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hs_r' : r'.lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) := (hr' "s" (by decide)).trans hs_r
  have hXs : (r'.set "bflush" (.int .i32 0) (.int .i32)).lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) :=
    (RegEnv.lookup_set_ne _ _ _ (by decide)).trans hs_r'
  have hbf_r' : ∃ vb, r'.lookup "bflush" = some (vb, .int .i32) :=
    ⟨vb0, (hr' _ (by decide)).trans hbfr⟩
  obtain ⟨vb, hbf_r'⟩ := hbf_r'
  have hXbf : (r'.set "bflush" (.int .i32 0) (.int .i32)).lookup "bflush" = some (.int .i32 0, .int .i32) :=
    RegEnv.lookup_set_eq _ hbf_r'
  -- the exit facts at `m7`
  have hstep0 := hstep
  rcases hstep0 with ⟨_, flush', sb, soff, dw', nI, nI', nO, nO', aI, aI', aO, aO', hargs, _, hinv1, _, _,
    _, _, _, _, _, _, _, s_ao1, -⟩
  have e : dw'.stBid = dw.stBid := by
    have := (List.cons.inj hargs).1; injection this with e1; exact e1.symm
  have hstrm7 : readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) := by
    rw [← e]; exact hinv1.1.2.2.2.2.2.2.2.1
  refine ⟨sb, soff, aO', hstrm7, s_ao1, fun hpos => ?_, fun hz => ?_⟩
  · refine hKN _ ?_ ⟨rfl, hs0.symm, fun x hx => ?_, ⟨_, hXbf⟩, dw.stBid, flush, hl1, hl2, hpre7,
      slowBlockPostComposes_step hcomp hpreM hstep, rfl, ?_, ?_⟩
    · rw [← hmeas]; exact dbS2_meas_lt hs_r hXs hstep hlk hl7 hl7lt
    · have h2 : x ≠ "bflush" := fun e => hx (by rw [e]; decide)
      have h1 : x ≠ "hash_head" := fun e => hx (by rw [e]; decide)
      rw [RegEnv.lookup_set_ne _ _ _ (Ne.symm h2), hr' x h1, hregs x hx]
    · intro x hx
      simp only [fastScratch, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨_, _, .undef, hXbf, by rw [hr0]; rfl⟩
      · exact ⟨_, _, .undef, (RegEnv.lookup_set_ne _ _ _ (by decide)).trans hhh, by rw [hr0]; rfl⟩
    · intro sb' soff' dw2 hst2 hinv2
      obtain ⟨⟨_, sP, fl, lv, ha, hlv, hlv0⟩, _⟩ := hpre7
      obtain ⟨rfl, -⟩ := List.cons.inj ha
      rw [← hst2] at hlv
      exact ⟨slowLazyExtra_of_inv hinv2, dbA2_fhb_of_inv hinv2 hlv (by omega)⟩
  · rw [hz] at s_ao1
    exact hKR _ _ _ (slowBlockPostComposes_step hcomp hpreM hstep _ _ _
      (dbS2_blockPost_refl0 hstep ⟨sb, soff, hstrm7, s_ao1⟩ (dbD1_slack_of_spre2 hpre7)))

end Zlib.Proof
