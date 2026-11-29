import Zlib.Proof.DeflateBlocksSlowPrevArm
import Zlib.Proof.DeflateBlocksSlowLmFacts

/-!
# `deflate_slow` "previous match was better" arm: the entry facts (`Zlib.Proof.DeflateBlocksSlowPrevFacts`)

Proves `dbG4_PrevFactsObl` by frame transport from the pre-insert invariant, under one named premise:
`dbG4_DistClause` (M22), the Nat-form distance `prev_match + 2 ≤ strstart ∧ strstart − 1 − prev_match ≤ 32768`
for a pending match (the invariant only states the `uInt` wrap-around distance, which does not exclude
`match_start ≥ strstart` with a huge `match_start`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- M22 (named premise): a pending match's `match_start` lies strictly below `strstart − 1`. -/
def dbG4_DistClause (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv : Nat),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv → 3 ≤ ml →
    (ms < 2 ^ 32 ∧ 1 ≤ dbK4_ud ss ms) ∧ dbK4_ud ss ms ≤ 32768

theorem dbG4_prevFacts_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hDist : dbG4_DistClause prog gEnv m0 os0) :
    dbG4_PrevFactsObl prog gEnv m0 os0 := by
  intro K L s0 r r' m m3 m5 m6 os n stBid flush look ss ml ms hv ml6 ma6 hctx hpost h3 hle
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hd1, hd2⟩ := hDist K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hctx h3
  have hd0 : 1 ≤ dbK4_ud ss ms := hd1.2
  have hdc30 : fdDCode (dbK4_ud ss ms) < 30 := fdDCode_lt h hd0 hd2
  obtain ⟨sbC, soffC, dwC, sblkC, s5C, hstC, hinvC, hsb0C, hs5C, hmeC, _, hrfC, hrvC⟩ := dbC3_ctx_frame h hctx
  obtain ⟨hl1, hl2, hr0, _, _, hmid, hlkC, hssC, hmlC, hmsC, hins, _, hhh', hr'r, hbm35, hrd184, hrd164, hrd160, _⟩ :=
    hctx
  obtain ⟨hbm56, _, _, _, _, h258', _⟩ := hpost
  obtain ⟨hos, hs0, hregs, ⟨vbf, hbf⟩, stBid', flush', hl1', hl2', hpre, _⟩ := id hmid
  rw [hl1] at hl1'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hl1'
  subst hl1'
  dsimp only at hos hs0 hregs hbf hpre
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _⟩, _⟩, stB3, fl3, hargs3, hx⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, _⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  -- other blocks and LibGlobalsOk through the insertion `m → m3`
  have hfr : (∀ b, b ≠ dw.stBid → b ≠ dw.headBid → b ≠ dw.prevBid → m3.blocks b = m.blocks b) ∧
      LibGlobalsOk prog gEnv m0 os0 m3 os ∧
      (∃ s3, m3.blocks dw.stBid = some s3 ∧ BlockMetaEq sblk0 s3) := by
    rcases hins with ⟨_, rfl, rfl⟩ | ⟨_, oldHv, hhv, hpostI⟩
    · exact ⟨fun _ _ _ _ => rfl, hlibm, sblk0, hsb0, BlockMetaEq.refl _⟩
    obtain ⟨wm, hm, pb, hb, pblk, hblk, W, I, m1, m2, blkP, blkH, hwm, hhm, hpv, hhd, hpb, hhb, hW, hbm, hrd1, hold,
      hI, hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH, hrdH, hothH⟩ := hpostI
    rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r6', hpbR, _, _, hhash, _⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f6', hmbS, k1, _⟩ := hhash
    have epb : pb = dw.prevBid := by
      have := Option.some.inj (hpv.symm.trans r6'); injection this
    have ehb : hb = dw.headBid := by
      have := Option.some.inj (hhd.symm.trans f6'); injection this
    subst epb ehb
    have hne_sp : dw.stBid ≠ dw.prevBid := hnd.1.2.1
    have hne_sh : dw.stBid ≠ dw.headBid := hnd.1.2.2.1
    have hne_ph : dw.prevBid ≠ dw.headBid := hnd.2.2.1.1
    obtain ⟨pblkR, hpbR', hpkR, _⟩ := hpbR
    have hlib1 := hbm.libGlobalsOk hsb0 hk0 hlibm
    have hpv10 : m1.blocks dw.prevBid = m.blocks dw.prevBid := hbm.otherEq _ (Ne.symm hne_sp)
    have hhd21 : m2.blocks dw.headBid = m1.blocks dw.headBid := hmmP.2.1 _ (Ne.symm hne_ph)
    have hhd10 : m1.blocks dw.headBid = m.blocks dw.headBid := hbm.otherEq _ (Ne.symm hne_sh)
    have hlib2 := (dbB1_mmr_blkMut hmmP).libGlobalsOk (by rw [hpv10]; exact hpbR') hpkR hlib1
    have hlib3 := (dbB1_mmr_blkMut hmmH).libGlobalsOk (by rw [hhd21, hhd10]; exact hmbS) k1 hlib2
    obtain ⟨s1, hs1, hme, _⟩ := hbm.blkRel sblk0 hsb0
    exact ⟨fun b h1 h2 h3' => (hmmH.2.1 b h2).trans ((hmmP.2.1 b h3').trans (hbm.otherEq b h1)), hlib3,
      s1, (hmmH.2.1 _ hne_sh).trans ((hmmP.2.1 _ hne_sp).trans hs1), hme⟩
  obtain ⟨hoth3, hlib3, s3, hs3, hme3⟩ := hfr
  obtain ⟨s5, hs5, hme5, _⟩ := hbm35.blkRel s3 hs3
  obtain ⟨s6, hs6, hme6, _⟩ := hbm56.blkRel s5 hs5
  have hlib5 := hbm35.libGlobalsOk hs3 (hme3.2.2.2.1.trans hk0) hlib3
  have hlib6 := hbm56.libGlobalsOk hs5 (hme5.2.2.2.1.trans (hme3.2.2.2.1.trans hk0)) hlib5
  -- raw reads at `m6` vs `m`
  have hraw : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 →
      (∀ j < sizeofTy prog.tags ty, ¬ ((128 ≤ off + j ∧ off + j < 132) ∨ (160 ≤ off + j ∧ off + j < 168) ∨
        (184 ≤ off + j ∧ off + j < 188) ∨ (176 ≤ off + j ∧ off + j < 180))) →
      Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty := by
    intro off ty hlt hd
    have hstC' : dw.stBid = dwC.stBid := hstC
    rw [hbm56.readVal_nat_unchanged hs5 hlt (fun j hj hP => hd j hj (by
      rcases hP with h1 | h1
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inr h1))))]
    exact hrvC off ty hlt (fun j hj hP => hd j hj (by
      rcases hP with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))))
  -- the pending conjunct at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨litBuf, pbufSize, _, _, sn0, se0, _, _, _, _, _, _, pblk0,
     hlb_m, _, _, _, _, hsymBuf_f, hsn0_m, hse0_m, _, _, _, _, _, _,
     _, hlb_hi, hpbsz_eq, hse_eq, _, _, _, _, _, _, _, _, hp0, hpk0, hprw0, hpsz0, _, _, _⟩
  have hroom : sn0 + 3 ≤ se0 := hx.2.1 sn0 se0 hsn0_m hse0_m
  obtain ⟨hsn32', hsn_rd0_t⟩ := readVal_u32_of_readNatField?_schema hok rfl fd_sym_next rfl hsn0_m
  obtain ⟨hse32', hse_rd0_t⟩ := readVal_u32_of_readNatField?_schema hok rfl fd_sym_end rfl hse0_m
  have hsymBuf_rd0 : Sem.readVal prog.tags m dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat litBuf)) := by
    simpa using readVal_of_readField?_schema hok rfl fd_sym_buf hsymBuf_f
  have hsn_rd0 : Sem.readVal prog.tags m dw.stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 sn0)) := by
    simpa [Sem.readVal, CTy.unqual] using hsn_rd0_t
  have hse_rd0 : Sem.readVal prog.tags m dw.stBid 5904 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 se0)) := by
    simpa [Sem.readVal, CTy.unqual] using hse_rd0_t
  -- the symbol-tree reads
  have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only [DeflateSymTreeInv] at hsym_inv
  rcases hsym_inv with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, _, _, hpb_s, _, _, _, _, hlt_rd0, hdt_rd0, _⟩
  rw [hlb_m, Option.some.injEq] at hlb_s; subst lb_s; rw [hsn0_m, Option.some.injEq] at hsn_s; subst sn_s
  rw [hp0, Option.some.injEq] at hpb_s; subst pb_s
  have hlidx : rlLIdx ml < 286 := by
    obtain ⟨b_lc, blk_lc, _, _, _, _, _, _, _, hrd_lc⟩ := h._length_code_prop
    obtain ⟨bv_lc, _, hbv_lc_eq, hbv_lt⟩ := hrd_lc (ml - 3) (by omega)
    unfold rlLIdx; rw [← hbv_lc_eq]; omega
  have hL_le := symLtreeFreq_le_bl pblk0 litBuf (sn0 / 3) (rlLIdx ml)
  have hD_le := symDtreeFreq_le_bl pblk0 litBuf (sn0 / 3) (fdDCode (dbK4_ud ss ms))
  -- reads at m
  have hss32 : ss < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hssC).1
  have hlk32 : look < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hlkC).1
  have hms32 : ms < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"match_start", 176, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hmsC).1
  obtain ⟨_, hss_rd_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hssC
  obtain ⟨_, hlk_rd_t⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hlkC
  have hss6 : Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat 172) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ss)) := by
    rw [hraw 172 _ (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    simpa [Sem.readVal, CTy.unqual] using hss_rd_t
  have hlk6 : Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat 180) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 look)) := by
    rw [hraw 180 _ (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    simpa [Sem.readVal, CTy.unqual] using hlk_rd_t
  have hpl6 : Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat 184) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml)) := by
    rw [hbm56.readVal_nat_unchanged hs5 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hrd184
  have hpm6 : Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat 164) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ms)) := by
    rw [hbm56.readVal_nat_unchanged hs5 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hrd164
  have rf : ∀ (fld : String) (off : Nat) (v : Nat),
      internalStateSchema.field? fld = some ⟨fld, off, .typedef "uInt" (.int .u32), 4, 4⟩ →
      Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat off) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 v)) →
      v < 2 ^ 32 →
      readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld = some (.int .u32 (BitVec.ofNat 32 v)) := by
    intro fld off v hf hrv hv
    exact (readField?_u32_of_readNatField?_bl hok rfl hf rfl
      (readNatField?_of_readVal_u32_bl hok hf rfl hrv hv)).2
  have r_pm : readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "prev_match" =
      some (.int .u32 (BitVec.ofNat 32 ms)) :=
    (readField?_u32_of_readNatField?_bl hok rfl (fd := ⟨"prev_match", 164, .typedef "IPos" (.int .u32), 4, 4⟩)
      (by deflate_schema_field_tac) rfl
      (dbG2_readNat_ipos hok (fld := "prev_match") (fd := ⟨"prev_match", 164, .typedef "IPos" (.int .u32), 4, 4⟩)
        (by deflate_schema_field_tac) rfl hpm6 hms32)).2
  -- registers
  have hrl : ∀ x, x ≠ "hash_head" → x ∉ fastScratch → r'.lookup x = s0.regs.lookup x := fun x h1 h2 =>
    (hr'r x h1).trans (hregs x h2)
  refine ⟨dw.pbufBid, ms, sn0, se0, litBuf,
    symLtreeFreq pblk0 litBuf (sn0 / 3) (rlLIdx ml), symDtreeFreq pblk0 litBuf (sn0 / 3) (fdDCode (dbK4_ud ss ms)),
    hlib6, (hrl "s" (by decide) (by decide)).trans hl1,
    (hrl _ (by decide) (by decide)).trans (by rw [hr0]; rfl),
    (hrl _ (by decide) (by decide)).trans (by rw [hr0]; rfl),
    ⟨vbf, (hr'r "bflush" (by decide)).trans hbf⟩,
    rf "prev_length" 184 ml (by deflate_schema_field_tac) hpl6 (by omega),
    rf "strstart" 172 ss (by deflate_schema_field_tac) hss6 hss32,
    r_pm,
    rf "lookahead" 180 look (by deflate_schema_field_tac) hlk6 hlk32,
    h3, h258', hss32, hlk32, hd1, hd2, hse32', hne,
    ⟨s6, hs6, hme6.2.2.2.1.trans (hme5.2.2.2.1.trans (hme3.2.2.2.1.trans hk0)),
      hme6.2.2.1.trans (hme5.2.2.1.trans (hme3.2.2.1.trans hrw0)),
      by rw [hme6.1, hme5.1, hme3.1]; exact hsz0,
      by rw [hme6.2.2.2.2, hme5.2.2.2.2, hme3.2.2.2.2]; exact hba0⟩,
    ⟨pblk0, ?_, hpk0, hprw0, by omega⟩, by omega, by omega, ?_, ?_, ?_, ?_, by omega, ?_, by omega⟩
  · rw [hbm56.otherEq _ (Ne.symm hne), hbm35.otherEq _ (Ne.symm hne),
      hoth3 _ (Ne.symm hne) (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2)]
    exact hp0
  · rw [show (5888 : Int64) = Int64.ofNat 5888 from rfl, hraw 5888 _ (by omega) (fun j hj hP => by
      rw [sizeofTy_ptr] at hj; omega)]
    exact hsymBuf_rd0
  · rw [show (5900 : Int64) = Int64.ofNat 5900 from rfl, hraw 5900 _ (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hsn_rd0
  · rw [show (5904 : Int64) = Int64.ofNat 5904 from rfl, hraw 5904 _ (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hse_rd0
  · rw [hraw _ _ (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega), Nat.add_zero]
    exact hlt_rd0 _ hlidx
  · rw [hraw _ _ (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega), Nat.add_zero]
    exact hdt_rd0 _ hdc30

end Zlib.Proof
