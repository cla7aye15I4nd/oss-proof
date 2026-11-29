import Zlib.Proof.DeflateBlocksRleTallyDist2

/-!
# `deflate_rle`: `RleDistTallyVC` reduced to the `bflush` statement plus the emission glue
(`Zlib.Proof.DeflateBlocksRleTallyDist3`)

The VC of the inline `_tr_tally_dist(s, 1, match_length - MIN_MATCH, bflush)` block (both `ush` / `uch`
locals, the three `sym_buf` pushes, `dist--`, the `_length_code` / `_dist_code` table reads and the
`dyn_ltree` / `dyn_dtree` frequency increments) is proved here. What remains (`RleDistBflushVC`) is the
final `bflush = (s->sym_next == s->sym_end)` statement and re-establishing `RleDistTallied`, which needs a
`dyn_dtree`-aware variant of `deflateStateInvCore_emit` (that lemma currently frames `2504..5900`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- Narrowed: the `bflush` statement after the proved tally VC, plus the emission glue. -/
def RleDistBflushVC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (r : RegEnv) (m ma m5 : Mem) (os : OSState) (n ml : Nat) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (sb : BlockId) (soff : Int64) (dw : DeflateWitness) (litBuf sn oldL oldD : Nat),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = rleRegs0S stBid flush → s0.stack = [] →
    HuffMidS rleScratch prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    BlkMut m ma stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags ma stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ml)) →
    3 ≤ ml → ml ≤ 258 → RleRun prog.tags m stBid ml →
    stBid = dw.stBid → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lit_bufsize" = some litBuf →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "sym_next" = some sn →
    Sem.readVal prog.tags m stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldL)) →
    Sem.readVal prog.tags m stBid (Int64.ofNat (2504 + 4 * 0 + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 oldD)) →
    TwoBlkMut ma m5 stBid dw.pbufBid
      (fun i => (5900 ≤ i ∧ i < 5904) ∨ (212 + 4 * rlLIdx ml ≤ i ∧ i < 212 + 4 * rlLIdx ml + 2) ∨
        (2504 ≤ i ∧ i < 2506))
      (fun i => litBuf + sn ≤ i ∧ i < litBuf + sn + 3) →
    Sem.readVal prog.tags m5 stBid 5900 (.int .u32) = some (.int .u32 (BitVec.ofNat 32 (sn + 3))) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldL + 1))) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat (2504 + 4 * 0 + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (oldD + 1))) →
    (∀ pblk5, m5.blocks dw.pbufBid = some pblk5 →
      pblk5.bytes (litBuf + sn) = .byte (UInt8.ofNat 1) ∧ pblk5.bytes (litBuf + sn + 1) = .byte (UInt8.ofNat 0) ∧
      pblk5.bytes (litBuf + sn + 2) = .byte (UInt8.ofNat (ml - 3))) →
    (∀ sT, RleDistTallied prog gEnv m0 os0 s0 n stBid r sT → K.normal sT) →
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
      { normal := fun s' => K.normal (s'.exitBlock r.length 0),
        onBreak := fun s' => K.onBreak (s'.exitBlock r.length 0),
        onContinue := fun s' => K.onContinue (s'.exitBlock r.length 0), onReturn := K.onReturn,
        onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock r.length 0) }
      { regs := ("dist", .int .u16 (BitVec.ofNat 16 0), CTy.typedef "ush" (CTy.int IntKind.u16)) ::
          ("len", .int .u8 (BitVec.ofNat 8 (ml - 3)), CTy.typedef "uch" (CTy.int IntKind.u8)) :: r,
        stack := [], mem := m5, os := os } [rlBflushStmt]

theorem rleDistTallyVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hB : RleDistBflushVC prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    RleDistTallyVC prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K s0 r m ma os n ml stBid flush hl1 hl2 hr0 hs0 hmid hbm hrd h3 h258 hrun hN
  obtain ⟨hos, hs0', hregs, _, stBid', flush', hl1', hl2', hpre, _, _, _, _, _⟩ := id hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hs0' hregs hpre
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hdc : r.lookup "_dist_code" = none := (hregs _ (by decide)).trans (by rw [hr0]; rfl)
  have hlc : r.lookup "_length_code" = none := (hregs _ (by decide)).trans (by rw [hr0]; rfl)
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
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨litBuf, pbufSize, _, _, sn0, se0, _, _, matches0, _, _, _, pblk0,
     hlb_m, _, _, _, _, _, hsn0_m, hse0_m, _, _, _, _, _, _,
     hlb_lo, hlb_hi, _, hse_eq, _, _, _, _, _, _, _, _, hp0, hpk0, _, _, _, _, _⟩
  have hroom : sn0 + 3 ≤ se0 := hx.2.1 sn0 se0 hsn0_m hse0_m
  obtain ⟨sblk0, hsb0, hk0, _, _, _⟩ := hinv.1.2.1
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only [DeflateSymTreeInv] at hsym_inv
  rcases hsym_inv with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, _, _, hpb_s, _, _, _, _, hlt_rd0, hdt_rd0, _⟩
  rw [hlb_m, Option.some.injEq] at hlb_s; subst lb_s; rw [hsn0_m, Option.some.injEq] at hsn_s; subst sn_s
  obtain ⟨b_lc, blk_lc, _, _, _, _, _, _, _, hrd_lc⟩ := h._length_code_prop
  obtain ⟨bv_lc, _, hbv_lc_eq, hbv_lt⟩ := hrd_lc (ml - 3) (by omega)
  have hlidx_lt : rlLIdx ml < 286 := by unfold rlLIdx; rw [← hbv_lc_eq]; omega
  have hL_le := symLtreeFreq_le_bl pb_s litBuf (sn0 / 3) (rlLIdx ml)
  have hD_le := symDtreeFreq_le_bl pb_s litBuf (sn0 / 3) 0
  have hrdLm : Sem.readVal prog.tags m dw.stBid (Int64.ofNat (212 + 4 * rlLIdx ml + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pb_s litBuf (sn0 / 3) (rlLIdx ml)))) := by
    rw [Nat.add_zero]; exact hlt_rd0 _ hlidx_lt
  have hrdDm : Sem.readVal prog.tags m dw.stBid (Int64.ofNat (2504 + 4 * 0 + 0)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symDtreeFreq pb_s litBuf (sn0 / 3) 0))) := hdt_rd0 0 (by decide)
  refine rle_tally_dist_vc h hs_r hinv hbm hrd h3 h258 hsn0_m hse0_m hroom
    (fun m3 litBuf' pblk3 hlb' htbm hsn3 hp3 hb0 hb1 hb2 => ?_)
  rw [hlb_m, Option.some.injEq] at hlb'; subst litBuf'
  obtain ⟨sblkA, hsbA, hmsA, _⟩ := hbm.blkRel sblk0 hsb0
  obtain ⟨sblk3, hsb3, hms3, _⟩ := htbm.blk1Rel sblkA hsbA
  have hpA : ma.blocks dw.pbufBid = some pblk0 := (hbm.otherEq _ (Ne.symm hne)).trans hp0
  have hlibA := hbm.libGlobalsOk hsb0 hk0 hlibm
  have hlib3 := htbm.libGlobalsOk hsbA (hmsA.2.2.2.1.trans hk0) hpA hpk0 hlibA
  obtain ⟨sblkS, hsbS, hkS, hrwS, hszS, _⟩ := hinv.1.2.1
  rw [hsb0, Option.some.injEq] at hsbS; subst hsbS
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have hrd3 : ∀ off, off + 2 ≤ 5900 → 164 ≤ off →
      Sem.readVal prog.tags m3 dw.stBid (Int64.ofNat off) (.int .u16) =
        Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) (.int .u16) := fun off h1 h2 => by
    rw [htbm.readVal1_nat_unchanged hsbA (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      hbm.readVal_nat_unchanged hsb0 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
  refine rle_tally_dist_tail_vc h hlib3 hs_r hdc hlc hsb3 (hms3.2.2.2.1.trans (hmsA.2.2.2.1.trans hk0))
    (hms3.2.2.1.trans (hmsA.2.2.1.trans hrwS)) (by rw [hms3.1, hmsA.1]; exact hszS)
    (by rw [hms3.2.2.2.2, hmsA.2.2.2.2]; exact hba0) h3 h258
    ((hrd3 _ (by omega) (by omega)).trans hrdLm) (by omega)
    ((hrd3 _ (by omega) (by omega)).trans hrdDm) (by omega) (fun m5 hbm35 hrdL5 hrdD5 => ?_)
  refine hB K s0 r m ma m5 os n ml dw.stBid flush sb soff dw litBuf sn0 _ _ hl1 hl2 hr0 hs0 hmid hbm hrd h3 h258
    hrun rfl hinv hlb_m hsn0_m hrdLm hrdDm ((htbm.trans (TwoBlkMut.of_blkMut1 hne hbm35)).mono
      (fun i hi => by rcases hi with hi | hi | hi <;> omega)
      (fun i hi => by rcases hi with hi | hi; exact hi; exact hi.elim)) ?_ hrdL5 hrdD5 ?_ hN
  · rw [hbm35.readVal_unchanged hsb3 (fun j hj => by
      rw [sizeofTy_int] at hj; rw [show (5900 : Int64).toInt.toNat = 5900 from rfl]
      dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hsn3
  · intro pblk5 hp5
    rw [hbm35.otherEq _ (Ne.symm hne), hp3, Option.some.injEq] at hp5; subst hp5
    exact ⟨hb0, hb1, hb2⟩

/-- `deflate_rle` with the finished callees; only the `bflush` statement + emission glue of the
match arm remains. -/
noncomputable def deflateRleSpec_closedAll9 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (hB : RleDistBflushVC prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (FrozenDeflateBlockPost prog gEnv m0 os0) :=
  deflateRleSpec_closedAll8 h userExt hHdrSmall (rleDistTallyVC_of h userExt _ _ _ _ hB)

end Zlib.Proof
