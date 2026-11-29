import Zlib.Proof.DeflateBlocksFastAfterIns
import Zlib.Proof.DeflateBlocksFastLit
import Zlib.Proof.DeflateBlocksHuffTallyF
import Zlib.Proof.DeflateBlocksEmitIns
import Zlib.Proof.DeflateBlocksEmitStepI
import Zlib.Proof.DeflateFillWindowInsData

/-!
# `deflate_fast`: the literal arm after `INSERT_STRING` (`Zlib.Proof.DeflateBlocksFastLitIns`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem fastLitIns_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) :
    FastLitInsVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K s0 r m os n stBid flush lookC ssC oldHv m3 mlv hctx hrdA hmlv2 hN
  obtain ⟨hl1, hl2, _, _, hmid, hhh, hlkC, h3, hssC, hpost⟩ := hctx
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hos, hs0, hregs, ⟨vbf, hbf⟩, stBid', flush', hl1', hl2', hpre, hcomp, ⟨look, hlk, hlk1⟩, hmeas, _, htyM, hgM⟩ := id hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hs0 hregs hbf hpre hcomp hlk hmeas
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hs_r0 := hs_r
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, hstatusA2, _, _, _, _, hpend, hsb, _, _, _, _, r_ai, _, _, _, _, _, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩,
      stB3, fl3, hargs3, hx⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have e3 := (List.cons.inj hargs3).1
  injection e3 with e3a _
  subst e3a
  obtain ⟨rfl, -⟩ := List.cons.inj hargs2
  -- reads at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      bsS, mlS, _, maS, ssS, _, lkS, _, _, _, _, _, insS, _, _, _, q1, q2, _, q4, q5, _, q7, _, _, _, _, _, q13, _⟩
  have e7 : lkS = look := Option.some.inj (q7.symm.trans hlk)
  subst lkS
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lbS, _, _, _, snS, seS, _, _, _, _, _, _, pblkS,
      rlb, _, _, _, _, _, r7, r8, _, _, _, _, _, _, k1, _, _, k4, k5, _, _, _, _, _, _, _,
      pb1, _, _, _, _, _, pb7⟩
  obtain ⟨sblk0, hsb0, hk0, hrw0, hsz0, hal0⟩ := hinv.1.2.1
  have hba0 : sblk0.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb0 (DeflateStateInvCore.to_structAt_empty h hinv.1).toTypedCell
  have hroom : snS + 3 ≤ seS := hx.2.1 snS seS r7 r8
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb' := hsb
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb'
  have ess : ssS = ssC := Option.some.inj (q5.symm.trans hssC)
  subst ess
  have h3' : 3 ≤ look := by have := Option.some.inj (hlkC.symm.trans hlk); omega
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlushS, levelS, strategyS, _, _, _, r3l, r5l, _, _, r6l, _, _⟩
  have hins0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "insert" = some 0 := by
    have := (hinv.2.1.2.2 mlS maS look levelS strategyS lastFlushS bsS ssS insS q2 q4 q7 r5l r6l r3l q1 q5 q13).2.2 h3'
    rw [← this]; exact q13
  have hpostK := hpost
  have hss16K : ssS < 65536 := by
    obtain ⟨wbits, wsize, _, winSize, _, _, _, _, _, w6, w7, _, w9, _, _, _, _, _, _, _, _, _, _, _, ssX, _, lkX,
      _, _, _, _, _, _, _, _, _, _, _, _, _, q5', _, q7', _, _, _, _, _, _, _, _, _, e2', _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e5' : ssX = ssS := Option.some.inj (q5'.symm.trans q5)
    have e7' : lkX = look := Option.some.inj (q7'.symm.trans hlk)
    have hpw : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) w6
    omega
  -- the insertion frame `m → m3`
  obtain ⟨wm, hm, pb, hb, pblk, hblk, W, I, m1, m2, blkP, blkH, hwm, hhm, hpv, hhd, hpb, hhb, hW, hbm, hrd1, hold, hI,
    hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH, hrdH, hothH⟩ := hpost
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, _, rws, rwm, _, _, wb2, wb3, wb4, _,
    _, _, r6', hpbR, _, hpnp, hhash, _⟩
  obtain ⟨ihS, hbits, hsS, hmS, hshS, hblkS, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f6', hmbS, k1, k2, k3,
    k4, k5, _⟩ := hhash
  have epb : pb = dw.prevBid := by
    have := Option.some.inj (hpv.symm.trans r6'); injection this
  have ehb : hb = dw.headBid := by
    have := Option.some.inj (hhd.symm.trans f6'); injection this
  subst epb ehb
  have ehblk : hblkS = hblk := Option.some.inj (hmbS.symm.trans hhb)
  subst hblkS
  have ewm : wmask = wm := Option.some.inj (rwm.symm.trans hwm)
  have ehm : hmS = hm := Option.some.inj (f4.symm.trans hhm)
  subst ewm ehm
  obtain ⟨pblkR, hpbR', _, _, hpszR, _⟩ := hpbR
  rw [hpb, Option.some.injEq] at hpbR'; subst hpbR'
  have hpw2 : 0 < 2 ^ hbits := Nat.two_pow_pos _
  have hpw1 : 0 < 2 ^ wbits := Nat.two_pow_pos _
  have hpwb : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) wb2
  have hne_sp : dw.stBid ≠ dw.prevBid := hnd.1.2.1
  have hne_sh : dw.stBid ≠ dw.headBid := hnd.1.2.2.1
  have hne_ph : dw.prevBid ≠ dw.headBid := hnd.2.2.1.1
  have hfr : FastInsFrame m m3 dw := by
    refine ⟨fun b h1 h2 h3 => (hmmH.2.1 b h2).trans ((hmmP.2.1 b h3).trans (hbm.otherEq b h1)), fun s0' hs0' => ?_⟩
    obtain ⟨s1, hs1, hme, hby⟩ := hbm.blkRel s0' hs0'
    exact ⟨s1, (hmmH.2.1 _ hne_sh).trans ((hmmP.2.1 _ hne_sp).trans hs1), hme, fun i hi => hby i hi⟩
  obtain ⟨sA, hsA, hmA, _⟩ := hfr.2 sblk0 hsb0
  have hrfA : ∀ fld, fld ≠ "ins_h" →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    hfr.readField?_st hok hcs hsb0 (fif_field_untouched hf)
  have hrdAm : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 mlv)) := by
    rw [← hfr.readVal_st hsb0 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]; exact hrdA
  have hmlm := readNatField?_of_readVal_u32_bl hok (fld := "match_length") (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩)
    rfl rfl hrdAm (by omega)
  have hnA : ∀ fld, fld ≠ "ins_h" →
      readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrfA fld hf]
  -- registers after `hash_head = …`
  have hs_rH : (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup "s" =
      some (.ptr dw.stBid 0, huffSPtrTy) := (RegEnv.lookup_set_ne r _ _ (by decide)).trans hs_r0
  have hbfH : (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup "bflush" =
      some (vbf, .int .i32) := (RegEnv.lookup_set_ne r _ _ (by decide)).trans hbf
  have htyH : ScratchTyped fastScratch s0
      { regs := RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy, stack := [], mem := m3, os := os } :=
    scratchTyped_set htyM hhh
  have hregsH : ∀ x, x ∉ fastScratch →
      (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup x = s0.regs.lookup x := fun x hx' =>
    (RegEnv.lookup_set_ne r _ _ (fun e => hx' (by rw [← e]; decide))).trans (hregs x hx')
  have hlenH : (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).length = r.length := by simp
  generalize hrH : RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy = rH at hs_rH hbfH htyH hregsH hlenH ⊢
  -- the inline tally
  rw [vcStmtListGen_cons_mk]
  refine huff_tally_vcF h hs_rH hinv hfr r7 r8 hroom q5 hlk hlk1
    (fun m4 ccv litBuf pblk0 hlb hpb0 htbm hsn4 hfreq4 hbytes4 => ?_)
  -- `bflush = (s->sym_next == s->sym_end)`
  have hbf' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: rH) "bflush" =
      some (vbf, .int .i32) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hbfH
  have hs_r' : RegEnv.lookup (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: rH) "s" =
      some (.ptr dw.stBid 0, huffSPtrTy) := by
    simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, Bool.false_eq_true,
      ↓reduceIte]; exact hs_rH
  have hsA_some : m3.blocks dw.stBid = some sA := hsA
  have hcc256 : ccv.toNat < 256 := ccv.isLt
  have hcc573 : ccv.toNat < 573 := by omega
  have hsn4n : readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (snS + 3) :=
    readNatField?_of_readVal_u32_bl hok fd_sym_next rfl hsn4 (by omega)
  have hse4 : readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_end" =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "sym_end" :=
    (htbm.readField?1_unchanged hok hcs hsA_some (fun fd hmem hname j hj hP =>
      huffEmit_field_untouched hcc573 (by decide) fd hmem hname j hj (by
        unfold HuffEmitMod; rcases hP with h1 | h1 <;> omega))).trans (hrfA _ (by decide))
  obtain ⟨hse32, hse_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_end rfl r8
  obtain ⟨hsn32, hsn_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl fd_sym_next rfl hsn4n
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hbf',
    vcDiscardAssignVarCont_some, vcExprR_paren_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hsn_rf ?_
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) (hse4.trans hse_rf) ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .u32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl _ hsn32, u32_rt_bl _ hse32]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  first | rw [hbf', vcDiscardAssignStepCont_some] | (dsimp only; rw [hbf', vcDiscardAssignStepCont_some])
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_int_pure (k2 := .i32) rfl ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩
  subst hnv
  -- the new `bflush` value
  generalize hbfv : BitVec.ofInt IntKind.i32.bits
    (valIntNum IntKind.i32 (if cmpOrd BinOp.eq ((snS + 3 : Nat) : Int) (seS : Int) = true then 1 else 0)) = bfv
  have hbfv_prop : bfv.toInt ≠ 0 ↔ snS + 3 = seS := by
    subst hbfv
    by_cases hq : snS + 3 = seS
    · rw [cmpOrd_eq_true (by omega)]; simp only [↓reduceIte, hq, iff_true]; decide
    · rw [cmpOrd_eq_false (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte, hq, iff_false]; decide
  have hex : SymState.exitBlock
      { regs := RegEnv.set (("cc", Val.int IntKind.u8 ccv, CTy.typedef "uch" (CTy.int IntKind.u8)) :: rH) "bflush" (.int .i32 bfv) (.int .i32),
        stack := [], mem := m4, os := os } rH.length 0 =
      { regs := rH.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m4, os := os } := by
    simp [SymState.exitBlock, RegEnv.set_cons]
  rw [hex]
  have hs_rB : (rH.set "bflush" (.int .i32 bfv) (.int .i32)).lookup "s" = some (.ptr dw.stBid 0, huffSPtrTy) :=
    (RegEnv.lookup_set_ne rH _ _ (by decide)).trans hs_rH
  -- block facts at `m4`
  obtain ⟨s4, hs4, hm4, _⟩ := htbm.blk1Rel sA hsA
  have hlk_rd : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look)) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hlk
    simpa [Sem.readVal, CTy.unqual] using h1
  have hss_rd : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ssS)) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5
    simpa [Sem.readVal, CTy.unqual] using h1
  have hlk32 : look < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl hlk).1
  have hss32 : ssS < 2 ^ 32 := (readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl q5).1
  have hlk_rd4 : Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat 180) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 look)) := by
    rw [htbm.readVal1_nat_unchanged hsA (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega),
      hfr.readVal_st hsb0 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hlk_rd
  -- `s->lookahead--`
  have hlk_tn : (BitVec.ofNat 32 look).toNat = look := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlk32]
  have hlkpos : 1 ≤ (BitVec.ofNat 32 look).toNat := by omega
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vc_stField_postDec_u32 (fld := "lookahead") (off := 180) (oldV := BitVec.ofNat 32 look) hs_rB
    (fl_state_bl h (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hs4 (hm4.2.2.1.trans (hmA.2.2.1.trans hrw0)) (by rw [hm4.1, hmA.1]; exact hsz0)
    (by rw [hm4.2.2.2.2, hmA.2.2.2.2]; exact hba0) hlk_rd4
    hlkpos (fun m5 hbm5 hrd5 => ?_)
  dsimp only
  obtain ⟨s5, hs5, hm5, _⟩ := hbm5.blkRel s4 hs4
  have hss_rd5 : Sem.readVal prog.tags m5 dw.stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ssS)) := by
    rw [hbm5.readVal_nat_unchanged hs4 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      htbm.readVal1_nat_unchanged hsA (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega),
      hfr.readVal_st hsb0 (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hss_rd
  -- `s->strstart++`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vc_stField_postInc_u32 (fld := "strstart") (off := 172) (oldV := BitVec.ofNat 32 ssS) hs_rB
    (fl_state_bl h (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hs5 (hm5.2.2.1.trans (hm4.2.2.1.trans (hmA.2.2.1.trans hrw0))) (by rw [hm5.1, hm4.1, hmA.1]; exact hsz0)
    (by rw [hm5.2.2.2.2, hm4.2.2.2.2, hmA.2.2.2.2]; exact hba0) hss_rd5 (fun m6 hbm6 hrd6 => ?_)
  dsimp only
  refine hN _ (by simp [hlenH]) rfl ?_
  -- composed footprint `m → m6`
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  have hpb0m : m.blocks dw.pbufBid = some pblk0 :=
    (hfr.1 _ (Ne.symm hne) (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2)).symm.trans hpb0
  have hlb_m : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lit_bufsize" = some litBuf :=
    (hnA _ (by decide)).symm.trans hlb
  have T6 := (htbm.trans (TwoBlkMut.of_blkMut1 hne hbm5)).trans (TwoBlkMut.of_blkMut1 hne hbm6)
  have Tt : TwoBlkMut m3 m6 dw.stBid dw.pbufBid (HuffEmitMod ccv.toNat)
      (fun i => litBuf + snS ≤ i ∧ i < litBuf + snS + 3) :=
    T6.mono (fun i hi => by unfold HuffEmitMod; rcases hi with ((h1 | h1) | h1) | h1 <;> omega)
      (fun i hi => by rcases hi with (h1 | h1) | h1 <;> first | exact h1.elim | exact h1)
  have T46 := (TwoBlkMut.of_blkMut1 hne hbm5).trans (TwoBlkMut.of_blkMut1 hne hbm6)
  have hrv46 : ∀ off ty, off < 2 ^ 63 → (∀ j < sizeofTy prog.tags ty, ¬ ((180 ≤ off + j ∧ off + j < 184) ∨
      (172 ≤ off + j ∧ off + j < 176))) →
      Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd => T46.readVal1_nat_unchanged hs4 hlt (fun j hj hP => hd j hj (by
      rcases hP with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1))
  have hrfE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "ins_h"] : List String) →
      readField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := by
    intro fld hnf
    have hnf5 : fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree"] : List String) := by
      intro hm'; apply hnf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm' ⊢
      rcases hm' with h' | h' | h' | h' | h' <;> simp [h']
    have hins : fld ≠ "ins_h" := fun e => hnf (by rw [e]; decide)
    exact (Tt.readField?1_unchanged hok hcs hsA
      (fun fd hmem hname j hj => huffEmit_field_untouched hcc573 hnf5 fd hmem hname j hj)).trans (hrfA fld hins)
  have hnE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "ins_h"] : List String) →
      readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readNatField?; rw [hrfE fld hf]
  have hiE : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "ins_h"] : List String) →
      readIntField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => by unfold readIntField?; rw [hrfE fld hf]
  -- the four changed fields at `m6`
  have hml6 : readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "match_length" = some mlv := by
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (by omega)
    rw [hrv46 160 _ (by decide) (fun j hj hP => by rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      htbm.readVal1_nat_unchanged hsA (by decide) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega)]
    exact hrdA
  have hlk6 : readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look - 1) := by
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"lookahead", 180, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ (by omega)
    rw [hbm6.readVal_nat_unchanged (off := 180) hs5 (by decide) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega), hrd5]
    exact congrArg (fun x => some (Val.int IntKind.u32 (BitVec.ofNat 32 (x - 1)))) hlk_tn
  have hss6 : readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ssS + 1) := by
    have hlt : ssS + 1 < 2 ^ 32 := by
      obtain ⟨wbits, wsize, _, winSize, _, _, _, _, _, w6, w7, _, w9, _, _, _, _, _, _, _, _, _, _, _, ssX, _, lkX,
        _, _, _, _, _, _, _, _, _, _, _, _, _, q5', _, q7', _, _, _, _, _, _, _, _, _, e2', _⟩ :=
        hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
      have e5' : ssX = ssS := Option.some.inj (q5'.symm.trans q5)
      have hpw : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) w6
      omega
    refine readNatField?_of_readVal_u32_bl hok (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ hlt
    rw [hrd6]
    exact congrArg (fun x => some (Val.int IntKind.u32 x)) (BitVec.ofNat_add_ofNat (n := 32) ssS 1)
  have hsn6 : readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "sym_next" = some (snS + 3) := by
    refine readNatField?_of_readVal_u32_bl hok fd_sym_next rfl ?_ (by omega)
    rw [hrv46 5900 _ (by decide) (fun j hj hP => by rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    exact hsn4
  -- frames for the emission lemmas
  obtain ⟨s6, hs6, hm6', _⟩ := Tt.blk1Rel sA hsA
  have hm6 : BlockMetaEq sblk0 s6 := hmA.trans hm6'
  obtain ⟨p6, hp6, hmp6, hbp6⟩ := Tt.blk2Rel pblk0 hpb0
  have hRv : ∀ (off : Nat) (ty : CTy), off < 2 ^ 63 → (∀ j < sizeofTy prog.tags ty, ¬ HuffEmitMod ccv.toNat (off + j)) →
      (∀ j < sizeofTy prog.tags ty, ¬ (128 ≤ off + j ∧ off + j < 132)) →
      Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat off) ty = Sem.readVal prog.tags m dw.stBid (Int64.ofNat off) ty :=
    fun off ty hlt hd hd2 => (Tt.readVal1_nat_unchanged hsA hlt hd).trans (hfr.readVal_st hsb0 hlt hd2)
  have hsym_inv : DeflateSymTreeInv prog.tags m dw := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsym_inv' := hsym_inv
  dsimp only [DeflateSymTreeInv] at hsym_inv'
  rcases hsym_inv' with ⟨lb_s, sn_s, _, _, pb_s, hlb_s, hsn_s, hol, hsl, hpb_s, hol0, hsl0, hsn_mod, _, hlt_rd0, _, _⟩
  rw [hlb_m, Option.some.injEq] at hlb_s; subst lb_s; rw [r7, Option.some.injEq] at hsn_s; subst sn_s
  rw [hpb0m, Option.some.injEq] at hpb_s; subst pb_s
  subst hol0 hsl0
  have hlbE : lbS = litBuf := Option.some.inj (rlb.symm.trans hlb_m)
  subst hlbE
  have hpbE : pblkS = pblk0 := Option.some.inj (pb1.symm.trans hpb0m)
  subst hpbE
  have hcc_u8 : (UInt8.ofNat ccv.toNat).toNat = ccv.toNat := uint8_ofNat_toNat_bl hcc256
  have hb4 := hbytes4 p6 ((hbm5.otherEq _ (Ne.symm hne)).symm.trans ((hbm6.otherEq _ (Ne.symm hne)).symm.trans hp6))
  have hfreq6 : Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat (212 + 4 * ccv.toNat)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 (symLtreeFreq pblkS lbS (snS / 3) ccv.toNat + 1))) := by
    rw [hrv46 _ _ (by omega) (fun j hj hP => by
      rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega)]
    simpa using hfreq4
  have hsym2 : DeflateSymTreeInv prog.tags m6 dw := by
    refine deflateSymTreeInv_tally_lit (lc := UInt8.ofNat ccv.toNat) hsym_inv hlb_m r7 hpb0m
      ((hnE _ (by decide)).trans hlb_m) hsn6 ((hnE _ (by decide)).trans hol) ((hnE _ (by decide)).trans hsl) hp6
      (fun j hj => hbp6 _ (by omega)) (by simpa using hb4.1) (by simpa using hb4.2.1) hb4.2.2
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP
        rw [hcc_u8] at hne'; omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega))
      (fun v hv => ?_)
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega))
    rw [hcc_u8] at hv ⊢
    rw [hlt_rd0 _ (by omega)] at hv
    have hv2 := eq_of_heq (Val.int.inj (Option.some.inj hv)).2
    subst hv2
    rw [hfreq6, bv16_ofNat_succ]
  have hst2 : HeapRwBlock m6 dw.stBid 5968 8 :=
    ⟨s6, hs6, hm6.2.2.2.1.trans hk0, hm6.2.2.1.trans hrw0, by rw [hm6.1]; exact hsz0, by rw [hm6.2.1]; exact hal0⟩
  have hsb6 : m6.blocks sb = m.blocks sb :=
    (Tt.otherEq sb hsb'.1 hsb'.2.2.2.2).trans (hfr.1 sb hsb'.1 hsb'.2.2.2.1 hsb'.2.2.1)
  -- head / prev facts at `m6`
  have hhd63 : m6.blocks dw.headBid = m3.blocks dw.headBid := Tt.otherEq _ (Ne.symm hne_sh) hnd.2.2.2.1
  have hpv63 : m6.blocks dw.prevBid = m3.blocks dw.prevBid := Tt.otherEq _ (Ne.symm hne_sp) hnd.2.2.1.2
  have hpv32 : m3.blocks dw.prevBid = m2.blocks dw.prevBid := hmmH.2.1 _ hne_ph
  have hhd21 : m2.blocks dw.headBid = m1.blocks dw.headBid := hmmP.2.1 _ (Ne.symm hne_ph)
  have hhd10 : m1.blocks dw.headBid = m.blocks dw.headBid := hbm.otherEq _ (Ne.symm hne_sh)
  have hpv10 : m1.blocks dw.prevBid = m.blocks dw.prevBid := hbm.otherEq _ (Ne.symm hne_sp)
  have hImod : I = ssS % wsize := by
    rw [hI, wb4, wb3]
    first | exact Nat.and_two_pow_sub_one_eq_mod _ _ | exact Nat.and_pow_two_sub_one_eq_mod _ _
  have hss16 : ssS < 65536 := by
    obtain ⟨wbX, wsX, _, wzX, _, _, _, _, _, w6, w7, _, w9, _, _, _, _, _, _, _, _, _, _, _, ssX, _, lkX,
      _, _, _, _, _, _, _, _, _, _, _, _, _, q5', _, q7', _, _, _, _, _, _, _, _, _, e2', _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e5' : ssX = ssS := Option.some.inj (q5'.symm.trans q5)
    have e7' : lkX = look := Option.some.inj (q7'.symm.trans hlk)
    have hpw : 2 ^ wbX ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) w6
    omega
  have hW32 : W.toNat < 2 ^ 32 := W.isLt
  have hih6 : readNatField? prog.tags m6 (.ptr dw.stBid 0) "internal_state" "ins_h" = some W.toNat := by
    refine readNatField?_of_readVal_u32_bl hok (fld := "ins_h") (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩)
      rfl rfl ?_ hW32
    rw [hrv46 128 _ (by decide) (fun j hj hP => by rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      htbm.readVal1_nat_unchanged hsA (by decide) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; rcases hP with h1 | h1 <;> omega),
      readVal_eq_of_blocks_eq prog.tags ((hmmH.2.1 _ hne_sh).trans (hmmP.2.1 _ hne_sp)), hrd1,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]

  have hcore : DeflateStateInvCore prog.tags gEnv m6 (.ptr sb soff) dw := by
    refine deflateStateInvCore_emitIns (k := 1) (lc := ccv.toNat) hinv.1 hinv.2.2.1 hsb6
      ((Tt.otherEq _ (Ne.symm hnd.1.1) hnd.2.1.2.2).trans (hfr.1 _ (Ne.symm hnd.1.1) hnd.2.1.2.1 hnd.2.1.1))
      (fun pblk' hp' => by
        rw [← hpv10] at hp'
        obtain ⟨b', hb', hme, _⟩ := hmmP.2.2 _ hp'
        exact ⟨b', by rw [hpv63, hpv32]; exact hb', hme⟩)
      (fun hblk' hh' => by
        rw [← hhd10, ← hhd21] at hh'
        obtain ⟨b', hb', hme, _⟩ := hmmH.2.2 _ hh'
        exact ⟨b', by rw [hhd63]; exact hb', hme⟩)
      (fun ws hws => by
        have e := Option.some.inj (rws.symm.trans hws); subst e
        have h1 : NonPtrBytes m1 dw.prevBid (2 * wsize) := hpnp.congr_block hpv10
        have h2 : NonPtrBytes m2 dw.prevBid (2 * wsize) :=
          fw_nonPtr_mut (by rw [hpv10]; exact hpb)
            (by rw [hImod]; have := Nat.mod_lt ssS (show 0 < wsize by omega); omega)
            hmmP ⟨_, hrdP⟩ h1
        exact h2.congr_block (hpv63.trans hpv32))
      hst2 hrfE hmlm hml6 hmlv2 hlk hlk6 q5 hss6 r7 hsn6 r8 hroom hlk1

      (fun bks hb => by obtain ⟨_, hmX, _, _, this⟩ := hx.2.2.1 ssS bks snS seS q5 hb r7 r8; have := Option.some.inj (hmX.symm.trans hma); push_cast; omega)
      hlvl hlvl0 hpend (fun pblk hp => ?_) hcc256
      (fun off h1 h2 ty hsz => hRv off ty (by omega) (fun j hj hP => by unfold HuffEmitMod at hP; omega)
        (fun j hj hP => by omega))
      (fun i hi hne' => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega))
      (fun i hi => hRv _ _ (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; unfold HuffEmitMod at hP; omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega))
      ⟨_, hfreq6⟩ hsym2 (hix := W.toNat) (ih' := W.toNat) (oldHv := oldHv) (Nat.le_refl 1) hins0
      (fun hs' hhs' => by have e := Option.some.inj (f3.symm.trans hhs'); subst e; omega) hih6 hold
      (by rw [readVal_eq_of_blocks_eq prog.tags hhd63]; exact hrdH)
      (HB := hblk.size) (fun hs' hhs' => by have e := Option.some.inj (f3.symm.trans hhs'); subst e; exact k3)
      (fun i hi hsz => by
        rw [readVal_eq_of_blocks_eq prog.tags hhd63, hothH i hi hsz,
          readVal_eq_of_blocks_eq prog.tags (hhd21.trans hhd10)])
      (fun ws hws => by
        have e := Option.some.inj (rws.symm.trans hws); subst e
        refine ⟨by rw [readVal_eq_of_blocks_eq prog.tags (hpv63.trans hpv32), ← hImod]; exact hrdP, fun j hj hjne => ?_⟩
        rw [readVal_eq_of_blocks_eq prog.tags (hpv63.trans hpv32), hothP j (by rw [hImod]; exact hjne) (by omega),
          readVal_eq_of_blocks_eq prog.tags hpv10])
    rw [hpb0m, Option.some.injEq] at hp; subst hp

    refine ⟨p6, hp6, hmp6.2.2.2.1, hmp6.2.2.1, hmp6.1, hmp6.2.1, fun lb hlb' j hj => ?_⟩
    have elb : lb = lbS := Option.some.inj (hlb'.symm.trans hlb_m)
    subst elb
    by_cases hjs : j < snS
    · rw [hbp6 _ (by omega)]; exact pb7 j hjs
    · by_cases hj0 : j = snS
      · subst hj0; exact ⟨_, hb4.1⟩
      · by_cases hj1 : j = snS + 1
        · subst hj1; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.1⟩
        · have hj2 : j = snS + 2 := by omega
          subst hj2; exact ⟨_, by rw [← Nat.add_assoc]; exact hb4.2.2⟩
  have hinv6 : DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw :=
    deflateStateInv_emitIns hinv hcore hrfE (hix := W.toNat) (Nat.le_refl 1) (by omega) hins0
      (by rw [readVal_eq_of_blocks_eq prog.tags hhd63]; exact hrdH) hss16
      (HB := hblk.size) (fun hs' hhs' => by have e := Option.some.inj (f3.symm.trans hhs'); subst e; exact k3)
      (fun i hi hsz => by
        rw [readVal_eq_of_blocks_eq prog.tags hhd63, hothH i hi hsz,
          readVal_eq_of_blocks_eq prog.tags (hhd21.trans hhd10)])
      hmlm hml6 hmlv2 hlk hlk6 q5 hss6 hma hlvl hlvl0 hx.1

  obtain ⟨pbk, hpbk, hpk0, _⟩ := hinv.1.owned_heap dw.pbufBid (by simp [DeflateWitness.ownedList])
  rw [hpb0m, Option.some.injEq] at hpbk; subst hpbk
  obtain ⟨hbk, hhbk, hhk0, _⟩ := hinv.1.owned_heap dw.headBid (by simp [DeflateWitness.ownedList])
  obtain ⟨pvk, hpvk, hpvk0, _⟩ := hinv.1.owned_heap dw.prevBid (by simp [DeflateWitness.ownedList])
  have heff : LocalEffect m m6 os os [] (fun b => b = dw.stBid ∨ b = dw.pbufBid ∨ b = dw.headBid ∨ b = dw.prevBid)
      (fun _ => False) (fun _ => False) := by
    refine ⟨Nat.le_trans hbm.nextLe (Nat.le_trans hmmP.1 (Nat.le_trans hmmH.1 Tt.nextLe)), rfl,
      fun b _ _ hn _ => (Tt.otherEq b (fun e => hn (Or.inl e)) (fun e => hn (Or.inr (Or.inl e)))).trans
        (hfr.1 b (fun e => hn (Or.inl e)) (fun e => hn (Or.inr (Or.inr (Or.inl e))))
          (fun e => hn (Or.inr (Or.inr (Or.inr e))))), ?_, fun _ hf => False.elim hf, ?_⟩
    · rintro b blk hb (ht | e | e | e | e) _
      · exact False.elim (touchesBlock_nil b ht)
      · subst e
        obtain ⟨s1, hs1, hme1, _⟩ := hfr.2 blk hb
        obtain ⟨s2, hs2, hme2, _⟩ := Tt.blk1Rel s1 hs1
        exact ⟨s2, hs2, hme1.trans hme2, fun hn => False.elim (hn (Or.inl rfl))⟩
      · subst e
        obtain ⟨s2, hs2, hme2, _⟩ := Tt.blk2Rel blk
          ((hfr.1 _ (Ne.symm hne) (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2)).trans hb)
        exact ⟨s2, hs2, hme2, fun hn => False.elim (hn (Or.inr (Or.inl rfl)))⟩
      · subst e
        rw [← hhd10, ← hhd21] at hb
        obtain ⟨b', hb', hme, _⟩ := hmmH.2.2 _ hb
        exact ⟨b', by rw [hhd63]; exact hb', hme, fun hn => False.elim (hn (Or.inr (Or.inr (Or.inl rfl))))⟩
      · subst e
        rw [← hpv10] at hb
        obtain ⟨b', hb', hme, _⟩ := hmmP.2.2 _ hb
        exact ⟨b', by rw [hpv63, hpv32]; exact hb', hme, fun hn => False.elim (hn (Or.inr (Or.inr (Or.inr rfl))))⟩
    · intro b blk hnone hsome
      have h1 : b ≠ dw.stBid := fun e => by subst e; rw [hsb0] at hnone; cases hnone
      have h2 : b ≠ dw.pbufBid := fun e => by subst e; rw [hpb0m] at hnone; cases hnone
      have h3 : b ≠ dw.headBid := fun e => by subst e; rw [hhbk] at hnone; cases hnone
      have h4 : b ≠ dw.prevBid := fun e => by subst e; rw [hpvk] at hnone; cases hnone
      rw [Tt.otherEq b h1 h2, hfr.1 b h1 h3 h4, hnone] at hsome; cases hsome
  have hlib6 : LibGlobalsOk prog gEnv m0 os0 m6 os := by
    refine LocalEffect.to_libGlobalsOk hlibm heff
      (fun x hm0x hne' => ⟨fun ht => touchesBlock_nil x ht, ?_, fun hf => hf⟩)
    rcases Option.isSome_iff_exists.mp hm0x with ⟨blk0, hblk0⟩
    have hro0 := hlibm.2.1.1 x blk0 hblk0 hne'
    have hinit := (hlibm.2.2.roGlobals x hm0x hne').trans hblk0
    rintro (e | e | e | e) <;> subst e
    · rw [hsb0, Option.some.injEq] at hinit; subst hinit; rw [hk0] at hro0; cases hro0.2
    · rw [hpb0m, Option.some.injEq] at hinit; subst hinit; rw [hpk0] at hro0; cases hro0.2
    · rw [hhbk, Option.some.injEq] at hinit; subst hinit; rw [hhk0] at hro0; cases hro0.2
    · rw [hpvk, Option.some.injEq] at hinit; subst hinit; rw [hpvk0] at hro0; cases hro0.2
  obtain ⟨hstep, hFP, hP2⟩ := emit_step_and_pre2I (k := 1) hpre hlib6
    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      exact heff)

    (fun sb' soff' dw' hst' hinv' => by
      have := deflateWitness_eq_of_inv hinv hinv' hst'.symm; subst this
      have es := hinv.1.2.2.2.2.2.2.2.1.symm.trans hinv'.1.2.2.2.2.2.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq] at es
      obtain ⟨rfl, rfl⟩ := es
      exact hinv6)
    hrfE hlk hlk6 q5 hss6 r7 hsn6 r8 (Nat.le_refl _) hlk1 (by decide)
  have hstrm_m := hinv.1.2.2.2.2.2.2.2.1
  have hai6 : readNatField? prog.tags m6 (.ptr sb soff) "z_stream_s" "avail_in" = some aI :=
    (readNatField?_congr_block _ hsb6).trans r_ai
  have hmeasE : blockLoopMeas prog.tags { regs := r, stack := [], mem := m, os := os } = look + aI :=
    blockLoopMeas_eq hs_r hlk hstrm_m r_ai
  have hmeas6 : blockLoopMeas prog.tags
      { regs := rH.set "bflush" (.int .i32 bfv) (.int .i32), stack := [], mem := m6, os := os } = (look - 1) + aI :=
    blockLoopMeas_eq hs_rB hlk6 ((hrfE _ (by decide)).trans hstrm_m) hai6
  have hos0 : os = s0.os := hos
  refine ⟨hos, hs0, fun x hx' => (RegEnv.lookup_set_ne rH _ _ (fun e => hx' (by rw [← e]; decide))).trans (hregsH x hx'),
    dw.stBid, flush, bfv, hl1, hl2, RegEnv.lookup_set_eq _ hbfH, hFP,
    blockPostComposes_step hcomp (hos0 ▸ hpre) (hos0 ▸ hstep), by omega, fun hz => hP2 ?_, fun hnz => ?_,
    scratchTyped_set htyH hbfH, fun e a c => by
      have hM3 : dbK3_M11At prog.tags m3 dw.stBid :=
        dbK3_m11_insPost hinv (hgM e a c) hpostK q5 hlk h3' hss16K
          (fun fld hm => hrfA fld (fun e' => by subst e'; simp at hm)) ⟨sA, hsA, hmA.2.2.2.1.trans hk0⟩
      exact dbK3_m11_of_frame hM3 ((hrfE "head" (by decide)).trans (hrfA "head" (by decide)).symm)
        ((hrfE "hash_size" (by decide)).trans (hrfA "hash_size" (by decide)).symm)
        (fun a1 b1 c1 d1 r1 r2 r3 r4 => by
          rw [hnA _ (by decide), q5, Option.some.injEq] at r1
          rw [hnA _ (by decide), hlk, Option.some.injEq] at r2
          rw [hss6, Option.some.injEq] at r3; rw [hlk6, Option.some.injEq] at r4
          subst r1 r2 r3 r4; omega)
        ⟨ssS, look, (hnA _ (by decide)).trans q5, (hnA _ (by decide)).trans hlk⟩
        (fun hb hh => by
          have e1 := Option.some.inj (hh.symm.trans ((hrfA "head" (by decide)).trans (dbK3_head_of_inv hinv)))
          injection e1 with e2
          subst e2
          exact Tt.otherEq _ (Ne.symm hnd.1.2.2.1) hnd.2.2.2.1)
        (fun _ _ _ => ⟨s6, hs6, hm6.2.2.2.1.trans hk0⟩)⟩
  · have : ¬ (snS + 3 = seS) := fun hq => (hbfv_prop.mpr hq) hz
    omega
  · refine ⟨⟨snS + 3, hsn6, by omega⟩, ?_⟩
    obtain ⟨lf, hlf1, hlf2⟩ := hx.1
    exact ⟨⟨lf, (hiE _ (by decide)).trans hlf1, hlf2⟩,
      dbA2_loopX_emit hx.2.2.2.2 (fun fld hm => hrfE fld (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide)) r7 hsn6 q5 hss6 (by omega) hma hstatusA2⟩


/-- `deflate_fast` with the finished callees; remaining: the emission after `INSERT_STRING` when the old
chain head is not `NIL`, and the tail. -/
noncomputable def deflateFastSpec_closedAll6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
   
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hNZ : FastAfterInsNZVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas)
    (h3 : FastTailVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed0 h userExt) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt) insInv insMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateFastSpec_closedAll5 h userExt insInv insMeas
    (fastAfterIns_of h userExt _ _ _ _ hNZ (fastLitIns_holds h userExt _ _ _ _)) h3

end Zlib.Proof
