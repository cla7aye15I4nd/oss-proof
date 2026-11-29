import Zlib.Proof.DeflateBlocksFastTop
import Zlib.Proof.DeflateBlocksFastWin

/-!
# `deflate_fast`: the insert-loop entry facts (`Zlib.Proof.DeflateBlocksFastInsEntry`)

Proves B3's `dbB3_EntryObl` by frame transport from the pre-insert invariant (`B := high_water`).
Besides P2's `dbP2_MidHW` it needs `dbC2_MidHorizon`: `strstart + MIN_LOOKAHEAD ≤ window_size` at a
mid-loop state (true in zlib: either `lookahead ≥ MIN_LOOKAHEAD` and `strstart + lookahead ≤ window_size`,
or `fill_window` just ran, which slides once `strstart ≥ w_size + MAX_DIST`); it is what bounds the
inserted positions `≤ strstart + ml - 1` below `65536 - 4` (`dbQ4_Static`'s `cEnd + 4 < 65536`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild Zlib.Proof.TreesTallyDetect

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-- Narrowed (horizon at a mid-loop state). -/
def dbC2_MidHorizon (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r : RegEnv) (m : Mem) (os : OSState) (stBid : BlockId),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    HuffMidS fastScratch prog gEnv m0 os0 s0 n { regs := r, stack := [], mem := m, os := os } →
    ∀ ss ws, readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss →
      readNatField? prog.tags m (.ptr stBid 0) "internal_state" "window_size" = some ws →
      ss + 262 ≤ ws

theorem dbC2_entry_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (hHW : dbP2_MidHW prog gEnv m0 os0)
    (hHor : dbC2_MidHorizon prog gEnv m0 os0) :
    dbB3_EntryObl prog gEnv m0 os0 := by
  intro s0 n r m4 m6 os stBid pbufBid ml ss ms look mlz sn se litBuf oldL oldD hAL hMid _ h3l
  obtain ⟨⟨rI, m, flush, look0, oldHv, m3, hctx, hrE, hlook0, hbm34⟩, hA⟩ := hAL
  subst look0
  obtain ⟨hs_r4, _, _, _, _, rml4, rss4, rms4, rlk4, _, rsn4, rse4, hroom4, h3, h258, hmllk, hms1, hdist, hssml,
    hne4, hA_sblk, hpbB4, hsym4, hrdL4, hL, hrdD4, hD⟩ := hA
  obtain ⟨m5, htbm45, hsn5, hrdL5, hrdD5, hbytes5, hbm56, hlk6⟩ := hMid
  obtain ⟨hl1, hl2, _, _, hmid, hhh, hlkC, h3C, hssC, hpost⟩ := hctx
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hos, hs0, hregs, ⟨vbf, hbf⟩, stBid', flush', hl1', hl2', hpre, hcomp, ⟨lookM, hlk, hlk1⟩, hmeas, _, htyM⟩ :=
    id hmid
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  subst hl1' hl2'
  dsimp only at hos hs0 hregs hbf hpre hcomp hlk hmeas
  have elkM : lookM = look := Option.some.inj (hlk.symm.trans hlkC)
  subst lookM
  have hs_r : rI.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨hlibm, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinv, _, _, _, _, _, hpend, hsb, _, _, _, _, r_ai, _, _, _, _, _, _⟩, sP2, fl2, lvl, hargs2, hlvl, hlvl0, hma⟩,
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
      rlb, _, _, _, _, rsym, r7, r8, _, _, _, _, _, _, k1, k2, _, k4, k5, _, _, _, _, _, _, _,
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
  have ess : ssS = ss := Option.some.inj (q5.symm.trans hssC)
  subst ess
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lastFlushS, levelS, strategyS, _, _, _, r3l, r5l, _, _, r6l, _, _⟩
  have hins0 : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "insert" = some 0 := by
    have := (hinv.2.1.2.2 mlS maS look levelS strategyS lastFlushS bsS ssS insS q2 q4 q7 r5l r6l r3l q1 q5 q13).2.2 h3C
    rw [← this]; exact q13
  -- the insertion frame `m → m3`
  obtain ⟨wm, hm, pb, hb, pblk, hblk, W, I, m1, m2, blkP, blkH, hwm, hhm, hpv, hhd, hpb, hhb, hW, hbm, hrd1, hold, hI,
    hpb2, hbwP, hmmP, hrdP, hothP, hhb3, hbwH, hmmH, hrdH, hothH⟩ := hpost
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wbits, wsize, wmask, winSize, _, rws, rwm, _, _, wb2, wb3, wb4, _,
    r5', _, r6', hpbR, hpbaR, hpnp, hhash, _⟩
  obtain ⟨ihS, hbits, hsS, hmS, hshS, hblkS, f1, f2, f3, f4, f5, g1, g2, g3, g4, g5, g6, g7, f6', hmbS, k1, k2, k3,
    k4, k5, hrdS⟩ := hhash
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
  obtain ⟨pblkR, hpbR', _, hpbR_perm, hpszR, _⟩ := hpbR
  rw [hpb, Option.some.injEq] at hpbR'; subst hpbR'
  have hpw2 : 0 < 2 ^ hbits := Nat.two_pow_pos _
  have hpw1 : 0 < 2 ^ wbits := Nat.two_pow_pos _
  have hpwb : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) wb2
  have hne_sp : dw.stBid ≠ dw.prevBid := hnd.1.2.1
  have hne_sh : dw.stBid ≠ dw.headBid := hnd.1.2.2.1
  have hne_ph : dw.prevBid ≠ dw.headBid := hnd.2.2.1.1
  have hne := DeflateStateInvCore.stBid_ne_pbufBid hinv.1
  have hfr : FastInsFrame m m3 dw := by
    refine ⟨fun b h1 h2 h3 => (hmmH.2.1 b h2).trans ((hmmP.2.1 b h3).trans (hbm.otherEq b h1)), fun s0' hs0' => ?_⟩
    obtain ⟨s1, hs1, hme, hby⟩ := hbm.blkRel s0' hs0'
    exact ⟨s1, (hmmH.2.1 _ hne_sh).trans ((hmmP.2.1 _ hne_sp).trans hs1), hme, fun i hi => hby i hi⟩
  obtain ⟨sA, hsA, hmA, _⟩ := hfr.2 sblk0 hsb0
  -- `m4` values equal the `m` values
  have hun4 : ∀ fld, fld ∉ (["ins_h", "match_length", "match_start"] : List String) →
      readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    have hfi : fld ≠ "ins_h" := fun e => hf (by rw [e]; decide)
    unfold readNatField?
    rw [hbm34.readField?_unchanged hok hcs hsA (insml_field_untouched hf),
      hfr.readField?_st hok hcs hsb0 (fif_field_untouched hfi)]
  have esn : snS = sn := Option.some.inj (r7.symm.trans ((hun4 _ (by decide)).symm.trans rsn4))
  have ese : seS = se := Option.some.inj (r8.symm.trans ((hun4 _ (by decide)).symm.trans rse4))
  subst esn ese
  have hpb3 : m3.blocks dw.pbufBid = m.blocks dw.pbufBid :=
    hfr.1 _ (Ne.symm hne) (Ne.symm hnd.2.2.2.1) (Ne.symm hnd.2.2.1.2)
  have hsymm : Sem.readVal prog.tags m dw.stBid 5888 (.ptr (.typedef "uchf" (.typedef "uch" (.int .u8)))) =
      some (.ptr dw.pbufBid (Int64.ofNat lbS)) := by
    simpa using readVal_of_readField?_schema hok rfl fd_sym_buf rsym
  have hsym4' := hsym4
  rw [show (5888 : Int64) = Int64.ofNat 5888 from rfl] at hsym4' hsymm
  rw [hbm34.readVal_nat_unchanged hsA (by omega) (fun j hj hP => by
      rw [sizeofTy_ptr] at hj; omega),
    hfr.readVal_st hsb0 (by omega) (fun j hj hP => by rw [sizeofTy_ptr] at hj; omega), hsymm] at hsym4'
  simp only [Option.some.injEq, Val.ptr.injEq] at hsym4'
  obtain ⟨epbuf, elb⟩ := hsym4'
  subst epbuf
  have elb' : lbS = litBuf := by
    obtain ⟨_, _, _, _, _, hlim4⟩ := hpbB4
    have := congrArg Int64.toInt elb
    rw [TreesBuild.int64_ofNat_toInt _ (by omega), TreesBuild.int64_ofNat_toInt _ (by omega)] at this
    exact_mod_cast this
  subst elb'
  -- window / hash facts at `m`
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, wsW, _, winSizeW, _, rwsW, _, r4W, _, _, _, _, b5W,
    r5W, hwhW, _, _, _, _, _, _, _, _, _, ssW, _, lkW, _, _, _, _, _, _, _, hwW, wblkW,
    _, _, _, _, q5W, _, q7W, _, _, _, _, _, _, _, q15W, _, _, c3W, _, _, _, _, _, _, _, _, _, hwbW, hwbytesW⟩
  have e5W : ssW = ssS := Option.some.inj (q5W.symm.trans q5)
  have e7W : lkW = look := Option.some.inj (q7W.symm.trans hlk)
  subst ssW lkW
  obtain ⟨wblk', hwb', _, _, hwsz, _⟩ := hwhW
  rw [hwbW, Option.some.injEq] at hwb'; subst hwb'
  have hHW2 := hHW s0 n rI m os dw.stBid hl1 hmid ssS look hwW q5 hlk q15W (by omega)
  obtain ⟨hlidx_eq, hlidx⟩ := rlLIdx_eq h3 h258
  have hlc573 : rlLIdx ml < 573 := Nat.lt_trans hlidx (by decide)
  have hd1 : 1 ≤ ssS - ms := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hms1)
  have hdc30 : fdDCode (ssS - ms) < 30 := fdDCode_lt h hd1 hdist
  have hdc61 : fdDCode (ssS - ms) < 61 := Nat.lt_trans hdc30 (by decide)
  have hHor2 := hHor s0 n rI m os dw.stBid hl1 hmid ssS winSizeW q5 r4W
  have ews : wsW = wsize := Option.some.inj (rwsW.symm.trans rws)
  have hpw : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) wb2
  have hwin65 : winSizeW ≤ 65536 := by
    have h2 : winSizeW = 2 * 2 ^ wbits := by rw [b5W, ews, wb3]
    have h3 : 2 * 2 ^ wbits ≤ 2 * 2 ^ 15 := Nat.mul_le_mul_left 2 hpw
    have h4 : (2 : Nat) * 2 ^ 15 = 65536 := by decide
    omega
  -- facts at `m6`
  obtain ⟨sblk4, hsb4, _, hrw4, hsz4, hba4⟩ := hA_sblk
  obtain ⟨s5, hs5, hm5, _⟩ := htbm45.blk1Rel sblk4 hsb4
  obtain ⟨s6, hs6, hm6, _⟩ := hbm56.blkRel s5 hs5
  have hrd160_4 : Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat 160) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ml)) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl rml4
    simpa [Sem.readVal, CTy.unqual] using h1
  have hrd172_4 : Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat 172) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ssS)) := by
    obtain ⟨_, h1⟩ := readVal_u32_of_readNatField?_schema hok rfl
      (fd := ⟨"strstart", 172, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl rss4
    simpa [Sem.readVal, CTy.unqual] using h1
  have hfr46 : ∀ off, off + 4 ≤ 180 → 164 ≤ off ∨ off + 4 ≤ 212 →
      Sem.readVal prog.tags m6 dw.stBid (Int64.ofNat off) (.int .u32) =
        Sem.readVal prog.tags m4 dw.stBid (Int64.ofNat off) (.int .u32) := fun off h1 _ => by
    rw [hbm56.readVal_nat_unchanged hs5 (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj; omega),
      htbm45.readVal1_nat_unchanged hsb4 (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj
        rcases hP with h2 | h2 | h2 <;> omega)]
  refine ⟨s6, hs6, by rw [hm6.2.2.1, hm5.2.2.1]; exact hrw4, by rw [hm6.1, hm5.1]; exact hsz4,
    by rw [hm6.2.2.2.2, hm5.2.2.2.2]; exact hba4,
    (hfr46 160 (by omega) (Or.inr (by omega))).trans hrd160_4,
    (hfr46 172 (by omega) (Or.inl (by omega))).trans hrd172_4, fun m7 hbm67 => ?_⟩
  have T := ((TwoBlkMut.of_blkMut1 hne hbm34).trans htbm45).trans
    ((TwoBlkMut.of_blkMut1 hne hbm56).trans (TwoBlkMut.of_blkMut1 hne hbm67))
  have Tt : TwoBlkMut m3 m7 dw.stBid dw.pbufBid (GlueMod (rlLIdx ml) (fdDCode (ssS - ms)))
      (fun i => lbS + snS ≤ i ∧ i < lbS + snS + 3) :=
    T.mono (fun i hi => by
        unfold GlueMod
        rcases hi with (h1 | h1 | h1 | h1) | h1 | h1 <;> omega)
      (fun i hi => by rcases hi with (h1 | h1) | h1 | h1 <;> first | exact h1.elim | exact h1)
  have hrf7 : ∀ fld, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree",
      "ins_h", "match_start"] : List String) →
      readField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld hnf => by
    have hfi : fld ≠ "ins_h" := fun e => hnf (by rw [e]; decide)
    rw [Tt.readField?1_unchanged hok hcs hsA (fun fd hmem hname j hj => glue_field_untouched hlc573 hdc61 hnf fd hmem hname j hj),
      hfr.readField?_st hok hcs hsb0 (fif_field_untouched hfi)]
  have hwin7 : m7.blocks dw.winBid = m.blocks dw.winBid :=
    (Tt.otherEq _ (Ne.symm hnd.1.1) hnd.2.1.2.2).trans (hfr.1 _ (Ne.symm hnd.1.1) hnd.2.1.2.1 hnd.2.1.1)
  -- reads at `m7`
  have hnat7 : ∀ fld v, fld ∉ (["match_length", "lookahead", "strstart", "sym_next", "dyn_ltree", "dyn_dtree",
      "ins_h", "match_start"] : List String) →
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld = some v →
      readNatField? prog.tags m7 (.ptr dw.stBid 0) "internal_state" fld = some v := fun fld v hnf hv => by
    unfold readNatField?; rw [hrf7 _ hnf]; exact hv
  obtain ⟨_, r_sh7⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl
    (hnat7 _ _ (by decide) f5)
  obtain ⟨_, r_hm7⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl
    (hnat7 _ _ (by decide) hhm)
  obtain ⟨_, r_wm7⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl
    (hnat7 _ _ (by decide) hwm)
  have hst31 : m3.blocks dw.stBid = m1.blocks dw.stBid := (hmmH.2.1 _ hne_sh).trans (hmmP.2.1 _ hne_sp)
  have hih7 : Sem.readVal prog.tags m7 dw.stBid (Int64.ofNat 128) (.int .u32) = some (.int .u32 W) := by
    rw [T.readVal1_nat_unchanged hsA (by omega) (fun j hj hP => by
        rw [sizeofTy_int] at hj; dsimp only [IntKind.bytes, IntKind.bits] at hj
        rcases hP with ((h1 | h1) | h1 | h1 | h1) | h1 | h1 <;> omega),
      readVal_eq_of_blocks_eq prog.tags hst31]
    exact hrd1
  have hWlt : W.toNat < 2 ^ 32 := W.isLt
  have hihN := readNatField?_of_readVal_u32_bl hok (fld := "ins_h")
    (fd := ⟨"ins_h", 128, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl
    (show Sem.readVal prog.tags m7 dw.stBid (Int64.ofNat 128) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 W.toNat)) by
      rw [hih7, BitVec.ofNat_toNat, BitVec.setWidth_eq]) hWlt
  obtain ⟨_, r_ih7⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hihN
  -- blocks at `m7`
  obtain ⟨s7, hs7, hm7, _⟩ := Tt.blk1Rel sA hsA
  have hpb7 : m7.blocks dw.prevBid = some blkP := by
    rw [Tt.otherEq _ (Ne.symm hne_sp) hnd.2.2.1.2, hmmH.2.1 _ hne_ph]; exact hpb2
  have hhb7 : m7.blocks dw.headBid = some blkH := by
    rw [Tt.otherEq _ (Ne.symm hne_sh) hnd.2.2.2.1]; exact hhb3
  have hpev := hpbaR pblk hpb
  have hhd7 : ∀ i, Sem.readVal prog.tags m7 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) =
      Sem.readVal prog.tags m3 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) := fun i =>
    readVal_eq_of_blocks_eq prog.tags (Tt.otherEq _ (Ne.symm hne_sh) hnd.2.2.2.1) _ _
  refine ⟨hwW, hshS, hmS, wmask, W.toNat, dw.winBid, dw.prevBid, dw.headBid, wblkW, s7, blkP, blkH,
    r_sh7, Nat.le_trans g6 g2, (hrf7 _ (by decide)).trans r5W, r_hm7, ?_, r_wm7, ?_,
    (hrf7 _ (by decide)).trans r6', (hrf7 _ (by decide)).trans f6', r_ih7,
    hwin7.trans hwbW, by omega, hwbytesW, by omega, by omega,
    hs7, by rw [hm7.2.2.1, hmA.2.2.1]; exact hrw0, by rw [hm7.1, hmA.1]; exact hsz0,
    by rw [hm7.2.2.2.2, hmA.2.2.2.2]; exact hba0,
    hpb7, by rw [hbwP.1.2.2.1]; exact hpbR_perm, by rw [hbwP.1.1]; omega, by rw [hbwP.1.2.2.2.2]; exact hpev,
    hhb7, by rw [hbwH.1.2.2.1]; exact k2, by rw [hbwH.1.1]; omega, by rw [hbwH.1.2.2.2.2]; exact k5,
    fun i hi => ?_, hne_sp, hne_sh, hne_ph, hnd.1.1, Ne.symm hnd.2.1.1, Ne.symm hnd.2.1.2.1⟩
  · have : 2 ^ hbits ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) g2
    have h16 : (2 : Nat) ^ 16 < 2 ^ 32 := by decide
    omega
  · have h15 : (2 : Nat) ^ 15 < 2 ^ 32 := by decide
    omega
  · rw [hhd7]
    by_cases hiW : i = W.toNat
    · subst hiW; exact ⟨_, hrdH⟩
    · rw [hothH i hiW (by omega), readVal_eq_of_blocks_eq prog.tags (hmmP.2.1 _ (Ne.symm hne_ph)),
        readVal_eq_of_blocks_eq prog.tags (hbm.otherEq _ (Ne.symm hne_sh))]
      obtain ⟨hv, hrv, _⟩ := hrdS i (by omega)
      exact ⟨hv, hrv⟩


/-- `deflate_fast` top theorem with the insert-loop entry facts discharged. -/
noncomputable def dbC2_deflateFastSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (hPL : dbQ3_FastPrevLenClause prog gEnv m0 os0) (hBF : dbQ3_LmByteFrame prog gEnv m0 os0)
    (hHW : dbP2_MidHW prog gEnv m0 os0) (hHor : dbC2_MidHorizon prog gEnv m0 os0)
    (hG : dbQ4_InsLoopGlue prog gEnv m0 os0)
    (hL : dbP1_FastLitAfterLmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hM11 : FastBreakM11 prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_fast
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbTop_deflateFastSpec h userExt hHdrSmall hPL hBF hHW (dbC2_entry_holds h hHW hHor) hG hL hM11

end Zlib.Proof
