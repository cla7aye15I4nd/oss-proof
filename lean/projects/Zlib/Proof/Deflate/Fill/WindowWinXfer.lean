import Zlib.Proof.Deflate.Fill.WindowFrame

/-!
# `fill_window`: transfer of `DeflateWindowInv'` across `internal_state` updates
(`Zlib.Proof.DeflateFillWindowWinXfer`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-- Values of the fields written by `fill_window`, read at memory `m'`, with the constraints that
`DeflateStateInvCore'` / `DeflateBaseRestExtra'` / `DeflateStrictHeadExtra'` impose on them. -/
def FwNewVals (tags : TypeEnv) (m m' : Mem) (dw : DeflateWitness) (wsize hsize : Nat) : Prop :=
  let s : Val := .ptr dw.stBid 0
  ∃ (strstart look ins hw insH matchStart : Nat) (blockStart slid : Int) (wblk' : Block),
    readNatField? tags m' s "internal_state" "strstart" = some strstart ∧
    readNatField? tags m' s "internal_state" "lookahead" = some look ∧
    readNatField? tags m' s "internal_state" "insert" = some ins ∧
    readNatField? tags m' s "internal_state" "high_water" = some hw ∧
    readNatField? tags m' s "internal_state" "ins_h" = some insH ∧
    readNatField? tags m' s "internal_state" "match_start" = some matchStart ∧
    readIntField? tags m' s "internal_state" "block_start" = some blockStart ∧
    readIntField? tags m' s "internal_state" "slid" = some slid ∧
    ins ≤ strstart ∧ strstart + look ≤ 2 * wsize ∧ hw ≤ 2 * wsize ∧ strstart + look ≤ hw ∧
    0 ≤ (strstart : Int) - blockStart ∧ (strstart : Int) - blockStart ≤ 2 ^ 30 ∧
    (slid = 0 ∨ slid = 1) ∧ insH < hsize ∧
    (∀ matchAvail matchLen,
      readIntField? tags m s "internal_state" "match_available" = some matchAvail →
      readNatField? tags m s "internal_state" "match_length" = some matchLen →
      (matchAvail = 1 → 1 ≤ strstart) ∧
      (matchAvail = 1 ∧ 3 ≤ matchLen →
        let d := (BitVec.ofNat 32 strstart - 1#32 - BitVec.ofNat 32 matchStart).toNat
        1 ≤ d ∧ d ≤ wsize - 262) ∧
      (3 ≤ matchLen → matchAvail = 1 ∧ matchLen ≤ look + 1) ∧
      (matchAvail = 1 → ∀ level strategy lastFlush,
        readIntField? tags m s "internal_state" "level" = some level →
        readIntField? tags m s "internal_state" "strategy" = some strategy →
        readIntField? tags m s "internal_state" "last_flush" = some lastFlush →
        4 ≤ level ∧ strategy ≠ 2 ∧ strategy ≠ 3 ∧ lastFlush ≠ -2 ∧ blockStart ≤ (strstart : Int))) ∧
    (3 ≤ look → ins = 0) ∧
    m'.blocks dw.winBid = some wblk' ∧ (∀ j < hw, ∃ u : UInt8, wblk'.bytes j = .byte u)

theorem fwWin_transfer {tags : TypeEnv} {gEnv : Env} {m m' : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {w : List String} {wsize hsize : Nat}
    (hok : StructLayoutOK tags internalStateSchema) (hcomp : StructSchemaComplete tags internalStateSchema)
    (hwin : DeflateWindowInv' tags gEnv m (.ptr sb soff) dw)
    (hbo : StBytesOutside m m' dw.stBid 0 internalStateSchema w) (hw : ∀ x ∈ w, x ∈ fwChanged)
    (hst' : ∃ blk, m'.blocks dw.stBid = some blk)
    (hsb : m'.blocks sb = m.blocks sb) (hpbf : m'.blocks dw.pbufBid = m.blocks dw.pbufBid)
    (hwmeta : ∀ wblk, m.blocks dw.winBid = some wblk → ∃ wblk', m'.blocks dw.winBid = some wblk' ∧
      BlockMetaEq wblk wblk')
    (hpmeta : ∀ pblk, m.blocks dw.prevBid = some pblk → ∃ pblk', m'.blocks dw.prevBid = some pblk' ∧
      BlockMetaEq pblk pblk')
    (hhmeta : ∀ hblk, m.blocks dw.headBid = some hblk → ∃ hblk', m'.blocks dw.headBid = some hblk' ∧
      BlockMetaEq hblk hblk')
    (r_ws : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize)
    (r_hs : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize)
    (hnp' : NonPtrBytes m' dw.prevBid (2 * wsize))
    (hhd' : ∀ i < hsize, ∃ hv : BitVec 16,
      Sem.readVal tags m' dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 hv) ∧
      hv.toNat < 2 * wsize)
    (hnew : FwNewVals tags m m' dw wsize hsize)
    (hchain' : ∀ level matches_ wsize hsize strstart insert,
      readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "level" = some level →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "matches" = some matches_ →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "insert" = some insert →
      ((level ≠ 0 ∨ matches_ = 0) →
        ValidPrevChain tags m' dw.headBid dw.prevBid hsize wsize strstart) ∧
      (level = 0 ∧ matches_ = 1 →
        SlidOnceValid tags m' dw.headBid dw.prevBid hsize wsize strstart insert))
    (hstrict' : DeflateStrictHeadExtra' tags m' dw) :
    DeflateWindowInv' tags gEnv m' (.ptr sb soff) dw := by
  obtain ⟨hcore, hbase, _⟩ := hwin
  have hst0 := hcore.2.1
  obtain ⟨stblk0, hstb0, _⟩ := hst0
  obtain ⟨stblk', hstb'⟩ := hst'
  obtain ⟨hF, hR⟩ := fw_stFrame hok hcomp hbo hw hstb0 hstb'
  have hN : ∀ g, g ∉ fwChanged →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" g = readNatField? tags m (.ptr dw.stBid 0) "internal_state" g :=
    fun g hg => by unfold readNatField?; rw [hF g hg]
  have hI : ∀ g, g ∉ fwChanged →
      readIntField? tags m' (.ptr dw.stBid 0) "internal_state" g = readIntField? tags m (.ptr dw.stBid 0) "internal_state" g :=
    fun g hg => by unfold readIntField?; rw [hF g hg]
  have hSF : ∀ g, readField? tags m' (.ptr sb soff) "z_stream_s" g = readField? tags m (.ptr sb soff) "z_stream_s" g :=
    fun g => readField?_congr_block tags hsb
  have hSN : ∀ g, readNatField? tags m' (.ptr sb soff) "z_stream_s" g = readNatField? tags m (.ptr sb soff) "z_stream_s" g :=
    fun g => readNatField?_congr_block tags hsb
  have hR16 : ∀ offN, 184 ≤ offN → offN + 2 ≤ 5932 →
      Sem.readVal tags m' dw.stBid (Int64.ofNat offN) (.int .u16) = Sem.readVal tags m dw.stBid (Int64.ofNat offN) (.int .u16) :=
    fun offN h1 h2 => hR offN _ h1 (by rw [sizeofTy_int]; exact h2)
  have hR8 : ∀ offN, 184 ≤ offN → offN + 1 ≤ 5932 →
      Sem.readVal tags m' dw.stBid (Int64.ofNat offN) (.int .u8) = Sem.readVal tags m dw.stBid (Int64.ofNat offN) (.int .u8) :=
    fun offN h1 h2 => hR offN _ h1 (by rw [sizeofTy_int]; exact h2)
  have hR32 : ∀ offN, 184 ≤ offN → offN + 4 ≤ 5932 →
      Sem.readVal tags m' dw.stBid (Int64.ofNat offN) (.int .i32) = Sem.readVal tags m dw.stBid (Int64.ofNat offN) (.int .i32) :=
    fun offN h1 h2 => hR offN _ h1 (by rw [sizeofTy_int]; exact h2)
  have hRp : ∀ offN (el : CTy), 184 ≤ offN → offN + 8 ≤ 5932 →
      Sem.readVal tags m' dw.stBid (Int64.ofNat offN) (.ptr el) = Sem.readVal tags m dw.stBid (Int64.ofNat offN) (.ptr el) :=
    fun offN el h1 h2 => hR offN _ h1 (by rw [sizeofTy_ptr]; exact h2)
  rcases hcore with ⟨hnd, hst_rw, r_state, r_zalloc, r_zfree, ⟨op, r_op, hop⟩, ⟨ad, r_ad⟩, r_strm,
    ⟨status, r_status, hstatus⟩, ⟨wrap, r_wrap, hwr1, hwr2, hwr3⟩, ⟨gzhd, r_gzhd, hgz⟩,
    ⟨gzidx, method, lastFlush, level, strategy, r_gzidx, r_method, hmeth, r_lf, r_lvl, hl1, hl2, r_strat, hs1, hs2⟩,
    hwg, hpg, hsd, hlmc, harr1, harr2, harr3, harr4, harr5, _, hsym⟩
  rcases hwg with ⟨wbits, wsize0, wmask, winSize, r_wb, r_ws0, r_wm, r_wsz, h9, h15, hws_eq, hwm_eq, hwinsz, r_win,
    hwin_rw, r_prev, hprev_rw, hpev, _, hhash, hgrp⟩
  have e_ws : wsize = wsize0 := Option.some.inj (r_ws.symm.trans r_ws0)
  subst e_ws
  rcases hhash with ⟨insH, hbits, hsize0, hmask, hshift, hblk, _, r_hb, r_hs0, r_hm, r_hsh, h8, h16, hhs_eq, hhm_eq,
    hsh1, hsh2, _, r_head, hhb, hhk, hhp, hhsz, hhal, hhev, _⟩
  have e_hs : hsize = hsize0 := Option.some.inj (r_hs.symm.trans r_hs0)
  subst e_hs
  rcases hgrp with ⟨blockStart, matchLen, prevMatch, matchAvail, strstart, matchStart, lookahead, prevLen,
    maxChain, maxLazy, goodMatch, niceMatch, insert, slid, highWater, wblk, _, r_ml, r_pm, r_ma, _, _, _, r_pl,
    r_mc, r_mlz, r_gm, r_nm, _, _, _, _, _, _, _, _, _, hma01, _, hpl, hml, _, _, hwb, _⟩
  obtain ⟨s', l', i', hw', ih', ms', bs', sl', wblk2, r_ss', r_lk', r_ins', r_hw', r_ih', r_ms', r_bs', r_sl',
    n1, n2, n3, n4, n5, n6, n7, n8, nma, n3l, hwb2, hinit2⟩ := hnew
  rcases hst_rw with ⟨stw, hstw, hstk, hstp, hstsz, hstal⟩
  rw [hstb0] at hstw; cases hstw
  obtain ⟨stm, _⟩ := hbo stblk0 stblk' hstb0 hstb'
  rcases hwin_rw with ⟨wb0, hwb0, hwk, hwp, hwsz, hwal⟩
  obtain ⟨wb1, hwb1, hwm⟩ := hwmeta wb0 hwb0
  have hwbe : wb1 = wblk2 := Option.some.inj (hwb1.symm.trans hwb2)
  subst hwbe
  rcases hprev_rw with ⟨pb0, hpb0, hpk, hpp, hpsz, hpal⟩
  obtain ⟨pb1, hpb1, hpm⟩ := hpmeta pb0 hpb0
  obtain ⟨hb1, hhb1, hhm⟩ := hhmeta hblk hhb
  rcases hpg with ⟨litBuf, pbufSize, pOutOff, pending, symNext, symEnd, optLen, staticLen, matches_, biBuf, biValid,
    biUsed, pblk, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
    c11, c12, hpb, hpbk, hpbp, hpbsz, hpbal, hpend, hsymb⟩
  rcases hsd with ⟨b1, b2, b3, g1, g2, g3, v1, v2, v3, v4, v5, v6⟩
  rcases hlmc with ⟨lmc, dmc, blmc, heapLen, heapMax, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩
  rcases hsym with ⟨sLit, sNext, sOpt, sStat, spblk, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12⟩
  refine ⟨⟨hnd,
    ⟨stblk', hstb', stm.2.2.2.1.trans hstk, stm.2.2.1.trans hstp, by rw [stm.1]; exact hstsz,
      by rw [stm.2.1]; exact hstal⟩,
    (hSF _).trans r_state, (hSF _).trans r_zalloc, (hSF _).trans r_zfree, ⟨op, (hSF _).trans r_op, hop⟩,
    ⟨ad, (hSN _).trans r_ad⟩, (hF _ (by decide)).trans r_strm,
    ⟨status, (hI _ (by decide)).trans r_status, hstatus⟩, ⟨wrap, (hI _ (by decide)).trans r_wrap, hwr1, hwr2, fun hn => (hI _ (by decide)).trans (hwr3 hn)⟩,
    ⟨gzhd, (hF _ (by decide)).trans r_gzhd, hgz⟩,
    ⟨gzidx, method, lastFlush, level, strategy, (hN _ (by decide)).trans r_gzidx, (hN _ (by decide)).trans r_method,
      hmeth, (hI _ (by decide)).trans r_lf, (hI _ (by decide)).trans r_lvl, hl1, hl2,
      (hI _ (by decide)).trans r_strat, hs1, hs2⟩,
    ⟨wbits, wsize, wmask, winSize, (hN _ (by decide)).trans r_wb, (hN _ (by decide)).trans r_ws0,
      (hN _ (by decide)).trans r_wm, (hN _ (by decide)).trans r_wsz, h9, h15, hws_eq, hwm_eq, hwinsz,
      (hF _ (by decide)).trans r_win,
      ⟨wb1, hwb1, hwm.2.2.2.1.trans hwk, hwm.2.2.1.trans hwp, by rw [hwm.1]; exact hwsz, by rw [hwm.2.1]; exact hwal⟩,
      (hF _ (by decide)).trans r_prev,
      ⟨pb1, hpb1, hpm.2.2.2.1.trans hpk, hpm.2.2.1.trans hpp, by rw [hpm.1]; exact hpsz, by rw [hpm.2.1]; exact hpal⟩,
      fun pblk' hp => by rw [hpb1] at hp; cases hp; rw [hpm.2.2.2.2]; exact hpev pb0 hpb0,
      hnp',
      ⟨ih', hbits, hsize, hmask, hshift, hb1, r_ih', (hN _ (by decide)).trans r_hb, (hN _ (by decide)).trans r_hs0,
        (hN _ (by decide)).trans r_hm, (hN _ (by decide)).trans r_hsh, h8, h16, hhs_eq, hhm_eq, hsh1, hsh2, n8,
        (hF _ (by decide)).trans r_head, hhb1, hhm.2.2.2.1.trans hhk, hhm.2.2.1.trans hhp,
        by rw [hhm.1]; exact hhsz, by rw [hhm.2.1]; exact hhal, by rw [hhm.2.2.2.2]; exact hhev, hhd'⟩,
      ⟨bs', matchLen, prevMatch, matchAvail, s', ms', l', prevLen, maxChain, maxLazy, goodMatch, niceMatch, i', sl',
        hw', wb1, r_bs', (hN _ (by decide)).trans r_ml, (hN _ (by decide)).trans r_pm, (hI _ (by decide)).trans r_ma,
        r_ss', r_ms', r_lk', (hN _ (by decide)).trans r_pl, (hN _ (by decide)).trans r_mc,
        (hN _ (by decide)).trans r_mlz, (hN _ (by decide)).trans r_gm, (hI _ (by decide)).trans r_nm, r_ins', r_sl',
        r_hw', n1, by rw [hwinsz]; exact n2, by rw [hwinsz]; exact n3, n4, n5, n6, hma01,
        (nma matchAvail matchLen r_ma r_ml).1, hpl, hml, n7, (nma matchAvail matchLen r_ma r_ml).2.1, hwb1,
        hinit2⟩⟩,
    ⟨litBuf, pbufSize, pOutOff, pending, symNext, symEnd, optLen, staticLen, matches_, biBuf, biValid, biUsed, pblk,
      (hN _ (by decide)).trans q1, (hN _ (by decide)).trans q2, (hF _ (by decide)).trans q3,
      (hF _ (by decide)).trans q4, (hN _ (by decide)).trans q5, (hF _ (by decide)).trans q6,
      (hN _ (by decide)).trans q7, (hN _ (by decide)).trans q8, (hN _ (by decide)).trans q9,
      (hN _ (by decide)).trans q10, (hN _ (by decide)).trans q11, (hN _ (by decide)).trans q12,
      (hI _ (by decide)).trans q13, (hI _ (by decide)).trans q14, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
      hpbf.trans hpb, hpbk, hpbp, hpbsz, hpbal, hpend, hsymb⟩,
    ⟨b1, b2, b3, g1, g2, g3, (hRp 2904 _ (by decide) (by decide)).trans v1, (hRp 2920 _ (by decide) (by decide)).trans v2,
      (hRp 2928 _ (by decide) (by decide)).trans v3, (hRp 2944 _ (by decide) (by decide)).trans v4,
      (hRp 2952 _ (by decide) (by decide)).trans v5, (hRp 2968 _ (by decide) (by decide)).trans v6⟩,
    ⟨lmc, dmc, blmc, heapLen, heapMax, (hR32 2912 (by decide) (by decide)).trans l1,
      (hR32 2936 (by decide) (by decide)).trans l2, (hR32 2960 (by decide) (by decide)).trans l3,
      (hI _ (by decide)).trans l4, (hI _ (by decide)).trans l5, l6, l7, l8, l9⟩,
    fun i hi => let ⟨fc, dl, e1, e2⟩ := harr1 i hi
      ⟨fc, dl, (hR16 _ (by omega) (by omega)).trans e1, (hR16 _ (by omega) (by omega)).trans e2⟩,
    fun i hi => let ⟨fc, dl, e1, e2⟩ := harr2 i hi
      ⟨fc, dl, (hR16 _ (by omega) (by omega)).trans e1, (hR16 _ (by omega) (by omega)).trans e2⟩,
    fun i hi => let ⟨fc, dl, e1, e2⟩ := harr3 i hi
      ⟨fc, dl, (hR16 _ (by omega) (by omega)).trans e1, (hR16 _ (by omega) (by omega)).trans e2⟩,
    fun i hi => let ⟨bv, e1⟩ := harr4 i hi; ⟨bv, (hR16 _ (by omega) (by omega)).trans e1⟩,
    fun i hi => let ⟨bv, e1⟩ := harr5 i hi; ⟨bv, (hR8 _ (by omega) (by omega)).trans e1⟩,
    hchain',
    ⟨sLit, sNext, sOpt, sStat, spblk, (hN _ (by decide)).trans y1, (hN _ (by decide)).trans y2,
      (hN _ (by decide)).trans y3, (hN _ (by decide)).trans y4, hpbf.trans y5, y6, y7, y8, y9,
      fun i hi => (hR16 _ (by omega) (by omega)).trans (y10 i hi),
      fun i hi => (hR16 _ (by omega) (by omega)).trans (y11 i hi),
      fun i hi => (hR16 _ (by omega) (by omega)).trans (y12 i hi)⟩⟩,
    ⟨fun st bv e1 e2 => hbase.1 st bv ((hI _ (by decide)).symm.trans e1) ((hI _ (by decide)).symm.trans e2),
     fun hg st e1 => hbase.2.1 ((hF _ (by decide)).symm.trans hg) st ((hI _ (by decide)).symm.trans e1),
     fun ml ma la lv strat lf bsv ssv insv e1 e2 e3 e4 e5 e6 e7 e8 e9 => ?_⟩, hstrict'⟩
  have ela : la = l' := Option.some.inj (e3.symm.trans r_lk')
  have ebs : bsv = bs' := Option.some.inj (e7.symm.trans r_bs')
  have ess : ssv = s' := Option.some.inj (e8.symm.trans r_ss')
  have eins : insv = i' := Option.some.inj (e9.symm.trans r_ins')
  subst ela ebs ess eins
  obtain ⟨_, _, k3, k4⟩ := nma ma ml ((hI _ (by decide)).symm.trans e2) ((hN _ (by decide)).symm.trans e1)
  exact ⟨k3, fun hma => k4 hma lv strat lf ((hI _ (by decide)).symm.trans e4) ((hI _ (by decide)).symm.trans e5)
    ((hI _ (by decide)).symm.trans e6), n3l⟩

end Zlib.Proof
