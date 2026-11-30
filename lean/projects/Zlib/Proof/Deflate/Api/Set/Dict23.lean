import Zlib.Proof.Deflate.Api.Set.Dict22

/-!
# `deflateSetDictionary`: the exit invariant (`Zlib.Proof.DeflateApiSetDict23`)

`dapiT_transfer` (adapted from `dapiW_transfer`): the window invariant after the tail's stores
(`strstart += lookahead; block_start = strstart; insert = lookahead; lookahead = 0; match_length = prev_length = 2;
match_available = 0; wrap = wrap`). `sdTailInv_holds` adds the idle-lookahead clause and closes `SDTailInv`.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- State fields the tail may write. -/
def sdTChanged : List String :=
  ["match_available", "match_length", "prev_length", "lookahead", "insert", "block_start", "strstart", "wrap"]

theorem dapiT_changed_ranges : ∀ f ∈ internalStateSchema.fields, f.name ∈ sdTChanged →
    (f.off + f.sz ≤ 188 ∨ 5932 ≤ f.off) := by
  decide

theorem dapiT_fields_disjoint : ∀ g ∈ internalStateSchema.fields, g.name ∉ sdTChanged →
    ∀ f ∈ internalStateSchema.fields, f.name ∈ sdTChanged → g.off + g.sz ≤ f.off ∨ f.off + f.sz ≤ g.off := by
  decide

theorem dapiT_stFrame {tags : TypeEnv} {m m' : Mem} {st : BlockId} {w : List String} {blk0 blk : Block}
    (hok : StructLayoutOK tags internalStateSchema) (hcomp : StructSchemaComplete tags internalStateSchema)
    (hbo : StBytesOutside m m' st 0 internalStateSchema w) (hw : ∀ x ∈ w, x ∈ sdTChanged)
    (hb0 : m.blocks st = some blk0) (hb : m'.blocks st = some blk) :
    (∀ g, g ∉ sdTChanged →
      readField? tags m' (.ptr st 0) "internal_state" g = readField? tags m (.ptr st 0) "internal_state" g) ∧
    (∀ (offN : Nat) (ty : CTy), 188 ≤ offN → offN + sizeofTy tags ty ≤ 5932 →
      Sem.readVal tags m' st (Int64.ofNat offN) ty = Sem.readVal tags m st (Int64.ofNat offN) ty) := by
  refine ⟨fun g hg => ?_, fun offN ty h1 h2 => ?_⟩
  · unfold readField?
    rw [show (CTy.structTy "internal_state") = internalStateSchema.ty from rfl]
    cases hfl : fieldLayout? tags internalStateSchema.ty g with
    | none => rfl
    | some p =>
      obtain ⟨foff, fty⟩ := p
      obtain ⟨fd, hmem, hname, hoff, hty⟩ := hcomp g foff fty hfl
      subst hoff hty
      dsimp only [bind, Option.bind]
      rw [fw_int64_ofInt_nat]
      have hsz := (hok.fieldSizesAligns fd hmem).1
      refine StBytesOutside.readVal_disjoint_zero hb0 hb hbo (by have := fw_fields_off_lt fd hmem; omega) ?_
      intro f hf hfw
      rw [hsz]
      exact dapiT_fields_disjoint fd hmem (hname ▸ hg) f hf (hw _ hfw)
  · refine StBytesOutside.readVal_disjoint_zero hb0 hb hbo (by omega) ?_
    intro f hf hfw
    have := dapiT_changed_ranges f hf (hw _ hfw)
    omega

set_option maxHeartbeats 8000000 in
theorem dapiT_transfer {tags : TypeEnv} {gEnv : Env} {m m' : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {w : List String} {wsize hsize : Nat}
    (hok : StructLayoutOK tags internalStateSchema) (hcomp : StructSchemaComplete tags internalStateSchema)
    (hwin : DeflateWindowInv' tags gEnv m (.ptr sb soff) dw)
    (hbo : StBytesOutside m m' dw.stBid 0 internalStateSchema w) (hw : ∀ x ∈ w, x ∈ sdTChanged)
    (hst' : ∃ blk, m'.blocks dw.stBid = some blk)
    (hsbF : ∀ g ∈ (["state", "zalloc", "zfree", "opaque", "adler"] : List String),
      readField? tags m' (.ptr sb soff) "z_stream_s" g = readField? tags m (.ptr sb soff) "z_stream_s" g)
    (hpbf : m'.blocks dw.pbufBid = m.blocks dw.pbufBid)
    (hwin_b : m'.blocks dw.winBid = m.blocks dw.winBid)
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
    {ss0 la0 : Nat}
    (r_ss0 : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss0)
    (r_lk0 : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some la0)
    (r_ss' : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss0 + la0))
    (r_lk' : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0)
    (r_ins' : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "insert" = some la0)
    (r_bs' : readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "block_start" = some ((ss0 + la0 : Nat) : Int))
    (r_ml' : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "match_length" = some 2)
    (r_pl' : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "prev_length" = some 2)
    (r_ma' : readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "match_available" = some 0)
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
    (hstrict' : DeflateStrictHeadExtra' tags m' dw)
    (hwrap' : ∃ wr, readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "wrap" = some wr ∧ -2 ≤ wr ∧ wr ≤ 2 ∧
      (wr < 0 → readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "status" = some 666)) :
    DeflateWindowInv' tags gEnv m' (.ptr sb soff) dw := by
  obtain ⟨hcore, hbase, _⟩ := hwin
  have hst0 := hcore.2.1
  obtain ⟨stblk0, hstb0, _⟩ := hst0
  obtain ⟨stblk', hstb'⟩ := hst'
  obtain ⟨hF, hR⟩ := dapiT_stFrame hok hcomp hbo hw hstb0 hstb'
  have hN : ∀ g, g ∉ sdTChanged →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" g = readNatField? tags m (.ptr dw.stBid 0) "internal_state" g :=
    fun g hg => by unfold readNatField?; rw [hF g hg]
  have hI : ∀ g, g ∉ sdTChanged →
      readIntField? tags m' (.ptr dw.stBid 0) "internal_state" g = readIntField? tags m (.ptr dw.stBid 0) "internal_state" g :=
    fun g hg => by unfold readIntField?; rw [hF g hg]
  have hR16 : ∀ offN, 188 ≤ offN → offN + 2 ≤ 5932 →
      Sem.readVal tags m' dw.stBid (Int64.ofNat offN) (.int .u16) = Sem.readVal tags m dw.stBid (Int64.ofNat offN) (.int .u16) :=
    fun offN h1 h2 => hR offN _ h1 (by rw [sizeofTy_int]; exact h2)
  have hR8 : ∀ offN, 188 ≤ offN → offN + 1 ≤ 5932 →
      Sem.readVal tags m' dw.stBid (Int64.ofNat offN) (.int .u8) = Sem.readVal tags m dw.stBid (Int64.ofNat offN) (.int .u8) :=
    fun offN h1 h2 => hR offN _ h1 (by rw [sizeofTy_int]; exact h2)
  have hR32 : ∀ offN, 188 ≤ offN → offN + 4 ≤ 5932 →
      Sem.readVal tags m' dw.stBid (Int64.ofNat offN) (.int .i32) = Sem.readVal tags m dw.stBid (Int64.ofNat offN) (.int .i32) :=
    fun offN h1 h2 => hR offN _ h1 (by rw [sizeofTy_int]; exact h2)
  have hRp : ∀ offN (el : CTy), 188 ≤ offN → offN + 8 ≤ 5932 →
      Sem.readVal tags m' dw.stBid (Int64.ofNat offN) (.ptr el) = Sem.readVal tags m dw.stBid (Int64.ofNat offN) (.ptr el) :=
    fun offN el h1 h2 => hR offN _ h1 (by rw [sizeofTy_ptr]; exact h2)
  rcases hcore with ⟨hnd, hst_rw, r_state, r_zalloc, r_zfree, ⟨op, r_op, hop⟩, ⟨ad, r_ad⟩, r_strm,
    ⟨status, r_status, hstatus⟩, ⟨wrap, r_wrap, hwr1, hwr2⟩, ⟨gzhd, r_gzhd, hgz⟩,
    ⟨gzidx, method, lastFlush, level, strategy, r_gzidx, r_method, hmeth, r_lf, r_lvl, hl1, hl2, r_strat, hs1, hs2⟩,
    hwg, hpg, hsd, hlmc, harr1, harr2, harr3, harr4, harr5, _, hsym⟩
  rcases hwg with ⟨wbits, wsize0, wmask, winSize, r_wb, r_ws0, r_wm, r_wsz, h9, h15, hws_eq, hwm_eq, hwinsz, r_win,
    hwin_rw, r_prev, hprev_rw, hpev, _, hhash, hgrp⟩
  have e_ws : wsize = wsize0 := Option.some.inj (r_ws.symm.trans r_ws0)
  subst e_ws
  rcases hhash with ⟨insH, hbits, hsize0, hmask, hshift, hblk, r_ih0, r_hb, r_hs0, r_hm, r_hsh, h8, h16, hhs_eq, hhm_eq,
    hsh1, hsh2, hih0, r_head, hhb, hhk, hhp, hhsz, hhal, hhev, _⟩
  have e_hs : hsize = hsize0 := Option.some.inj (r_hs.symm.trans r_hs0)
  subst e_hs
  rcases hgrp with ⟨blockStart, matchLen, prevMatch, matchAvail, strstart, matchStart, lookahead, prevLen,
    maxChain, maxLazy, goodMatch, niceMatch, insert, slid, highWater, wblk, _, _, r_pm, _, r_ss, r_ms, r_lk, _,
    r_mc, r_mlz, r_gm, r_nm, _, r_sl, r_hw, _, q32, q33, q34, _, _, _, _, _, _, q41, _, hwb, hinit0⟩
  have es0 : strstart = ss0 := Option.some.inj (r_ss.symm.trans r_ss0)
  have el0 : lookahead = la0 := Option.some.inj (r_lk.symm.trans r_lk0)
  subst strstart lookahead
  rcases hst_rw with ⟨stw, hstw, hstk, hstp, hstsz, hstal⟩
  rw [hstb0] at hstw; cases hstw
  obtain ⟨stm, _⟩ := hbo stblk0 stblk' hstb0 hstb'
  rcases hwin_rw with ⟨wb0, hwb0, hwk, hwp, hwsz, hwal⟩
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
    (hsbF "state" (by simp)).trans r_state, (hsbF "zalloc" (by simp)).trans r_zalloc,
    (hsbF "zfree" (by simp)).trans r_zfree, ⟨op, (hsbF "opaque" (by simp)).trans r_op, hop⟩,
    ⟨ad, (dapiW_nat_of_eq (hsbF "adler" (by simp))).trans r_ad⟩, (hF _ (by decide)).trans r_strm,
    ⟨status, (hI _ (by decide)).trans r_status, hstatus⟩, hwrap',
    ⟨gzhd, (hF _ (by decide)).trans r_gzhd, hgz⟩,
    ⟨gzidx, method, lastFlush, level, strategy, (hN _ (by decide)).trans r_gzidx, (hN _ (by decide)).trans r_method,
      hmeth, (hI _ (by decide)).trans r_lf, (hI _ (by decide)).trans r_lvl, hl1, hl2,
      (hI _ (by decide)).trans r_strat, hs1, hs2⟩,
    ⟨wbits, wsize, wmask, winSize, (hN _ (by decide)).trans r_wb, (hN _ (by decide)).trans r_ws0,
      (hN _ (by decide)).trans r_wm, (hN _ (by decide)).trans r_wsz, h9, h15, hws_eq, hwm_eq, hwinsz,
      (hF _ (by decide)).trans r_win,
      ⟨wb0, hwin_b.trans hwb0, hwk, hwp, hwsz, hwal⟩,
      (hF _ (by decide)).trans r_prev,
      ⟨pb1, hpb1, hpm.2.2.2.1.trans hpk, hpm.2.2.1.trans hpp, by rw [hpm.1]; exact hpsz, by rw [hpm.2.1]; exact hpal⟩,
      fun pblk' hp => by rw [hpb1] at hp; cases hp; rw [hpm.2.2.2.2]; exact hpev pb0 hpb0,
      hnp',
      ⟨insH, hbits, hsize, hmask, hshift, hb1, (hN _ (by decide)).trans r_ih0, (hN _ (by decide)).trans r_hb, (hN _ (by decide)).trans r_hs0,
        (hN _ (by decide)).trans r_hm, (hN _ (by decide)).trans r_hsh, h8, h16, hhs_eq, hhm_eq, hsh1, hsh2, hih0,
        (hF _ (by decide)).trans r_head, hhb1, hhm.2.2.2.1.trans hhk, hhm.2.2.1.trans hhp,
        by rw [hhm.1]; exact hhsz, by rw [hhm.2.1]; exact hhal, by rw [hhm.2.2.2.2]; exact hhev, hhd'⟩,
      ⟨((ss0 + la0 : Nat) : Int), 2, prevMatch, 0, ss0 + la0, matchStart, 0, 2, maxChain, maxLazy, goodMatch,
        niceMatch, la0, slid, highWater, wblk, r_bs', r_ml', (hN _ (by decide)).trans r_pm, r_ma', r_ss',
        (hN _ (by decide)).trans r_ms, r_lk', r_pl', (hN _ (by decide)).trans r_mc,
        (hN _ (by decide)).trans r_mlz, (hN _ (by decide)).trans r_gm, (hI _ (by decide)).trans r_nm, r_ins',
        (hI _ (by decide)).trans r_sl, (hN _ (by decide)).trans r_hw, by omega, by omega, q33, by omega,
        by simp, by simp, Or.inl rfl, fun h => absurd h (by decide), by decide, by decide, q41,
        fun h => absurd h.1 (by decide), hwin_b.trans hwb, hinit0⟩⟩,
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
     fun ml ma la lv strat lf bsv ssv insv e1 e2 e3 e4 e5 e6 e7 e8 e9 =>
      ⟨fun h => absurd h (by rw [Option.some.inj (e1.symm.trans r_ml')]; decide),
       fun h => absurd h (by rw [Option.some.inj (e2.symm.trans r_ma')]; decide),
       fun h => absurd h (by rw [Option.some.inj (e3.symm.trans r_lk')]; decide)⟩⟩, hstrict'⟩

end Zlib.Proof.DeflateApi
