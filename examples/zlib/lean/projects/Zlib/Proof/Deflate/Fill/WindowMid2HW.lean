import Zlib.Proof.Deflate.Fill.WindowEntry10

/-!
# `fill_window`: `high_water` tail from the post-insertion mid state (`Zlib.Proof.DeflateFillWindowMid2HW`)

After the insertion loop the real memory differs from the shadow memory in `lookahead`, `insert`,
`ins_h` and the `head` / `prev` entries; the hash-chain facts are carried for the real memory.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 6400000

theorem fw_l3W_disjoint : ∀ g ∈ internalStateSchema.fields,
    g.name ∉ (["lookahead", "insert", "ins_h"] : List String) →
    ∀ f ∈ internalStateSchema.fields, f.name ∈ (["lookahead", "insert", "ins_h"] : List String) →
      g.off + g.sz ≤ f.off ∨ f.off + f.sz ≤ g.off := by
  decide

theorem fw_l4W_disjoint : ∀ g ∈ internalStateSchema.fields,
    g.name ∉ (["lookahead", "insert", "ins_h", "high_water"] : List String) →
    ∀ f ∈ internalStateSchema.fields, f.name ∈ (["lookahead", "insert", "ins_h", "high_water"] : List String) →
      g.off + g.sz ≤ f.off ∨ f.off + f.sz ≤ g.off := by
  decide

theorem fw_hw_winL2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {mV m1 m2 m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {s look lV hw winSize : Nat} {wblk wblk2 : Block} {vals : FieldVals} {stb1 : Block}
    {ins1 ih1 hsize1 wsize1 mt1 : Nat} {lv1 : Int}
    (hwin : DeflateWindowInv' prog.tags gEnv mV (.ptr sb soff) dw)
    (hrel : ∀ x, x ≠ dw.stBid → x ≠ dw.prevBid → x ≠ dw.headBid → (mV.blocks x).isSome →
      m1.blocks x = mV.blocks x)
    (hpmeta1 : ∀ pblk, mV.blocks dw.prevBid = some pblk → ∃ pblk', m1.blocks dw.prevBid = some pblk' ∧
      BlockMetaEq pblk pblk')
    (hhmeta1 : ∀ hblk, mV.blocks dw.headBid = some hblk → ∃ hblk', m1.blocks dw.headBid = some hblk' ∧
      BlockMetaEq hblk hblk')
    (hboV : StBytesOutside mV m1 dw.stBid 0 internalStateSchema ["lookahead", "insert", "ins_h"])
    (hst1 : m1.blocks dw.stBid = some stb1)
    (r_lkV : readNatField? prog.tags mV (.ptr dw.stBid 0) "internal_state" "lookahead" = some lV)
    (hlV : lV ≤ look) (hfitR : s + look ≤ winSize)
    (hinitR : ∀ j < max hw (s + look), ∃ u : UInt8, wblk.bytes j = .byte u)
    (r_ins1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "insert" = some ins1)
    (r_ih1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "ins_h" = some ih1)
    (r_hs1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize1)
    (r_ws1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize1)
    (r_lv1 : readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "level" = some lv1)
    (r_mt1 : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "matches" = some mt1)
    (hins1 : ins1 ≤ s) (hih1 : ih1 < hsize1) (h3R : 3 ≤ look → ins1 = 0)
    (hnp1 : NonPtrBytes m1 dw.prevBid (2 * wsize1))
    (hhs1 : FwHashState prog.tags m1 dw.headBid dw.prevBid hsize1 wsize1 s ins1 (lv1 ≠ 0 ∨ mt1 = 0)
      (lv1 = 0 ∧ mt1 = 1))
    (hhz1 : FwHorizon prog.tags m1 dw.headBid hsize1 wsize1 (s + look) (lv1 ≠ 0 ∨ mt1 = 0)
      (lv1 = 0 ∧ mt1 = 1))
    (hsbn : sb ∉ dw.ownedList) (hsbS : (mV.blocks sb).isSome)
    (r_ss : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" = some s)
    (r_lk : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (r_hw : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "high_water" = some hw)
    (r_wz : readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "window_size" = some winSize)
    (hwb : m1.blocks dw.winBid = some wblk)
    (hnext : m1.nextBlock ≤ m2.nextBlock)
    (e2 : ∀ x, x ≠ dw.winBid → m2.blocks x = m1.blocks x)
    (hwb2 : m2.blocks dw.winBid = some wblk2)
    (hbw : BlockWrittenAt wblk wblk2 (Int64.ofInt ((fwZeroRange winSize (s + look) hw).1 : Int))
      (List.replicate (fwZeroRange winSize (s + look) hw).2 (.byte 0)))
    (shb : SymHeap1B prog.tags m2 os m3 os dw.stBid 0 internalStateSchema vals ["high_water"])
    (hv : vals "high_water" = some (.int .u64 (BitVec.ofNat 64 (fwHighWater winSize (s + look) hw)))) :
    DeflateWindowInv' prog.tags gEnv m3 (.ptr sb soff) dw ∧
    (∀ x, x ≠ dw.winBid → x ≠ dw.stBid → (m1.blocks x).isSome → m3.blocks x = m1.blocks x) ∧
    readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "high_water" =
      some (fwHighWater winSize (s + look) hw) ∧
    (∀ g, g ≠ "high_water" →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
        readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" g) ∧
    LocalEffect m1 m3 os os [] (fun b => b = dw.winBid ∨ b = dw.stBid) (fun _ => False) (fun _ => False) := by
  have hok := internalStateLayoutOK_of_init h
  have hcomp : StructSchemaComplete prog.tags internalStateSchema :=
    h.base.prog_tags_eq ▸ internalStateSchemaComplete
  have hstV : ∃ b, mV.blocks dw.stBid = some b := by
    rcases hwin.1 with ⟨_, ⟨b, hb, _⟩, _⟩; exact ⟨b, hb⟩
  obtain ⟨stbV, hstbV⟩ := hstV
  have hFV := fw_stFrameGen fw_l3W_disjoint hok hcomp hboV (fun x hx => hx) hstbV hst1
  have r_ssV := (fw_readNat_congr (hFV _ (by decide))).symm.trans r_ss
  have r_hwV := (fw_readNat_congr (hFV _ (by decide))).symm.trans r_hw
  have r_wzV := (fw_readNat_congr (hFV _ (by decide))).symm.trans r_wz
  have hwbV : mV.blocks dw.winBid = some wblk := by
    rcases hwin.1 with ⟨hnd, _, _, _, _, _, _, _, _, _, _, _, hwg, _⟩
    rcases hwg with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨wbV, hwbV0, _⟩, _⟩
    have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
    have e := hrel _ (fun e => hnd'.1.1 e.symm) hnd'.2.1.1 hnd'.2.1.2.1 (by rw [hwbV0]; rfl)
    rw [hwb, hwbV0] at e
    rw [hwbV0, e]
  have hwin0 := hwin
  obtain ⟨hcore, hbase, hstrict⟩ := hwin0
  rcases hcore with ⟨hnd, hst_rw, _, _, _, _, _, _, _, _, _,
    ⟨_, _, lastFlush, level, strategy, _, _, _, r_lf, r_lvl, _, _, r_strat, _, _⟩,
    hwg, hpg, _, _, _, _, _, _, _, hchain, _⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, pblk, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hpb, _⟩ := hpg
  rcases hwg with ⟨wbits, wsize, _, winSize0, _, r_ws, _, r_wz0, h9, h15, hws_eq, _, hwinsz, _, hwin_rw, r_prev,
    hprev_rw, _, hnp, hhash, hgrp⟩
  have e_wz : winSize0 = winSize := Option.some.inj (r_wz0.symm.trans r_wzV)
  subst e_wz
  rcases hhash with ⟨insH, _, hsize, _, _, hblkV, r_ih, _, r_hs, _, _, _, _, _, _, _, _, hih_lt, r_head, hhb, _, _,
    _, _, _, hhd⟩
  have e_ws1 : wsize = wsize1 := Option.some.inj (r_ws.symm.trans ((fw_readNat_congr (hFV _ (by decide))).symm.trans r_ws1))
  have e_hs1 : hsize = hsize1 := Option.some.inj (r_hs.symm.trans ((fw_readNat_congr (hFV _ (by decide))).symm.trans r_hs1))
  subst e_ws1 e_hs1
  rcases hgrp with ⟨blockStart, matchLen, _, matchAvail, strstart, matchStart, lookahead, _, _, _, _, _, insert, slid,
    highWater, wblk0, r_bs0, r_ml, _, r_ma, r_ss0, r_ms0, r_lk0, _, _, _, _, _, r_ins0, r_sl0, r_hw0, hins_le, hfit,
    hhw, hfit2, hbs0, hbs30, _, hma_ss, _, _, hsl01, hd, hwb0, hinit⟩
  have e_ss : s = strstart := Option.some.inj (r_ssV.symm.trans r_ss0)
  have e_lk : lV = lookahead := Option.some.inj (r_lkV.symm.trans r_lk0)
  have e_hw : hw = highWater := Option.some.inj (r_hwV.symm.trans r_hw0)
  subst e_ss e_lk e_hw
  have e_wb : wblk = wblk0 := Option.some.inj (hwbV.symm.trans hwb0)
  subst e_wb
  have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  obtain ⟨⟨hsw, hsp_, hsh, hspb, _⟩, ⟨hwp, hwh, hwpb, _⟩, ⟨hph, hppb, _⟩, ⟨hhpb, _⟩, _⟩ := hnd'
  rcases hst_rw with ⟨stb0, hstb0, _, _, _, _⟩
  have hst2 : m2.blocks dw.stBid = some stb1 := (e2 _ hsw).trans hst1
  have hle3 := shb.sh.eff_block
  obtain ⟨stb3, hst3, _⟩ := hle3.2.2.2.1 dw.stBid stb1 hst2 (Or.inr rfl) (fun h => h)
  have hm3 : ∀ x, x ≠ dw.stBid → (m2.blocks x).isSome → m3.blocks x = m2.blocks x :=
    fun x hx hs => hle3.2.2.1 x hs (by simp [TouchesBlock]) hx (fun h => h)
  have hframe : ∀ x, x ≠ dw.winBid → x ≠ dw.stBid → (m1.blocks x).isSome → m3.blocks x = m1.blocks x :=
    fun x h1 h2 hs => (hm3 x h2 (by rw [e2 x h1]; exact hs)).trans (e2 x h1)
  rcases hprev_rw with ⟨pb0, hpb0, _, _, _, _⟩
  obtain ⟨pb1, hpb1, hpm1⟩ := hpmeta1 pb0 hpb0
  obtain ⟨hb1, hhb1, hhm1⟩ := hhmeta1 hblkV hhb
  have hpv3 : m3.blocks dw.prevBid = m1.blocks dw.prevBid :=
    hframe _ (Ne.symm hwp) (Ne.symm hsp_) (by rw [hpb1]; rfl)
  have hhd3 : m3.blocks dw.headBid = m1.blocks dw.headBid :=
    hframe _ (Ne.symm hwh) (Ne.symm hsh) (by rw [hhb1]; rfl)
  have hwn3 : m3.blocks dw.winBid = some wblk2 := by rw [hm3 _ (Ne.symm hsw) (by rw [hwb2]; rfl), hwb2]
  have hbo13 : StBytesOutside m1 m3 dw.stBid 0 internalStateSchema ([] ++ ["high_water"]) :=
    StBytesOutside.trans ⟨_, hst2⟩ (StBytesOutside.of_blocks_eq (e2 _ hsw) (StBytesOutside.refl m1 _ _ _))
      shb.bytesOut
  have hF := fw_stFrameHW hok hcomp hbo13 hst1 hst3
  have hbo3 : StBytesOutside mV m3 dw.stBid 0 internalStateSchema
      (["lookahead", "insert", "ins_h"] ++ ([] ++ ["high_water"])) :=
    StBytesOutside.trans ⟨_, hst1⟩ hboV hbo13
  have hFL := fw_stFrameGen fw_l4W_disjoint hok hcomp hbo3
    (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide) hstbV hst3
  have hN : ∀ g, g ∉ (["lookahead", "insert", "ins_h", "high_water"] : List String) →
      readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
      readNatField? prog.tags mV (.ptr dw.stBid 0) "internal_state" g := fun g hg => fw_readNat_congr (hFL g hg)
  have hI : ∀ g, g ∉ (["lookahead", "insert", "ins_h", "high_water"] : List String) →
      readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
      readIntField? prog.tags mV (.ptr dw.stBid 0) "internal_state" g := fun g hg => fw_readInt_congr (hFL g hg)
  have r3_lk : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look :=
    (fw_readNat_congr (hF _ (by decide))).trans r_lk
  have r3_ins : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "insert" = some ins1 :=
    (fw_readNat_congr (hF _ (by decide))).trans r_ins1
  have r3_ih : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "ins_h" = some ih1 :=
    (fw_readNat_congr (hF _ (by decide))).trans r_ih1
  have hcur : s + look ≤ winSize0 := hfitR
  have hhw' : hw ≤ winSize0 := hhw
  have hpow_hi : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) h15
  have hw15 : wsize ≤ 32768 := by rw [hws_eq]; exact hpow_hi
  have hwz : winSize0 ≤ 65536 := by rw [hwinsz]; omega
  have hspec := fwHighWater_spec hcur hhw'
  have hcov := fwZeroRange_cover hcur hhw'
  have r3_hw : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "high_water" =
      some (fwHighWater winSize0 (s + look) hw) :=
    shb.sh.sAt.readNatField?_u64 (fld := "high_water") rfl (by deflate_schema_field_tac) hv
      ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by have := hspec.2.1; omega)))
  have hbase3 := hbase.2.2 matchLen matchAvail lV level strategy lastFlush blockStart s insert
    r_ml r_ma r_lkV r_lvl r_strat r_lf r_bs0 r_ssV r_ins0
  have hlo : (Int64.ofInt ((fwZeroRange winSize0 (s + look) hw).1 : Int)).toInt.toNat =
      (fwZeroRange winSize0 (s + look) hw).1 := by
    rw [int64_ofInt_toInt (by omega) (by have := hcov.1; omega), Int.toNat_natCast]
  have hnew : FwNewVals prog.tags mV m3 dw wsize hsize := by
    refine ⟨s, look, ins1, fwHighWater winSize0 (s + look) hw, ih1, matchStart, blockStart, slid, wblk2,
      (hN _ (by decide)).trans r_ss0, r3_lk, r3_ins, r3_hw,
      r3_ih, (hN _ (by decide)).trans r_ms0, (hI _ (by decide)).trans r_bs0,
      (hI _ (by decide)).trans r_sl0, hins1, by rw [← hwinsz]; exact hfitR,
      by rw [← hwinsz]; exact hspec.2.1, hspec.2.2.2, hbs0, hbs30, hsl01, hih1,
      ?_, h3R, hwn3, ?_⟩
    · intro ma ml e1 e2'
      have ema : matchAvail = ma := Option.some.inj (r_ma.symm.trans e1)
      have eml : matchLen = ml := Option.some.inj (r_ml.symm.trans e2')
      subst ema eml
      refine ⟨hma_ss, hd, fun h3 => ⟨(hbase3.1 h3).1, by have := (hbase3.1 h3).2; omega⟩,
        fun hma lv st lf f1 f2 f3 => ?_⟩
      exact (hbase.2.2 matchLen matchAvail lV lv st lf blockStart s insert
          r_ml r_ma r_lkV f1 f2 f3 r_bs0 r_ssV r_ins0).2.1 hma
    · intro j hj
      rw [hbw.2 j, hlo]
      simp only [List.length_replicate]
      by_cases hin : (fwZeroRange winSize0 (s + look) hw).1 ≤ j ∧
          j < (fwZeroRange winSize0 (s + look) hw).1 + (fwZeroRange winSize0 (s + look) hw).2
      · have hlt : j - (fwZeroRange winSize0 (s + look) hw).1 < (fwZeroRange winSize0 (s + look) hw).2 := by
          omega
        simp only [hin, and_self, ↓reduceIte, List.getElem?_replicate, hlt, Option.getD_some]
        exact ⟨0, rfl⟩
      · simp only [hin, ↓reduceIte]
        rcases hcov.2.1 j hj with hlt | hr
        · exact hinitR j hlt
        · exact absurd hr hin
  have hchain' : ∀ level matches_ wsize' hsize' strstart' insert',
      readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "level" = some level →
      readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "matches" = some matches_ →
      readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize' →
      readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize' →
      readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart' →
      readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "insert" = some insert' →
      ((level ≠ 0 ∨ matches_ = 0) →
        ValidPrevChain prog.tags m3 dw.headBid dw.prevBid hsize' wsize' strstart') ∧
      (level = 0 ∧ matches_ = 1 →
        SlidOnceValid prog.tags m3 dw.headBid dw.prevBid hsize' wsize' strstart' insert') := by
    intro lv mt w' hs' s'' i'' f1 f2 f3 f4 f5 f6
    rw [fw_readInt_congr (hF _ (by decide))] at f1
    rw [fw_readNat_congr (hF _ (by decide))] at f2 f3 f4 f5 f6
    have e1 : lv1 = lv := Option.some.inj (r_lv1.symm.trans f1)
    have e2 : mt1 = mt := Option.some.inj (r_mt1.symm.trans f2)
    have e3 : wsize = w' := Option.some.inj (r_ws1.symm.trans f3)
    have e4 : hsize = hs' := Option.some.inj (r_hs1.symm.trans f4)
    have e5 : s = s'' := Option.some.inj (r_ss.symm.trans f5)
    have e6 : ins1 = i'' := Option.some.inj (r_ins1.symm.trans f6)
    subst e1 e2 e3 e4 e5 e6
    exact ⟨fun hc1 => (hhs1.1 hc1).congr_blocks hhd3 hpv3, fun hc2 => (hhs1.2.1 hc2).congr_blocks hhd3 hpv3⟩
  have hhz' : DeflateHeadHorizon prog.tags m3 dw := by
    intro lv mt hs' w' s'' l'' f1 f2 f3 f4 f5 f6
    rw [fw_readInt_congr (hF _ (by decide))] at f1
    rw [fw_readNat_congr (hF _ (by decide))] at f2 f3 f4 f5 f6
    have e1 : lv1 = lv := Option.some.inj (r_lv1.symm.trans f1)
    have e2 : mt1 = mt := Option.some.inj (r_mt1.symm.trans f2)
    have e3 : hsize = hs' := Option.some.inj (r_hs1.symm.trans f3)
    have e4 : wsize = w' := Option.some.inj (r_ws1.symm.trans f4)
    have e5 : s = s'' := Option.some.inj (r_ss.symm.trans f5)
    have e6 : look = l'' := Option.some.inj (r_lk.symm.trans f6)
    subst e1 e2 e3 e4 e5 e6
    refine ⟨fun hc1 i hi => ?_, fun hc2 i hi => ?_⟩
    · obtain ⟨v0, hr0, hc0⟩ := hhz1.1 hc1 i hi
      exact ⟨v0, by rw [readVal_eq_of_blocks_eq prog.tags hhd3]; exact hr0, hc0⟩
    · obtain ⟨v0, hr0, hc0⟩ := hhz1.2 hc2 i hi
      exact ⟨v0, by rw [readVal_eq_of_blocks_eq prog.tags hhd3]; exact hr0, hc0⟩
  have hstrict' : DeflateStrictHeadExtra' prog.tags m3 dw := by
    refine ⟨?_, hhz'⟩
    show DeflateStrictHeadCore prog.tags m3 dw
    dsimp only [DeflateStrictHeadCore]
    intro lv mt hs' w' s'' i'' f1 f2 f3 f4 f5 f6
    rw [fw_readInt_congr (hF _ (by decide))] at f1
    rw [fw_readNat_congr (hF _ (by decide))] at f2 f3 f4 f5 f6
    have e1 : lv1 = lv := Option.some.inj (r_lv1.symm.trans f1)
    have e2 : mt1 = mt := Option.some.inj (r_mt1.symm.trans f2)
    have e3 : hsize = hs' := Option.some.inj (r_hs1.symm.trans f3)
    have e4 : wsize = w' := Option.some.inj (r_ws1.symm.trans f4)
    have e5 : s = s'' := Option.some.inj (r_ss.symm.trans f5)
    have e6 : ins1 = i'' := Option.some.inj (r_ins1.symm.trans f6)
    subst e1 e2 e3 e4 e5 e6
    refine ⟨fun hc1 i hi => ?_, fun hc2 => (hhs1.2.1 hc2).congr_blocks hhd3 hpv3⟩
    obtain ⟨v0, hr0, hc0⟩ := hhs1.2.2.1 hc1 i hi
    exact ⟨v0, by rw [readVal_eq_of_blocks_eq prog.tags hhd3]; exact hr0, hc0⟩
  have hpbf : m3.blocks dw.pbufBid = mV.blocks dw.pbufBid :=
    (hframe _ (Ne.symm hwpb) (Ne.symm hspb)
      (by rw [hrel _ (Ne.symm hspb) (Ne.symm hppb) (Ne.symm hhpb) (by rw [hpb]; rfl), hpb]; rfl)).trans
      (hrel _ (Ne.symm hspb) (Ne.symm hppb) (Ne.symm hhpb) (by rw [hpb]; rfl))
  have heff12 := fw_winWrite_eff (os := os) hnext e2 hwb hwb2 hbw
  have heff : LocalEffect m1 m3 os os [] (fun b => b = dw.winBid ∨ b = dw.stBid) (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_blocks_noAlloc heff12 hle3 (fun _ h => Or.inl h) (fun _ h => Or.inr h)
  have hsbne : sb ≠ dw.stBid := fun h => hsbn (h ▸ by simp [DeflateWitness.ownedList])
  have hsbnp : sb ≠ dw.prevBid := fun h => hsbn (h ▸ by simp [DeflateWitness.ownedList])
  have hsbnh : sb ≠ dw.headBid := fun h => hsbn (h ▸ by simp [DeflateWitness.ownedList])
  refine ⟨fwWin_transfer hok hcomp hwin hbo3
    (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide) ⟨_, hst3⟩
    ((hframe sb (fun h => hsbn (h ▸ by simp [DeflateWitness.ownedList])) hsbne
      (by rw [hrel _ hsbne hsbnp hsbnh hsbS]; exact hsbS)).trans (hrel _ hsbne hsbnp hsbnh hsbS)) hpbf
    (fun wb hw => by rw [hwbV] at hw; cases hw; exact ⟨wblk2, hwn3, hbw.1⟩)
    (fun pb hp => by rw [hpb0] at hp; cases hp; exact ⟨pb1, hpv3.trans hpb1, hpm1⟩)
    (fun hb hp => by rw [hhb] at hp; cases hp; exact ⟨hb1, hhd3.trans hhb1, hhm1⟩)
    r_ws r_hs (NonPtrBytes.congr_block hpv3 hnp1)
    (fun i hi => let ⟨v0, hr0, hl0⟩ := hhs1.2.2.2 i hi
      ⟨v0, by rw [readVal_eq_of_blocks_eq prog.tags hhd3]; exact hr0, hl0⟩)
    hnew hchain' hstrict', hframe, r3_hw, hF, heff⟩


end Zlib.Proof
