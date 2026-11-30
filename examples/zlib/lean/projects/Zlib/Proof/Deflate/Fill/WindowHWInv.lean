import Zlib.Proof.Deflate.Fill.WindowPost0

/-!
# `fill_window`: `DeflateWindowInv'` across the `high_water` zero-fill (`Zlib.Proof.DeflateFillWindowHWInv`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 6400000

theorem fw_hwW_disjoint : ∀ g ∈ internalStateSchema.fields, g.name ∉ (["high_water"] : List String) →
    ∀ f ∈ internalStateSchema.fields, f.name ∈ (["high_water"] : List String) →
      g.off + g.sz ≤ f.off ∨ f.off + f.sz ≤ g.off := by
  decide

theorem fw_stFrameHW {tags : TypeEnv} {m m' : Mem} {st : BlockId} {blk0 blk : Block}
    (hok : StructLayoutOK tags internalStateSchema) (hcomp : StructSchemaComplete tags internalStateSchema)
    (hbo : StBytesOutside m m' st 0 internalStateSchema ["high_water"])
    (hb0 : m.blocks st = some blk0) (hb : m'.blocks st = some blk) :
    ∀ g, g ≠ "high_water" →
      readField? tags m' (.ptr st 0) "internal_state" g = readField? tags m (.ptr st 0) "internal_state" g := by
  intro g hg
  unfold readField?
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
    exact fw_hwW_disjoint fd hmem (by rw [hname]; simpa using hg) f hf hfw

theorem fw_winWrite_eff {m m1 : Mem} {os : OSState} {wb : BlockId} {wblk wblk1 : Block} {off : Int64}
    {bytes : List MemByte}
    (hnext : m.nextBlock ≤ m1.nextBlock) (hoth : ∀ x, x ≠ wb → m1.blocks x = m.blocks x)
    (hwb : m.blocks wb = some wblk) (hwb1 : m1.blocks wb = some wblk1) (hwa : BlockWrittenAt wblk wblk1 off bytes) :
    LocalEffect m m1 os os [] (fun b => b = wb) (fun _ => False) (fun _ => False) := by
  refine ⟨hnext, rfl, fun b _ _ hnm _ => hoth b hnm, fun b blk hb hmt _ => ?_, fun b hf => hf.elim,
    fun b blk hnone hsome => ?_⟩
  · rcases hmt with ⟨_, hr, _⟩ | rfl
    · cases hr
    · rw [hwb] at hb; cases hb
      exact ⟨wblk1, hwb1, hwa.1, fun hn => absurd rfl hn⟩
  · exfalso
    by_cases hbw : b = wb
    · subst hbw; rw [hwb] at hnone; cases hnone
    · rw [hoth b hbw, hnone] at hsome; cases hsome

theorem fw_hw_win {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m1 m2 m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {s look hw winSize : Nat} {wblk wblk2 : Block} {vals : FieldVals}
    (hwin : DeflateWindowInv' prog.tags gEnv m1 (.ptr sb soff) dw)
    (hsbn : sb ∉ dw.ownedList) (hsbS : (m1.blocks sb).isSome)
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
  have hwin0 := hwin
  obtain ⟨hcore, hbase, hstrict⟩ := hwin0
  rcases hcore with ⟨hnd, hst_rw, _, _, _, _, _, _, _, _, _,
    ⟨_, _, lastFlush, level, strategy, _, _, _, r_lf, r_lvl, _, _, r_strat, _, _⟩,
    hwg, hpg, _, _, _, _, _, _, _, hchain, _⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, pblk, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hpb, _⟩ := hpg
  rcases hwg with ⟨wbits, wsize, _, winSize0, _, r_ws, _, r_wz0, h9, h15, hws_eq, _, hwinsz, _, hwin_rw, r_prev,
    hprev_rw, _, hnp, hhash, hgrp⟩
  have e_wz : winSize0 = winSize := Option.some.inj (r_wz0.symm.trans r_wz)
  subst e_wz
  rcases hhash with ⟨insH, _, hsize, _, _, _, r_ih, _, r_hs, _, _, _, _, _, _, _, _, hih_lt, r_head, hhb, _, _, _,
    _, _, hhd⟩
  rcases hgrp with ⟨blockStart, matchLen, _, matchAvail, strstart, matchStart, lookahead, _, _, _, _, _, insert, slid,
    highWater, wblk0, r_bs0, r_ml, _, r_ma, r_ss0, r_ms0, r_lk0, _, _, _, _, _, r_ins0, r_sl0, r_hw0, hins_le, hfit,
    hhw, hfit2, hbs0, hbs30, _, hma_ss, _, _, hsl01, hd, hwb0, hinit⟩
  have e_ss : s = strstart := Option.some.inj (r_ss.symm.trans r_ss0)
  have e_lk : look = lookahead := Option.some.inj (r_lk.symm.trans r_lk0)
  have e_hw : hw = highWater := Option.some.inj (r_hw.symm.trans r_hw0)
  subst e_ss e_lk e_hw
  have e_wb : wblk = wblk0 := Option.some.inj (hwb.symm.trans hwb0)
  subst e_wb
  have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  obtain ⟨⟨hsw, hsp_, hsh, hspb, _⟩, ⟨hwp, hwh, hwpb, _⟩, ⟨hph, hppb, _⟩, ⟨hhpb, _⟩, _⟩ := hnd'
  rcases hst_rw with ⟨stb0, hstb0, _, _, _, _⟩
  have hst2 : m2.blocks dw.stBid = some stb0 := (e2 _ hsw).trans hstb0
  have hle3 := shb.sh.eff_block
  obtain ⟨stb3, hst3, _⟩ := hle3.2.2.2.1 dw.stBid stb0 hst2 (Or.inr rfl) (fun h => h)
  have hm3 : ∀ x, x ≠ dw.stBid → (m2.blocks x).isSome → m3.blocks x = m2.blocks x :=
    fun x hx hs => hle3.2.2.1 x hs (by simp [TouchesBlock]) hx (fun h => h)
  have hframe : ∀ x, x ≠ dw.winBid → x ≠ dw.stBid → (m1.blocks x).isSome → m3.blocks x = m1.blocks x :=
    fun x h1 h2 hs => (hm3 x h2 (by rw [e2 x h1]; exact hs)).trans (e2 x h1)
  rcases hprev_rw with ⟨pb0, hpb0, _, _, _, _⟩
  have hpv3 : m3.blocks dw.prevBid = m1.blocks dw.prevBid := hframe _ (Ne.symm hwp) (Ne.symm hsp_) (by rw [hpb0]; rfl)
  have hhd3 : m3.blocks dw.headBid = m1.blocks dw.headBid := hframe _ (Ne.symm hwh) (Ne.symm hsh) (by rw [hhb]; rfl)
  have hwn3 : m3.blocks dw.winBid = some wblk2 := by rw [hm3 _ (Ne.symm hsw) (by rw [hwb2]; rfl), hwb2]
  have hbo3 : StBytesOutside m1 m3 dw.stBid 0 internalStateSchema ([] ++ ["high_water"]) :=
    StBytesOutside.trans ⟨_, hst2⟩ (StBytesOutside.of_blocks_eq (e2 _ hsw) (StBytesOutside.refl m1 _ _ _))
      shb.bytesOut
  have hF := fw_stFrameHW hok hcomp hbo3 hstb0 hst3
  have hN : ∀ g, g ≠ "high_water" → readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" g := fun g hg => fw_readNat_congr (hF g hg)
  have hI : ∀ g, g ≠ "high_water" → readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" g := fun g hg => fw_readInt_congr (hF g hg)
  have hcur : s + look ≤ winSize0 := hfit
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
  have hbase3 := hbase.2.2 matchLen matchAvail look level strategy lastFlush blockStart s insert
    r_ml r_ma r_lk r_lvl r_strat r_lf r_bs0 r_ss r_ins0
  have hlo : (Int64.ofInt ((fwZeroRange winSize0 (s + look) hw).1 : Int)).toInt.toNat =
      (fwZeroRange winSize0 (s + look) hw).1 := by
    rw [int64_ofInt_toInt (by omega) (by have := hcov.1; omega), Int.toNat_natCast]
  have hnew : FwNewVals prog.tags m1 m3 dw wsize hsize := by
    refine ⟨s, look, insert, fwHighWater winSize0 (s + look) hw, insH, matchStart, blockStart, slid, wblk2,
      (hN _ (by decide)).trans r_ss, (hN _ (by decide)).trans r_lk, (hN _ (by decide)).trans r_ins0, r3_hw,
      (hN _ (by decide)).trans r_ih, (hN _ (by decide)).trans r_ms0, (hI _ (by decide)).trans r_bs0,
      (hI _ (by decide)).trans r_sl0, hins_le, by rw [← hwinsz]; exact hfit,
      by rw [← hwinsz]; exact hspec.2.1, hspec.2.2.2, hbs0, hbs30, hsl01, hih_lt,
      ?_, hbase3.2.2, hwn3, ?_⟩
    · intro ma ml e1 e2'
      have ema : matchAvail = ma := Option.some.inj (r_ma.symm.trans e1)
      have eml : matchLen = ml := Option.some.inj (r_ml.symm.trans e2')
      subst ema eml
      refine ⟨hma_ss, hd, hbase3.1, fun hma lv st lf f1 f2 f3 => ?_⟩
      exact (hbase.2.2 matchLen matchAvail look lv st lf blockStart s insert
          r_ml r_ma r_lk f1 f2 f3 r_bs0 r_ss r_ins0).2.1 hma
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
        · exact hinit j (by omega)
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
    rw [hI _ (by decide)] at f1
    rw [hN _ (by decide)] at f2 f3 f4 f5 f6
    have hc := hchain lv mt w' hs' s'' i'' f1 f2 f3 f4 f5 f6
    exact ⟨fun hc1 => (hc.1 hc1).congr_blocks hhd3 hpv3, fun hc2 => (hc.2 hc2).congr_blocks hhd3 hpv3⟩
  have hstrict' : DeflateStrictHeadExtra' prog.tags m3 dw := by
    refine ⟨?_, DeflateHeadHorizon.of_fields (fun f hf => hF f (fun he => by subst he; simp at hf)) hhd3 hstrict.2⟩
    show DeflateStrictHeadCore prog.tags m3 dw
    dsimp only [DeflateStrictHeadCore]
    intro lv mt hs' w' s'' i'' f1 f2 f3 f4 f5 f6
    rw [hI _ (by decide)] at f1
    rw [hN _ (by decide)] at f2 f3 f4 f5 f6
    have hc := hstrict.1 lv mt hs' w' s'' i'' f1 f2 f3 f4 f5 f6
    refine ⟨fun hc1 i hi => ?_, fun hc2 => (hc.2 hc2).congr_blocks hhd3 hpv3⟩
    obtain ⟨v0, hr0, hc0⟩ := hc.1 hc1 i hi
    exact ⟨v0, by rw [readVal_eq_of_blocks_eq prog.tags hhd3]; exact hr0, hc0⟩
  have hpbf : m3.blocks dw.pbufBid = m1.blocks dw.pbufBid :=
    hframe _ (Ne.symm hwpb) (Ne.symm hspb) (by rw [hpb]; rfl)
  have heff12 := fw_winWrite_eff (os := os) hnext e2 hwb hwb2 hbw
  have heff : LocalEffect m1 m3 os os [] (fun b => b = dw.winBid ∨ b = dw.stBid) (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_blocks_noAlloc heff12 hle3 (fun _ h => Or.inl h) (fun _ h => Or.inr h)
  refine ⟨fwWin_transfer hok hcomp hwin hbo3 (fun x hx => by simp at hx; subst hx; decide) ⟨_, hst3⟩
    (hframe sb (fun h => hsbn (h ▸ by simp [DeflateWitness.ownedList]))
      (fun h => hsbn (h ▸ by simp [DeflateWitness.ownedList])) hsbS) hpbf
    (fun wb hw => by rw [hwb] at hw; cases hw; exact ⟨wblk2, hwn3, hbw.1⟩)
    (fun pb hp => ⟨pb, hpv3.trans hp, BlockMetaEq.refl pb⟩)
    (fun hb hp => ⟨hb, hhd3.trans hp, BlockMetaEq.refl hb⟩)
    r_ws r_hs
    (by obtain ⟨blk, hb, hby⟩ := hnp; exact ⟨blk, hpv3.trans hb, hby⟩)
    (fun i hi => let ⟨v0, hr0, hl0⟩ := hhd i hi
      ⟨v0, by rw [readVal_eq_of_blocks_eq prog.tags hhd3]; exact hr0, hl0⟩)
    hnew hchain' hstrict', hframe, r3_hw, hF, heff⟩

end Zlib.Proof
