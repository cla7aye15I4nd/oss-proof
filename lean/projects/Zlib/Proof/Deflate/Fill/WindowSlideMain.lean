import Zlib.Proof.Deflate.Fill.WindowSlideInv

/-!
# `fill_window`: window invariant after the slide branch (`Zlib.Proof.DeflateFillWindowSlideMain`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 6400000

theorem fw_slW_sub : ∀ x ∈ fwSlW, x ∈ fwChanged := by decide

theorem fw_slide_win {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m m1 m2 m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {wsize s look ins ms : Nat} {bks : Int} {wblk wblk1 : Block} {vals2 : FieldVals} {w2 : List String}
    (hwin : DeflateWindowInv' prog.tags gEnv m (.ptr sb soff) dw)
    (hsbn : sb ∉ dw.ownedList) (hsbS : (m.blocks sb).isSome)
    (r_ws : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize)
    (r_ss : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some s)
    (r_lk : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look)
    (r_ins : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "insert" = some ins)
    (r_ms : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_start" = some ms)
    (r_bs : readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bks)
    (hsl : wsize + (wsize - 262) ≤ s)
    (hwb : m.blocks dw.winBid = some wblk) (hnext : m.nextBlock ≤ m1.nextBlock)
    (e2 : ∀ x, x ≠ dw.winBid → m1.blocks x = m.blocks x)
    (e3 : m1.blocks dw.winBid = some wblk1)
    (e4 : BlockWrittenAt wblk wblk1 0 ((List.range (s + look - wsize)).map fun i => wblk.bytes (wsize + i)))
    (e5 : SymHeap1B prog.tags m1 os m2 os dw.stBid 0 internalStateSchema vals2 w2)
    (e7 : vals2 "match_start" = some (.int .u32 (BitVec.ofNat 32 ms - BitVec.ofNat 32 wsize)))
    (e8 : vals2 "strstart" = some (.int .u32 (BitVec.ofNat 32 (s - wsize))))
    (e9 : vals2 "block_start" = some (.int .i64 (BitVec.ofInt 64 bks - BitVec.ofInt 64 (wsize : Int))))
    (e10 : vals2 "insert" = some (.int .u32 (BitVec.ofNat 32 (min ins (s - wsize)))))
    (e11 : ∀ x ∈ w2, x ∈ (["match_start", "strstart", "block_start", "insert"] : List String))
    (hpo : FrozenSlideHashPost' prog gEnv m0 os0 m2 os [.ptr dw.stBid 0] .void m3 os) :
    DeflateWindowInv' prog.tags gEnv m3 (.ptr sb soff) dw ∧
    (∀ x, x ∉ dw.ownedList → (m.blocks x).isSome → m3.blocks x = m.blocks x) ∧
    LibGlobalsOk prog gEnv m0 os0 m3 os ∧
    readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some (s - wsize) ∧
    readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "lookahead" = some look ∧
    readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize ∧
    (∀ g, g ∉ fwSlW → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" g) ∧
    readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" = some (bks - wsize) ∧
    LocalEffect m m3 os os [] (fun b => b = dw.stBid ∨ b = dw.winBid ∨ b = dw.prevBid ∨ b = dw.headBid)
      (fun _ => False) (fun _ => False) := by
  have hok := internalStateLayoutOK_of_init h
  have hcomp : StructSchemaComplete prog.tags internalStateSchema :=
    h.base.prog_tags_eq ▸ internalStateSchemaComplete
  obtain ⟨⟨_, _, hlib3, dwA, sPtr, wsA, hsA, hargs, hsp, r_wsA, r_hsA, r_pvA, r_hdA, r_slid3, hfld, hpor, hnp3,
    hhead3, hprev3, hfp, _, _⟩, dwB, hargsB, r_pvB, r_hdB, hle⟩ := hpo
  subst hsp
  have hstA : dwA.stBid = dw.stBid := by
    injection hargs with e; injection e with e'; exact e'.symm
  have hstB : dwB.stBid = dw.stBid := by
    injection hargsB with e; injection e with e'; exact e'.symm
  rw [hstA] at r_wsA r_hsA r_pvA r_hdA r_slid3 hfld hpor
  rw [hstB] at r_pvB r_hdB
  have hwin0 := hwin
  obtain ⟨hcore, hbase, hstrict⟩ := hwin0
  rcases hcore with ⟨hnd, hst_rw, _, _, _, _, _, _, _, _, _,
    ⟨_, _, lastFlush, level, strategy, _, _, _, r_lf, r_lvl, _, _, r_strat, _, _⟩,
    hwg, hpg, _, _, _, _, _, _, _, hchain, _⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, pblk, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hpb, _⟩ := hpg
  rcases hwg with ⟨wbits, wsize0, _, winSize, _, r_ws0, _, _, h9, h15, hws_eq, _, hwinsz, _, hwin_rw, r_prev,
    hprev_rw, _, _, hhash, hgrp⟩
  have e_ws : wsize = wsize0 := Option.some.inj (r_ws.symm.trans r_ws0)
  subst e_ws
  rcases hhash with ⟨insH, _, hsize, _, _, _, r_ih, _, r_hs, _, _, _, _, _, _, _, _, hih_lt, r_head, hhb, _, _, _,
    _, _, hhd⟩
  rcases hgrp with ⟨blockStart, matchLen, _, matchAvail, strstart, matchStart, lookahead, _, _, _, _, _, insert, _,
    highWater, wblk0, r_bs0, r_ml, _, r_ma, r_ss0, r_ms0, r_lk0, _, _, _, _, _, r_ins0, _, r_hw, hins_le, hfit, hhw,
    hfit2, hbs0, hbs30, _, _, _, _, _, hd, hwb0, hinit⟩
  have e_ss : strstart = s := Option.some.inj (r_ss0.symm.trans r_ss)
  have e_lk : lookahead = look := Option.some.inj (r_lk0.symm.trans r_lk)
  have e_ins : insert = ins := Option.some.inj (r_ins0.symm.trans r_ins)
  have e_ms : matchStart = ms := Option.some.inj (r_ms0.symm.trans r_ms)
  have e_bs : blockStart = bks := Option.some.inj (r_bs0.symm.trans r_bs)
  subst e_ss e_lk e_ins e_ms e_bs
  have e_wb : wblk = wblk0 := Option.some.inj (hwb.symm.trans hwb0)
  subst e_wb
  have hpow_lo : 2 ^ 9 ≤ 2 ^ wbits := Nat.pow_le_pow_right (by decide) h9
  have hpow_hi : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) h15
  have hw512 : 512 ≤ wsize := by rw [hws_eq]; exact hpow_lo
  have hw15 : wsize ≤ 32768 := by rw [hws_eq]; exact hpow_hi
  rw [hwinsz] at hfit hhw
  have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  obtain ⟨⟨hsw, hsp_, hsh, hspb, _⟩, ⟨hwp, hwh, hwpb, _⟩, ⟨hph, hppb, _⟩, ⟨hhpb, _⟩, _⟩ := hnd'
  -- blocks
  rcases hst_rw with ⟨stb0, hstb0, _, _, _, _⟩
  have hst1 : m1.blocks dw.stBid = some stb0 := (e2 _ hsw).trans hstb0
  have hle2 := e5.sh.eff_block
  obtain ⟨stb2, hst2, _⟩ := hle2.2.2.2.1 dw.stBid stb0 hst1 (Or.inr rfl) (fun h => h)
  have hm2 : ∀ x, x ≠ dw.stBid → (m1.blocks x).isSome → m2.blocks x = m1.blocks x :=
    fun x hx hs => hle2.2.2.1 x hs (by simp [TouchesBlock]) hx (fun h => h)
  rcases hprev_rw with ⟨pb0, hpb0, _, _, _, _⟩
  have hpv2 : m2.blocks dw.prevBid = m.blocks dw.prevBid := by
    rw [hm2 _ (Ne.symm hsp_) (by rw [e2 _ (Ne.symm hwp), hpb0]; rfl), e2 _ (Ne.symm hwp)]
  have hhd2 : m2.blocks dw.headBid = m.blocks dw.headBid := by
    rw [hm2 _ (Ne.symm hsh) (by rw [e2 _ (Ne.symm hwh), hhb]; rfl), e2 _ (Ne.symm hwh)]
  have hwn2 : m2.blocks dw.winBid = some wblk1 := by
    rw [hm2 _ (Ne.symm hsw) (by rw [e3]; rfl), e3]
  -- frame m → m2 → m3
  have h4 : ∀ x ∈ w2, x ∈ fwSlW := fun x hx => by
    have := e11 x hx
    simp only [fwSlW, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    rcases this with h | h | h | h <;> simp [h]
  have hbo1 : StBytesOutside m m1 dw.stBid 0 internalStateSchema [] :=
    StBytesOutside.of_blocks_eq (e2 _ hsw) (StBytesOutside.refl m _ _ _)
  have hbo2 : StBytesOutside m m2 dw.stBid 0 internalStateSchema ([] ++ w2) :=
    StBytesOutside.trans ⟨_, hst1⟩ hbo1 e5.bytesOut
  have hF2 := fw_stFrameW hok hcomp hbo2 (fun x hx => h4 x (by simpa using hx)) hstb0 hst2
  have e_pA : dwA.prevBid = dw.prevBid := by
    have := r_pvA.symm.trans ((hF2 "prev" (by decide)).trans r_prev)
    injection this with e; injection e with e'
  have e_hA : dwA.headBid = dw.headBid := by
    have := r_hdA.symm.trans ((hF2 "head" (by decide)).trans r_head)
    injection this with e; injection e with e'
  have e_pB : dwB.prevBid = dw.prevBid := by
    have := r_pvB.symm.trans ((hF2 "prev" (by decide)).trans r_prev)
    injection this with e; injection e with e'
  have e_hB : dwB.headBid = dw.headBid := by
    have := r_hdB.symm.trans ((hF2 "head" (by decide)).trans r_head)
    injection this with e; injection e with e'
  rw [e_pA] at hnp3 hprev3
  rw [e_hA] at hhead3
  rw [e_pA, e_hA, hstA] at hfp
  rw [e_pB, e_hB, hstB] at hle
  have e_wsA : wsize = wsA := (Option.some.inj (r_wsA.symm.trans ((fw_readNat_congr (hF2 _ (by decide))).trans r_ws))).symm
  have e_hsA : hsize = hsA := (Option.some.inj (r_hsA.symm.trans ((fw_readNat_congr (hF2 _ (by decide))).trans r_hs))).symm
  subst e_wsA e_hsA
  obtain ⟨stb3, hst3, _⟩ := hle.2.2.2.1 dw.stBid stb2 hst2 (Or.inr (Or.inl rfl)) (fun h => h)
  have hbo3 : StBytesOutside m m3 dw.stBid 0 internalStateSchema (([] ++ w2) ++ ["slid"]) :=
    StBytesOutside.trans ⟨_, hst2⟩ hbo2 (fw_stBytes_of_por hpor)
  have hW3 : ∀ x ∈ ([] ++ w2) ++ ["slid"], x ∈ fwSlW := fun x hx => by
    simp only [List.nil_append, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact h4 x hx
    · subst hx; decide
  have hF3 := fw_stFrameW hok hcomp hbo3 hW3 hstb0 hst3
  have hwn3 : m3.blocks dw.winBid = some wblk1 := by
    rw [hfp.1 _ (by rw [hwn2]; rfl) (by rintro (h | h | h) <;> simp_all), hwn2]
  have hframe : ∀ x, x ∉ dw.ownedList → (m.blocks x).isSome → m3.blocks x = m.blocks x := by
    intro x hx hs
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    exact fw_slide_blocks e2 e5 hfp hx.2.1 hx.1 hx.2.2.1 hx.2.2.2.1 hs
  -- the head / prev maps
  have hH : ∀ i < hsize, ∀ v : BitVec 16,
      Sem.readVal prog.tags m dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 v) →
      Sem.readVal prog.tags m3 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 (fwSl wsize v)) :=
    fun i hi v hv => hhead3 i hi v (by rw [readVal_eq_of_blocks_eq prog.tags hhd2]; exact hv)
  have hP : ∀ j < wsize, ∀ v : BitVec 16,
      Sem.readVal prog.tags m dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 v) →
      Sem.readVal prog.tags m3 dw.prevBid (Int64.ofNat (2 * j)) (.int .u16) = some (.int .u16 (fwSl wsize v)) :=
    fun j hj v hv => (hprev3 j hj).2 v (by rw [readVal_eq_of_blocks_eq prog.tags hpv2]; exact hv)
  -- new field values at m3
  have hfld' : ∀ g, g ≠ "slid" →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
        readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" g := hfld
  have sA := e5.sh.sAt
  have r3_ss : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some (strstart - wsize) :=
    (fw_readNat_congr (hfld' _ (by decide))).trans (sA.readNatField?_u32 (fld := "strstart") rfl
      (by deflate_schema_field_tac) e8 ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))))
  have r3_ins : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "insert" =
      some (min insert (strstart - wsize)) :=
    (fw_readNat_congr (hfld' _ (by decide))).trans (sA.readNatField?_u32 (fld := "insert") rfl
      (by deflate_schema_field_tac) e10 ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))))
  have r3_ms : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "match_start" =
      some (BitVec.ofNat 32 matchStart - BitVec.ofNat 32 wsize).toNat :=
    (fw_readNat_congr (hfld' _ (by decide))).trans (sA.readNatField?_u32 (fld := "match_start") rfl
      (by deflate_schema_field_tac) e7 rfl)
  have r3_bs : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" =
      some (blockStart - wsize) := by
    rw [fw_readInt_congr (hfld' _ (by decide))]
    unfold readIntField?
    rw [sA.readField?_eq (fld := "block_start") rfl (by deflate_schema_field_tac) e9]
    show some (BitVec.ofInt 64 blockStart - BitVec.ofInt 64 (wsize : Int)).toInt = _
    rw [fw_bs_slide (by omega) (by omega) hw15]
  have hN3 : ∀ g, g ∉ fwSlW → readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
      readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" g := fun g hg => fw_readNat_congr (hF3 g hg)
  have hI3 : ∀ g, g ∉ fwSlW → readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" g =
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" g := fun g hg => fw_readInt_congr (hF3 g hg)
  have hbase3 := hbase.2.2 matchLen matchAvail lookahead level strategy lastFlush blockStart strstart insert
    r_ml r_ma r_lk0 r_lvl r_strat r_lf r_bs0 r_ss0 r_ins0
  have hnew : FwNewVals prog.tags m m3 dw wsize hsize := by
    refine ⟨strstart - wsize, lookahead, min insert (strstart - wsize), highWater, insH,
      (BitVec.ofNat 32 matchStart - BitVec.ofNat 32 wsize).toNat, blockStart - wsize, 1, wblk1,
      r3_ss, (hN3 _ (by decide)).trans r_lk0, r3_ins, (hN3 _ (by decide)).trans r_hw,
      (hN3 _ (by decide)).trans r_ih, r3_ms, r3_bs, r_slid3, Nat.min_le_right _ _, by omega, hhw, by omega,
      by omega, by omega, Or.inr rfl, hih_lt, ?_, ?_, hwn3, ?_⟩
    · intro ma ml e1 e2'
      have ema : ma = matchAvail := Option.some.inj (e1.symm.trans r_ma)
      have eml : ml = matchLen := Option.some.inj (e2'.symm.trans r_ml)
      subst ema eml
      refine ⟨fun _ => by omega, fun hc => ?_, hbase3.1, fun hma lv st lf f1 f2 f3 => ?_⟩
      · have hd0 := hd hc
        dsimp only at hd0 ⊢
        rw [fw_match_dist_slide strstart matchStart wsize (by omega) (by omega) (by omega)]
        exact hd0
      · have k := (hbase.2.2 ml ma lookahead lv st lf blockStart strstart insert
          r_ml r_ma r_lk0 f1 f2 f3 r_bs0 r_ss0 r_ins0).2.1 hma
        exact ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, by omega⟩
    · intro h3
      rw [hbase3.2.2 h3]; exact Nat.zero_min _
    · intro j hj
      rw [e4.2 j]
      have h0 : (0 : Int64).toInt.toNat = 0 := by decide
      simp only [h0, Nat.zero_add, Nat.zero_le, true_and, List.length_map, List.length_range, Nat.sub_zero]
      split
      · rename_i hj'
        have : ((List.range (strstart + lookahead - wsize)).map fun i => wblk.bytes (wsize + i))[j]? =
            some (wblk.bytes (wsize + j)) := by simp [hj']
        rw [this, Option.getD_some]
        exact hinit _ (by omega)
      · exact hinit j hj
  have hpbf : m3.blocks dw.pbufBid = m.blocks dw.pbufBid :=
    fw_slide_blocks e2 e5 hfp (Ne.symm hwpb) (Ne.symm hspb) (Ne.symm hppb) (Ne.symm hhpb) (by rw [hpb]; rfl)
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
    rw [hI3 _ (by decide)] at f1
    rw [hN3 _ (by decide)] at f2 f3 f4
    have ew : wsize = w' := Option.some.inj (r_ws.symm.trans f3)
    have eh : hsize = hs' := Option.some.inj (r_hs.symm.trans f4)
    have es : strstart - wsize = s'' := Option.some.inj (r3_ss.symm.trans f5)
    have ei : min insert (strstart - wsize) = i'' := Option.some.inj (r3_ins.symm.trans f6)
    subst ew eh es ei
    have hc := hchain lv mt wsize hsize strstart insert f1 f2 r_ws r_hs r_ss0 r_ins0
    exact ⟨fun hc1 => fw_validPrevChain_slide (hc.1 hc1) (by omega) hH hP,
      fun _ => fw_slidOnce_after (by omega) hhd hH⟩
  have hhz' : DeflateHeadHorizon prog.tags m3 dw := by
    intro lv mt hs' w' s'' l'' f1 f2 f3 f4 f5 f6
    rw [hI3 _ (by decide)] at f1
    rw [hN3 _ (by decide)] at f2 f3 f4 f6
    have eh : hsize = hs' := Option.some.inj (r_hs.symm.trans f3)
    have ew : wsize = w' := Option.some.inj (r_ws.symm.trans f4)
    have es : strstart - wsize = s'' := Option.some.inj (r3_ss.symm.trans f5)
    subst eh ew es
    have hz := hstrict.2 lv mt hsize wsize strstart l'' f1 f2 r_hs r_ws r_ss0 f6
    refine ⟨fun hc1 i hi => ?_, fun _ i hi => ?_⟩
    · obtain ⟨v0, hr0, hc0⟩ := hz.1 hc1 i hi
      refine ⟨fwSl wsize v0, hH i hi v0 hr0, ?_⟩
      rw [fwSl_toNat]; split <;> omega
    · obtain ⟨v0, hr0, hl0⟩ := hhd i hi
      exact ⟨fwSl wsize v0, hH i hi v0 hr0, Or.inl (Nat.le_of_lt (fwSl_lt hl0 (by omega)))⟩
  have hstrict' : DeflateStrictHeadExtra' prog.tags m3 dw := by
    refine ⟨?_, hhz'⟩
    show DeflateStrictHeadCore prog.tags m3 dw
    dsimp only [DeflateStrictHeadCore]
    intro lv mt hs' w' s'' i'' f1 f2 f3 f4 f5 f6
    rw [hI3 _ (by decide)] at f1
    rw [hN3 _ (by decide)] at f2 f3 f4
    have eh : hsize = hs' := Option.some.inj (r_hs.symm.trans f3)
    have ew : wsize = w' := Option.some.inj (r_ws.symm.trans f4)
    have es : strstart - wsize = s'' := Option.some.inj (r3_ss.symm.trans f5)
    have ei : min insert (strstart - wsize) = i'' := Option.some.inj (r3_ins.symm.trans f6)
    subst eh ew es ei
    have hc := hstrict.1 lv mt hsize wsize strstart insert f1 f2 r_hs r_ws r_ss0 r_ins0
    refine ⟨fun hc1 i hi => ?_, fun _ => fw_slidOnce_after (by omega) hhd hH⟩
    obtain ⟨v0, hr0, hc0⟩ := hc.1 hc1 i hi
    refine ⟨fwSl wsize v0, hH i hi v0 hr0, ?_⟩
    rw [fwSl_toNat]
    exact fw_slide_arith_strict hc0 (by omega)
  refine ⟨fwWin_transfer hok hcomp hwin hbo3 (fun x hx => fw_slW_sub x (hW3 x hx)) ⟨_, hst3⟩
    (hframe sb hsbn hsbS) hpbf
    (fun wb hw => by rw [hwb] at hw; cases hw; exact ⟨wblk1, hwn3, e4.1⟩)
    (fun pb hp => by
      obtain ⟨b', h1, h2, _⟩ := hle.2.2.2.1 _ pb (hpv2.trans hp) (Or.inr (Or.inr (Or.inl rfl))) (fun h => h)
      exact ⟨b', h1, h2⟩)
    (fun hb hp => by
      obtain ⟨b', h1, h2, _⟩ := hle.2.2.2.1 _ hb (hhd2.trans hp) (Or.inr (Or.inr (Or.inr rfl))) (fun h => h)
      exact ⟨b', h1, h2⟩)
    r_ws r_hs hnp3
    (fun i hi => let ⟨v0, hr0, hl0⟩ := hhd i hi
      ⟨_, hH i hi v0 hr0, by have := fwSl_lt hl0 (by omega); omega⟩)
    hnew hchain' hstrict', hframe, hlib3, r3_ss, (hN3 _ (by decide)).trans r_lk0, (hN3 _ (by decide)).trans r_ws,
    hF3, r3_bs, ?_⟩
  have e1 : LocalEffect m m1 os os [] (fun b => b = dw.winBid) (fun _ => False) (fun _ => False) := by
    refine ⟨hnext, rfl, fun b _ _ hnm _ => e2 b hnm, fun b blk hb hmt _ => ?_, fun b hf => hf.elim,
      fun b blk hnone hsome => ?_⟩
    · rcases hmt with ⟨_, hr, _⟩ | rfl
      · cases hr
      · rw [hwb] at hb; cases hb
        exact ⟨wblk1, e3, e4.1, fun hn => absurd rfl hn⟩
    · exfalso
      by_cases hbw : b = dw.winBid
      · subst hbw; rw [hwb] at hnone; cases hnone
      · rw [e2 b hbw, hnone] at hsome; cases hsome
  have e12 := LocalEffect.trans_blocks_noAlloc e1 hle2
    (S := fun b => b = dw.stBid ∨ b = dw.winBid ∨ b = dw.prevBid ∨ b = dw.headBid)
    (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inl h)
  exact LocalEffect.trans_blocks_noAlloc e12 hle (fun _ h => h)
    (fun _ h => h.elim Or.inl (fun h' => Or.inr (Or.inr h')))

end Zlib.Proof
