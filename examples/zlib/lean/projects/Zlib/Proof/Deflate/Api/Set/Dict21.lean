import Zlib.Proof.Deflate.Api.Set.Dict20

/-!
# `deflateSetDictionary`: the state at the second `fill_window` call (`Zlib.Proof.DeflateApiSetDict21`)

`sdLAFillPre_holds`: after the inner insert loop and `s->strstart = str; s->lookahead = MIN_MATCH-1;`, the window
invariant is transferred from the loop head (`dapiW_transfer`: changed fields `ins_h` / `strstart` / `lookahead`,
the `prev` / `head` contents from the inner core `sdQC`: `FwHashState` at bound `str` with `insert = 0`, the
horizon at `str + 2`), and `FillWindowPre` and the input / accounting facts `sdPX` hold.
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem dapiS_bytesOut_mono {mInit m : Mem} {b : BlockId} {off : Int64} {schema : StructSchema}
    {w w' : List String} (hsub : ∀ x ∈ w, x ∈ w') (h : StBytesOutside mInit m b off schema w) :
    StBytesOutside mInit m b off schema w' :=
  fun blk0 blk hb0 hb => let ⟨hm, hby⟩ := h blk0 blk hb0 hb
    ⟨hm, fun idx hout => hby idx (fun f hf hfw => hout f hf (hsub _ hfw))⟩

theorem dapiS_disj3 : dapiW_Disj (["ins_h"] ++ ["lookahead", "strstart"]) := by unfold dapiW_Disj; decide
theorem dapiS_disj2 : dapiW_Disj ["lookahead", "strstart"] := by unfold dapiW_Disj; decide

theorem dapiS_readable_congr {m m' : Mem} {p : Val} {len : Nat}
    (h : Readable m p len) (hb : ∀ b, PtrBlock p = some b → m'.blocks b = m.blocks b) : Readable m' p len := by
  obtain ⟨b, off, blk, rfl, hbm, hin, hby⟩ := h
  exact ⟨b, off, blk, rfl, (hb b rfl).trans hbm, hin, hby⟩

set_option maxHeartbeats 40000000 in
theorem sdLAFillPre_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    SDLAFillPre prog gEnv m0 os0 (sdP prog gEnv m0 os0) (sdQ prog gEnv (sdQC prog gEnv m0 os0)) := by
  intro mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff' dlen' wsize hsize mA m4 m5 av nv m la ss str mI mW
    hH hQ shb
  have hok_d := internalStateLayoutOK_of_init h
  have hcomp : StructSchemaComplete prog.tags internalStateSchema :=
    h.base.prog_tags_eq ▸ internalStateSchemaComplete
  have hpin := sdLAPin_holds h (sdQC prog gEnv m0 os0) mc os sb soff dw dictB dictOff dlen w mR m1 m2 m3 dictOff'
    dlen' wsize hsize mA m4 m5 av nv m la ss str mI mW hH hQ shb
  obtain ⟨_, _, r_lkW⟩ := hpin
  obtain ⟨hp, hP, hla, hla3, hss⟩ := id hH
  obtain ⟨_, hwinm, htcm, _, _, hxm, hem⟩ := sdP_pin h hp hP
  obtain ⟨_, hd, hqc⟩ := sdQ_pin h hH hQ
  obtain ⟨_, hsI, _, hsbI, hsbIs, _, _, _, hs1, hs2, hs3⟩ := hd
  obtain ⟨sbC, soffC, dwC, lv, mt, ws, hs, ss0, la0, hsreg, hwinC, flv, fmt, fws, fhs, fss0, fla0, hS, hbd, hlibI,
    ⟨wl, hwl, hbo⟩, hwinI, hpbI, hfrI, hpmI, hhmI, hnpI, ⟨ih, hih, hihlt⟩, hfw, hhz, hef⟩ := hqc
  have e : dwC.stBid = dw.stBid := by
    simp [sdLS1, sdRegsY] at hsreg
    exact hsreg.symm
  have := DeflateWitness.unique_of_alloc e hwinC.1.toAllocInv hwinm.1.toAllocInv
  subst dwC
  have epin : readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sbC soffC) :=
    hwinC.1.2.2.2.2.2.2.2.1
  rw [hwinm.1.2.2.2.2.2.2.2.1] at epin
  simp only [Option.some.injEq, Val.ptr.injEq] at epin
  obtain ⟨epin1, epin2⟩ := epin
  subst sbC soffC
  have ess : ss0 = ss := Option.some.inj (fss0.symm.trans hss)
  have ela : la0 = la := Option.some.inj (fla0.symm.trans hla)
  subst ss0 la0
  have hnd : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hwinm.1.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hsw, hsp, hsh, hspb⟩, ⟨hwp, hwh, _⟩, ⟨hph, _⟩, _⟩ := hnd
  -- frames `mI → mW` (only the state block is written)
  have hWfr : ∀ b, (mI.blocks b).isSome = true → b ≠ dw.stBid → mW.blocks b = mI.blocks b :=
    fun b hb hne => shb.sh.eff_block.2.2.1 b hb (touchesBlock_nil _) hne id
  obtain ⟨stbI, hstbI, _, _⟩ := hsI.cell
  obtain ⟨stbW, hstbW⟩ := shb.sh.sAt.blk_some
  obtain ⟨stb0, hstb0, _⟩ := hwinm.1.2.1
  have hbo' : StBytesOutside m mW dw.stBid 0 internalStateSchema (["ins_h"] ++ ["lookahead", "strstart"]) :=
    StBytesOutside.trans ⟨stbI, hstbI⟩ (dapiS_bytesOut_mono (fun x hx => by rw [hwl x hx]; simp) hbo) shb.bytesOut
  have hN := dapiW_stFrameW hok_d hcomp hbo' dapiS_disj3 hstb0 hstbW
  have hNI := dapiW_stFrameW hok_d hcomp shb.bytesOut dapiS_disj2 hstbI hstbW
  obtain ⟨hself, _, _, _, _, _, _⟩ := dapiW_self hwinm fws fhs
  obtain ⟨ss1, la1, ins, hw, insH, ms, bs, sl, wblk, r_ss, r_lk, r_ins, r_hw, r_ih, r_ms, r_bs, r_sl,
    n1, n2, n3, n4, n5, n6, n7, n8, nma, n3l, hwb0, hinit⟩ := hself
  have e1 : ss1 = ss := Option.some.inj (r_ss.symm.trans hss)
  have e2 : la1 = la := Option.some.inj (r_lk.symm.trans hla)
  subst ss1 la1
  have hins0 : ins = 0 := n3l hla3
  subst hins0
  obtain ⟨⟨ti, hti⟩, hma0, nI, aI, ssx, lax, bsx, hniM, haiM, hrdM, hssx, hbsx, hlax, hacc⟩ := hxm
  have ex1 : ssx = ss := Option.some.inj (hssx.symm.trans hss)
  have ex2 : lax = la := Option.some.inj (hlax.symm.trans hla)
  have ex3 : bsx = bs := Option.some.inj (hbsx.symm.trans r_bs)
  subst ssx lax bsx
  have r_SW : readNatField? prog.tags mW (.ptr dw.stBid 0) "internal_state" "strstart" = some str :=
    dapiS_readNat_of_vals hok_d shb.sh.sAt rfl (by vc_field_vals_tac) (by omega)
  have r_ihW : readNatField? prog.tags mW (.ptr dw.stBid 0) "internal_state" "ins_h" = some ih :=
    (dapiW_nat_of_eq (hNI "ins_h" (by decide))).trans hih
  have hpbW : mW.blocks dw.pbufBid = m.blocks dw.pbufBid := by
    obtain ⟨pbk, hpbk, _⟩ := DeflateStateInvCore'.owned_heap hwinm.1 dw.pbufBid (by simp [DeflateWitness.ownedList])
    exact (hWfr _ (by rw [hpbI]; show (m.blocks dw.pbufBid).isSome = true; rw [hpbk]; rfl) (Ne.symm hspb)).trans hpbI
  have hwinW_b : mW.blocks dw.winBid = some wblk :=
    (hWfr _ (by rw [hwinI]; show (m.blocks dw.winBid).isSome = true; rw [hwb0]; rfl) (Ne.symm hsw)).trans (hwinI.trans hwb0)
  have hsbW : mW.blocks sb = m.blocks sb := (hWfr sb hsbIs hs1).trans hsbI
  have hhdW : mW.blocks dw.headBid = mI.blocks dw.headBid := by
    obtain ⟨hb0, hhb0⟩ : ∃ hb0, m.blocks dw.headBid = some hb0 := by
      obtain ⟨hb0, h0, _⟩ := DeflateStateInvCore'.owned_heap hwinm.1 dw.headBid (by simp [DeflateWitness.ownedList])
      exact ⟨hb0, h0⟩
    obtain ⟨hI', hhI, _⟩ := hhmI hb0 hhb0
    exact hWfr _ (by rw [hhI]; rfl) (Ne.symm hsh)
  have hpvW : mW.blocks dw.prevBid = mI.blocks dw.prevBid := by
    obtain ⟨pb0, hpb0⟩ : ∃ pb0, m.blocks dw.prevBid = some pb0 := by
      obtain ⟨pb0, h0, _⟩ := DeflateStateInvCore'.owned_heap hwinm.1 dw.prevBid (by simp [DeflateWitness.ownedList])
      exact ⟨pb0, h0⟩
    obtain ⟨pI', hpI, _⟩ := hpmI pb0 hpb0
    exact hWfr _ (by rw [hpI]; rfl) (Ne.symm hsp)
  have hstr : str + 2 = ss + la := by omega
  have hwinW : DeflateWindowInv prog.tags gEnv mW (.ptr sb soff) dw := by
    refine dapiW_transfer hok_d hcomp hwinm hbo' (fun x hx => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide) ⟨_, hstbW⟩ hsbW hpbW
      (fun wb hwb => ⟨wb, hwinW_b.trans (by rw [hwb0] at hwb; exact hwb), BlockMetaEq.refl _⟩)
      (fun pb hpb => let ⟨pb', h', me⟩ := hpmI pb hpb; ⟨pb', hpvW.trans h', me⟩)
      (fun hb hhb => let ⟨hb', h', me⟩ := hhmI hb hhb; ⟨hb', hhdW.trans h', me⟩)
      fws fhs (NonPtrBytes.congr_block hpvW hnpI)
      (fun i hi => let ⟨hv, r, b⟩ := hfw.2.2.2 i hi
        ⟨hv, (readVal_eq_of_blocks_eq prog.tags hhdW _ _).trans r, b⟩)
      ⟨str, 2, 0, hw, ih, ms, bs, sl, wblk, r_SW, r_lkW,
        (dapiW_nat_of_eq (hN "insert" (by decide))).trans r_ins,
        (dapiW_nat_of_eq (hN "high_water" (by decide))).trans r_hw, r_ihW,
        (dapiW_nat_of_eq (hN "match_start" (by decide))).trans r_ms,
        (dapiW_int_of_eq (hN "block_start" (by decide))).trans r_bs,
        (dapiW_int_of_eq (hN "slid" (by decide))).trans r_sl,
        Nat.zero_le _, by omega, n3, by omega, by omega, by omega, n7, hihlt,
        fun ma ml e_ma e_ml => ?_, fun h3 => absurd h3 (by decide), hwinW_b, hinit⟩ ?_ ?_ ?_
    · have ema : ma = 0 := Option.some.inj (e_ma.symm.trans hma0)
      subst ema
      obtain ⟨_, _, h3, _⟩ := nma 0 ml e_ma e_ml
      exact ⟨fun h => absurd h (by decide), fun h => absurd h.1 (by decide),
        fun h => absurd (h3 h).1 (by decide), fun h => absurd h (by decide)⟩
    · intro lv' mt' ws' hs' ss' ins' f1 f2 f3 f4 f5 f6
      rw [dapiW_int_of_eq (hN "level" (by decide))] at f1
      rw [dapiW_nat_of_eq (hN "matches" (by decide))] at f2
      rw [dapiW_nat_of_eq (hN "w_size" (by decide))] at f3
      rw [dapiW_nat_of_eq (hN "hash_size" (by decide))] at f4
      rw [dapiW_nat_of_eq (hN "insert" (by decide))] at f6
      have a1 : lv' = lv := Option.some.inj (f1.symm.trans flv)
      have a2 : mt' = mt := Option.some.inj (f2.symm.trans fmt)
      have a3 : ws' = ws := Option.some.inj (f3.symm.trans fws)
      have a4 : hs' = hs := Option.some.inj (f4.symm.trans fhs)
      have a5 : ss' = str := Option.some.inj (f5.symm.trans r_SW)
      have a6 : ins' = 0 := Option.some.inj (f6.symm.trans r_ins)
      subst lv' mt' ws' hs' ss' ins'
      exact ⟨fun a => by simpa using (hfw.1 a).congr_blocks hhdW hpvW,
        fun b => by simpa using (hfw.2.1 b).congr_blocks hhdW hpvW⟩
    · refine ⟨?_, ?_⟩
      · intro lv' mt' hs' ws' ss' ins' f1 f2 f3 f4 f5 f6
        rw [dapiW_int_of_eq (hN "level" (by decide))] at f1
        rw [dapiW_nat_of_eq (hN "matches" (by decide))] at f2
        rw [dapiW_nat_of_eq (hN "hash_size" (by decide))] at f3
        rw [dapiW_nat_of_eq (hN "w_size" (by decide))] at f4
        rw [dapiW_nat_of_eq (hN "insert" (by decide))] at f6
        have a1 : lv' = lv := Option.some.inj (f1.symm.trans flv)
        have a2 : mt' = mt := Option.some.inj (f2.symm.trans fmt)
        have a3 : hs' = hs := Option.some.inj (f3.symm.trans fhs)
        have a4 : ws' = ws := Option.some.inj (f4.symm.trans fws)
        have a5 : ss' = str := Option.some.inj (f5.symm.trans r_SW)
        have a6 : ins' = 0 := Option.some.inj (f6.symm.trans r_ins)
        subst lv' mt' hs' ws' ss' ins'
        refine ⟨fun a i hi => ?_, fun b => by simpa using (hfw.2.1 b).congr_blocks hhdW hpvW⟩
        obtain ⟨hv, r, hb⟩ := hfw.2.2.1 a i hi
        exact ⟨hv, (readVal_eq_of_blocks_eq prog.tags hhdW _ _).trans r, by omega⟩
      · intro lv' mt' hs' ws' ss' lk' f1 f2 f3 f4 f5 f6
        rw [dapiW_int_of_eq (hN "level" (by decide))] at f1
        rw [dapiW_nat_of_eq (hN "matches" (by decide))] at f2
        rw [dapiW_nat_of_eq (hN "hash_size" (by decide))] at f3
        rw [dapiW_nat_of_eq (hN "w_size" (by decide))] at f4
        have a1 : lv' = lv := Option.some.inj (f1.symm.trans flv)
        have a2 : mt' = mt := Option.some.inj (f2.symm.trans fmt)
        have a3 : hs' = hs := Option.some.inj (f3.symm.trans fhs)
        have a4 : ws' = ws := Option.some.inj (f4.symm.trans fws)
        have a5 : ss' = str := Option.some.inj (f5.symm.trans r_SW)
        have a6 : lk' = 2 := Option.some.inj (f6.symm.trans r_lkW)
        subst lv' mt' hs' ws' ss' lk'
        have hz := FwHorizon.congr_blocks hhdW hhz
        rw [show str + 0 + 2 = str + 2 by omega] at hz
        exact hz
    · obtain ⟨wr, hwr, hb1, hb2, hbN⟩ := hwinm.1.2.2.2.2.2.2.2.2.2.1
      exact ⟨wr, (dapiW_int_of_eq (hN "wrap" (by decide))).trans hwr, hb1, hb2,
        fun hlt => (dapiW_int_of_eq (hN "status" (by decide))).trans (hbN hlt)⟩
  -- the input at `mW` is the loop-head input (the stream block and the input block are untouched)
  have hniW := (readField?_congr_block prog.tags hsbW).trans hniM
  have haiW := (readNatField?_congr_block prog.tags hsbW).trans haiM
  have htiW := (readNatField?_congr_block prog.tags hsbW).trans hti
  have hrdW : aI = 0 ∨ (Readable mW nI aI ∧ DisjointFrom nI (fun b => b = sb ∨ b ∈ dw.ownedList)) := by
    rcases hrdM with h0 | ⟨hr, hdj⟩
    · exact Or.inl h0
    · obtain ⟨b', off', blk', rfl, hb', hin, hby⟩ := hr
      refine Or.inr ⟨⟨b', off', blk', rfl, ?_, hin, hby⟩, hdj⟩
      have hnb := hdj b' rfl
      simp only [not_or, DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false] at hnb
      obtain ⟨_, hbst, _, hbprv, hbhd, _⟩ := hnb
      have hsome : (m.blocks b').isSome = true := by rw [hb']; rfl
      rw [hWfr b' (by rw [hfrI b' hsome hbst hbprv hbhd]; exact hsome) hbst, hfrI b' hsome hbst hbprv hbhd]
      exact hb'
  -- `LibGlobalsOk` across the two state writes
  have hlibW : LibGlobalsOk prog gEnv m0 os0 mW os := by
    refine dapiW_lib_step hlibI (fun b => b = dw.stBid)
      (fun b hb hs' => shb.sh.eff_block.2.2.1 b hs' (touchesBlock_nil _) hb id) ?_
    rintro b rfl
    obtain ⟨stbI', hstbI', hrw, _⟩ := hsI.cell
    exact ⟨stbI', stbW, hstbI', hrw rfl, hstbW, (shb.bytesOut stbI' stbW hstbI' hstbW).1⟩
  obtain ⟨_, _, sblk, hpt, hsbm0, _⟩ := id htcm
  cases hpt
  have htcW := dc_typedCell_of_metaEq htcm hsbm0 (hsbW.trans hsbm0) (BlockMetaEq.refl _)
  have hmaW := (dapiW_int_of_eq (hN "match_available" (by decide))).trans hma0
  have hbsW := (dapiW_int_of_eq (hN "block_start" (by decide))).trans r_bs
  refine ⟨⟨hlibW, .ptr dw.stBid 0, .ptr sb soff, sb, soff, dw, nI, aI, 2, rfl, rfl, rfl, htcW, hwinW, ⟨ti, htiW⟩,
    hp.2.2.2.2.1, r_lkW, by decide, hniW, haiW, hrdW⟩, hwinW,
    ⟨⟨ti, htiW⟩, hmaW, nI, aI, str, 2, bs, hniW, haiW, hrdW, r_SW, hbsW, r_lkW, by omega⟩, ?_⟩
  have hw5 := sdLPrem_win5 h hp
  have hex5 := sdEF_hex hw5.2.1 hw5.2.2.1
  have hown_st : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  refine sdEF_trans (sdEF_trans' hem hef hex5) shb.sh.eff
    (fun b i hin hno => absurd (by
      obtain ⟨r, hr, hrb, _⟩ := hin
      simp only [List.mem_singleton] at hr; subst hr; simp only at hrb; rw [← hrb]; exact hown_st) hno)
    (fun b ht hno => absurd (by
      obtain ⟨r, hr, hrb⟩ := ht
      simp only [List.mem_singleton] at hr; subst hr; simp only at hrb; rw [← hrb]; exact hown_st) hno)
    (fun _ h => h.elim) hex5
    (fun g hg => by
      simp only [sdKeep, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> exact sd_readField_unchanged shb.sh hok_d rfl (by decide))
    (readField?_congr_block prog.tags (hWfr sb hsbIs hs1))

/-- `deflateSetDictionary_safe` from the tail's post and the negative-`wrap` fact (the state at the second
`fill_window` call is `sdLAFillPre_holds`). -/
theorem deflateSetDictionary_safe_of_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (hneg : SDNegWrap prog gEnv)
    (hpost : SDTailPost prog gEnv m0 os0 (sdX prog gEnv m0 os0)) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateSetDictionary_contract :=
  deflateSetDictionary_safe_of_fillTail h hneg (sdLAFillPre_holds h) hpost

end Zlib.Proof.DeflateApi
