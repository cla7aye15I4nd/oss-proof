import Zlib.Proof.Deflate.Fill.WindowFinal

/-!
# `fill_window`: `SlideHashPre'` after the window slide's field updates (`Zlib.Proof.DeflateFillWindowSlidePre`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem fw_structAt_typedCell {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {vals : FieldVals}
    (hs : StructAt tags m b off internalStateSchema true vals) :
    TypedCell tags m (.ptr b off) (.structTy "internal_state") := by
  rcases hs.cell with ⟨blk, hb, hrw, hin, hal⟩
  refine ⟨b, off, blk, rfl, hb, hrw rfl, ?_, ?_⟩
  · rw [show sizeofTy tags (.structTy "internal_state") = internalStateSchema.size from hs.layoutOK.sizeEq]
    exact hin
  · rw [show alignofTy tags (.structTy "internal_state") = internalStateSchema.align from hs.layoutOK.alignEq]
    exact hal

theorem fw_slideHashPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m m1 m2 : Mem} {os : OSState} {dw : DeflateWitness} {strmPtr : Val} {wsize hsize : Nat}
    {vals vals2 : FieldVals} {w2 : List String} {wblk wblk1 : Block} {bytes : List MemByte}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hwin : DeflateWindowInv' prog.tags gEnv m strmPtr dw)
    (hs : StructAt prog.tags m dw.stBid 0 internalStateSchema true vals)
    (hv_ws : vals "w_size" = some (.int .u32 (BitVec.ofNat 32 wsize)))
    (hv_hs : vals "hash_size" = some (.int .u32 (BitVec.ofNat 32 hsize)))
    (hws32 : wsize < 2 ^ 32) (hhs32 : hsize < 2 ^ 32)
    (hv_pv : vals "prev" = some (.ptr dw.prevBid 0))
    (hv_hd : vals "head" = some (.ptr dw.headBid 0))
    (hwb : m.blocks dw.winBid = some wblk)
    (hnext : m.nextBlock ≤ m1.nextBlock) (hoth : ∀ x, x ≠ dw.winBid → m1.blocks x = m.blocks x)
    (hwb1 : m1.blocks dw.winBid = some wblk1) (hwa : BlockWrittenAt wblk wblk1 0 bytes)
    (shb2 : SymHeap1B prog.tags m1 os m2 os dw.stBid 0 internalStateSchema vals2 w2)
    (hv2 : ∀ f, f ∉ (["match_start", "strstart", "block_start", "insert"] : List String) → vals2 f = vals f) :
    SlideHashPre' prog gEnv m0 os0 m2 os [.ptr dw.stBid 0] := by
  have hok_d := internalStateLayoutOK_of_init h
  rcases hwin.1 with ⟨hnd, hst_rw, _, _, _, _, _, _, _, _, _, _, hwg, _⟩
  rcases hwg with ⟨wbits, wsize', _, winSize, _, r_ws, _, _, h9, h15, hws_eq, _, _, _, hwin_rw, _, hprev_rw,
    hpev, hnp, hhash, _⟩
  rcases hhash with ⟨_, hbits, hsize', _, _, hblk, _, _, r_hs, _, _, h8, h16, hhs_eq, _, _, _, _, _, hhb, hhk, hhp,
    hhsz, hhal, hhev, hhd_rd⟩
  have e_ws : wsize = wsize' := Option.some.inj
    ((hs.readNatField?_u32 (fld := "w_size") rfl (by deflate_schema_field_tac) hv_ws
      ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hws32))).symm.trans r_ws)
  have e_hs : hsize = hsize' := Option.some.inj
    ((hs.readNatField?_u32 (fld := "hash_size") rfl (by deflate_schema_field_tac) hv_hs
      ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hhs32))).symm.trans r_hs)
  subst e_ws e_hs
  have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  have hne_sw : dw.stBid ≠ dw.winBid := hnd'.1.1
  have hne_sp : dw.stBid ≠ dw.prevBid := hnd'.1.2.1
  have hne_sh : dw.stBid ≠ dw.headBid := hnd'.1.2.2.1
  have hne_wp : dw.winBid ≠ dw.prevBid := hnd'.2.1.1
  have hne_wh : dw.winBid ≠ dw.headBid := hnd'.2.1.2.1
  rcases hst_rw with ⟨stblk, hstb, hstk, hstp, hstsz, hstal⟩
  rcases hprev_rw with ⟨pblk, hpb, hpk, hpp, hpsz, hpal⟩
  rcases hwin_rw with ⟨wb, hwb', hwk, hwp, _, _⟩
  have hm1_st : m1.blocks dw.stBid = m.blocks dw.stBid := hoth _ hne_sw
  have hkeep2 : ∀ x, x ≠ dw.stBid → (m1.blocks x).isSome = true → m2.blocks x = m1.blocks x :=
    fun x hx hs' => shb2.sh.eff_block.2.2.1 x hs' (touchesBlock_nil _) hx id
  have hpv2 : m2.blocks dw.prevBid = m.blocks dw.prevBid :=
    (hkeep2 _ (Ne.symm hne_sp) (by rw [hoth _ (Ne.symm hne_wp)]; simp [hpb])).trans (hoth _ (Ne.symm hne_wp))
  have hhd2 : m2.blocks dw.headBid = m.blocks dw.headBid :=
    (hkeep2 _ (Ne.symm hne_sh) (by rw [hoth _ (Ne.symm hne_wh)]; simp [hhb])).trans (hoth _ (Ne.symm hne_wh))
  -- `LibGlobalsOk` at `m2`
  have e1 : LocalEffect m m1 os os [] (fun b => b = dw.winBid) (fun _ => False) (fun _ => False) := by
    refine ⟨hnext, rfl, fun b _ _ hnm _ => hoth b hnm, fun b blk hb hmt _ => ?_, fun b hf => hf.elim,
      fun b blk hnone hsome => ?_⟩
    · rcases hmt with ⟨_, hr, _⟩ | rfl
      · cases hr
      · rw [hwb] at hb; cases hb
        exact ⟨wblk1, hwb1, hwa.1, fun hn => absurd rfl hn⟩
    · exfalso
      by_cases hbw : b = dw.winBid
      · subst hbw; rw [hwb] at hnone; cases hnone
      · rw [hoth b hbw, hnone] at hsome; cases hsome
  have heff := LocalEffect.trans_blocks_noAlloc e1 shb2.sh.eff_block
    (S := fun b => b = dw.winBid ∨ b = dw.stBid) (fun _ h => Or.inl h) (fun _ h => Or.inr h)
  have hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os := by
    refine LocalEffect.to_libGlobalsOk hlib heff (fun x hm0x hne => ⟨touchesBlock_nil x, ?_, id⟩)
    rintro (rfl | rfl)
    · obtain ⟨blk0, hblk0_g⟩ := Option.isSome_iff_exists.mp hm0x
      have hro := hlib.2.1.1 _ blk0 hblk0_g hne
      have hm_g := (hlib.2.2.roGlobals _ hm0x hne).trans hblk0_g
      rw [hm_g] at hwb'; cases hwb'; rw [hwp] at hro; cases hro.1
    · obtain ⟨blk0, hblk0_g⟩ := Option.isSome_iff_exists.mp hm0x
      have hro := hlib.2.1.1 _ blk0 hblk0_g hne
      have hm_g := (hlib.2.2.roGlobals _ hm0x hne).trans hblk0_g
      rw [hm_g] at hstb; cases hstb; rw [hstp] at hro; cases hro.1
  obtain ⟨stblk2, hstb2⟩ := shb2.sh.sAt.blk_some
  obtain ⟨hmeta, _⟩ := shb2.bytesOut stblk stblk2 (hm1_st.trans hstb) hstb2
  have hs2 := shb2.sh.sAt
  have hpow_lo : 2 ^ 9 ≤ 2 ^ wbits := Nat.pow_le_pow_right (by decide) h9
  have hpow_hi : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) h15
  have hhpow_lo : 2 ^ 8 ≤ 2 ^ hbits := Nat.pow_le_pow_right (by decide) h8
  have hhpow_hi : 2 ^ hbits ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) h16
  refine ⟨hlib2, dw, .ptr dw.stBid 0, wsize, hsize, hblk, rfl, rfl, hnd,
    ⟨stblk2, hstb2, hmeta.2.2.2.1.trans hstk, hmeta.2.2.1.trans hstp, by rw [hmeta.1]; exact hstsz,
      by rw [hmeta.2.1]; exact hstal⟩,
    fw_structAt_typedCell hs2,
    hs2.readNatField?_u32 (fld := "w_size") rfl (by deflate_schema_field_tac)
      (by rw [hv2 _ (by decide)]; exact hv_ws) ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hws32)),
    hs2.readNatField?_u32 (fld := "hash_size") rfl (by deflate_schema_field_tac)
      (by rw [hv2 _ (by decide)]; exact hv_hs) ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hhs32)),
    by subst hws_eq; simpa using hpow_lo, by subst hws_eq; simpa using hpow_hi,
    by subst hhs_eq; simpa using hhpow_lo, by subst hhs_eq; simpa using hhpow_hi,
    hs2.readField?_eq (fld := "prev") rfl (by deflate_schema_field_tac) (by rw [hv2 _ (by decide)]; exact hv_pv),
    ⟨pblk, hpv2.trans hpb, hpk, hpp, hpsz, hpal⟩,
    fun pb hp => hpev pb (hpv2 ▸ hp),
    (let ⟨nb, hnb, hby⟩ := hnp; ⟨nb, hpv2.trans hnb, hby⟩),
    hs2.readField?_eq (fld := "head") rfl (by deflate_schema_field_tac) (by rw [hv2 _ (by decide)]; exact hv_hd),
    hhd2.trans hhb, hhk, hhp, hhsz, hhal, hhev,
    fun i hi => let ⟨hv, hrv, _⟩ := hhd_rd i hi; ⟨hv, (readVal_eq_of_blocks_eq prog.tags hhd2 _ _).trans hrv⟩⟩

/-- `FwEntryObl3` without the `SlideHashPre'` obligation (discharged by `fw_slideHashPre`). -/
def FwEntryObl4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (m : Mem) (os : OSState) (dw : DeflateWitness) (wsize : Nat)
    (vals : FieldVals) (strstart look ins : Nat) (msv : BitVec 32) (bks : Int) (wblk : Block) : Prop :=
  (strstart < wsize + (wsize - 262) →
    FwRestLeaves3 h userExt m os dw wsize (2 * wsize - look - strstart) m os) ∧
  (wsize + (wsize - 262) ≤ strstart →
    ∀ m1 wblk1 m2 vals2 w2, m.nextBlock ≤ m1.nextBlock →
    (∀ x, x ≠ dw.winBid → m1.blocks x = m.blocks x) →
    m1.blocks dw.winBid = some wblk1 →
    BlockWrittenAt wblk wblk1 0
      ((List.range (strstart + look - wsize)).map fun i => wblk.bytes (wsize + i)) →
    SymHeap1B prog.tags m1 os m2 os dw.stBid 0 internalStateSchema vals2 w2 →
    (∀ f, f ∉ (["match_start", "strstart", "block_start", "insert"] : List String) → vals2 f = vals f) →
    vals2 "match_start" = some (.int .u32 (msv - BitVec.ofNat 32 wsize)) →
    vals2 "strstart" = some (.int .u32 (BitVec.ofNat 32 (strstart - wsize))) →
    vals2 "block_start" = some (.int .i64 (BitVec.ofInt 64 bks - BitVec.ofInt 64 (wsize : Int))) →
    vals2 "insert" = some (.int .u32 (BitVec.ofNat 32 (min ins (strstart - wsize)))) →
    (∀ x ∈ w2, x ∈ (["match_start", "strstart", "block_start", "insert"] : List String)) →
    ∀ m3, FrozenSlideHashPost' prog gEnv m0 os0 m2 os [.ptr dw.stBid 0] .void m3 os →
      FwRestLeaves3 h userExt m os dw wsize (2 * wsize - look - (strstart - wsize)) m3 os)

theorem fwEntryObl3_of_4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {strmPtr : Val} {wsize hsize : Nat} {vals : FieldVals} {strstart look ins : Nat}
    {msv : BitVec 32} {bks : Int} {wblk : Block}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hwin : DeflateWindowInv' prog.tags gEnv m strmPtr dw)
    (hs : StructAt prog.tags m dw.stBid 0 internalStateSchema true vals)
    (hv_ws : vals "w_size" = some (.int .u32 (BitVec.ofNat 32 wsize)))
    (hv_hs : vals "hash_size" = some (.int .u32 (BitVec.ofNat 32 hsize)))
    (hws32 : wsize < 2 ^ 32) (hhs32 : hsize < 2 ^ 32)
    (hv_pv : vals "prev" = some (.ptr dw.prevBid 0))
    (hv_hd : vals "head" = some (.ptr dw.headBid 0))
    (hwb : m.blocks dw.winBid = some wblk)
    (hl : FwEntryObl4 h userExt m os dw wsize vals strstart look ins msv bks wblk) :
    FwEntryObl3 h userExt m os dw wsize vals strstart look ins msv bks wblk :=
  ⟨hl.1, fun hsl m1 wblk1 m2 vals2 w2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 =>
    ⟨fw_slideHashPre h hlib hwin hs hv_ws hv_hs hws32 hhs32 hv_pv hv_hd hwb e1 e2 e3 e4 e5 e6,
     hl.2 hsl m1 wblk1 m2 vals2 w2 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11⟩⟩

/-- `fillWindowSpec` with the insertion loop, the `read_buf` state-block framing and `SlideHashPre'`
discharged; the remaining semantic obligations are `hobl`. -/
noncomputable def fillWindowSpec4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hobl : ∀ m os (dw : DeflateWitness) (strmPtr : Val) (wsize : Nat) (vals : FieldVals)
      (strstart look ins matchStart : Nat) (bks : Int) (wblk : Block),
      FillWindowPre' prog gEnv m0 os0 m os [.ptr dw.stBid 0] →
      DeflateWindowInv' prog.tags gEnv m strmPtr dw →
      StructAt prog.tags m dw.stBid 0 internalStateSchema true vals →
      vals "strstart" = some (.int .u32 (BitVec.ofNat 32 strstart)) →
      vals "lookahead" = some (.int .u32 (BitVec.ofNat 32 look)) →
      vals "insert" = some (.int .u32 (BitVec.ofNat 32 ins)) →
      vals "w_size" = some (.int .u32 (BitVec.ofNat 32 wsize)) →
      wsize ≤ 32768 →
      (∃ hsize : Nat, hsize ≤ 65536 ∧ vals "hash_size" = some (.int .u32 (BitVec.ofNat 32 hsize))) →
      vals "prev" = some (.ptr dw.prevBid 0) →
      vals "head" = some (.ptr dw.headBid 0) →
      m.blocks dw.winBid = some wblk →
      (readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some strstart ∧
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some look ∧
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "match_start" = some matchStart ∧
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bks) →
      FwEntryObl4 h userExt m os dw wsize vals strstart look ins (BitVec.ofNat 32 matchStart) bks wblk) :
    FrozenCallSpec prog Zlib.Spec.zlibPointerConfig (Zlib.Spec.zlibExt userExt)
      Zlib.Deflate.deflateTU_fn_fill_window
      (FillWindowPre prog gEnv m0 os0) (FillWindowPostStrong prog gEnv m0 os0) :=
  fillWindowSpec3 h userExt
    (fun m os dw strmPtr wsize vals strstart look ins matchStart bks wblk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
      let ⟨hsize, hhs, hv_hs⟩ := a9
      fwEntryObl3_of_4 h a1.1 a2 a3 a7 hv_hs (by omega) (by omega) a10 a11 a12
        (hobl m os dw strmPtr wsize vals strstart look ins matchStart bks wblk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13))

end Zlib.Proof
