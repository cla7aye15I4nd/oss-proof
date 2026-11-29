import Zlib.Proof.DeflateMainDoneOut
import Zlib.Proof.DeflateApiSetDictWin

/-!
# `deflate()` — the state invariant after `CLEAR_HASH` in the `block_done` branch (`Zlib.Proof.DeflateMainDoneInv`)

`dm_ch_inv`: after `CLEAR_HASH(s)` (all `head` entries 0, `slid = 0`) and, when `lookahead == 0`, the reset
`strstart = block_start = insert = 0`, the full `DeflateStateInv` holds again, with `LibGlobalsOk`, the
`flush_pending` stream facts and `sym_next = 0`.  The window part is the `deflateSetDictionary` agent's
`dapiW_transfer` (`DeflateApiSetDictWin`, read-only), with the new-value record from `dm_fwNewVals_clear` /
`dm_fwNewVals_slid` (variants of `dapiW_fwNewVals_clear` / `…_congr`: `match_available = 0` instead of
`strstart = block_start`); the chain clauses from the all-zero head (`dapiW_chain_zero`).
-/

namespace Zlib.Proof.DeflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof Zlib.Proof.DeflateApi

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem dm_fwNewVals_clear {tags : TypeEnv} {gEnv : Env} {m m' : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {wsize hsize : Nat}
    (hwin : DeflateWindowInv' tags gEnv m (.ptr sb soff) dw)
    (r_ws : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsize)
    (r_hs : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "hash_size" = some hsize)
    (hlk0 : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "lookahead" = some 0)
    (hma0 : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "match_available" = some 0)
    (heq : ∀ g ∈ ["lookahead", "high_water", "ins_h", "match_start"],
      readField? tags m' (.ptr dw.stBid 0) "internal_state" g = readField? tags m (.ptr dw.stBid 0) "internal_state" g)
    (hwb : m'.blocks dw.winBid = m.blocks dw.winBid)
    (z_ss : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some 0)
    (z_bs : readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "block_start" = some 0)
    (z_ins : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "insert" = some 0)
    (z_sl : readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "slid" = some 0) :
    FwNewVals tags m m' dw wsize hsize := by
  obtain ⟨⟨strstart, look, ins, hw, insH, ms, bs, sl, wblk, r_ss, r_lk, r_ins, r_hw, r_ih, r_ms, r_bs, r_sl,
    n1, n2, n3, n4, n5, n6, n7, n8, nma, n3l, hwb0, hinit⟩, _, _, _, _, _, _⟩ :=
    dapiW_self hwin r_ws r_hs
  have elk : look = 0 := Option.some.inj (r_lk.symm.trans hlk0)
  subst elk
  refine ⟨0, 0, 0, hw, insH, ms, 0, 0, wblk, z_ss, (dapiW_nat_of_eq (heq _ (by decide))).trans r_lk, z_ins,
    (dapiW_nat_of_eq (heq _ (by decide))).trans r_hw, (dapiW_nat_of_eq (heq _ (by decide))).trans r_ih,
    (dapiW_nat_of_eq (heq _ (by decide))).trans r_ms, z_bs, z_sl, Nat.le_refl 0, by omega, n3, Nat.zero_le _,
    by omega, by omega, Or.inl rfl, n8, fun ma ml e_ma e_ml => ?_, fun h3 => absurd h3 (by decide),
    hwb.trans hwb0, hinit⟩
  obtain ⟨_, _, h3, _⟩ := nma ma ml e_ma e_ml
  have hne : ma ≠ 1 := fun hma => by
    rw [hma0] at e_ma; injection e_ma with e; omega
  exact ⟨fun hma => absurd hma hne, fun hma => absurd hma.1 hne, fun h3m => absurd (h3 h3m).1 hne,
    fun hma => absurd hma hne⟩

theorem dm_fwNewVals_slid {tags : TypeEnv} {m m' : Mem} {dw : DeflateWitness} {wsize hsize : Nat}
    (hnv : FwNewVals tags m m dw wsize hsize)
    (heq : ∀ g ∈ ["strstart", "lookahead", "insert", "high_water", "ins_h", "match_start", "block_start"],
      readField? tags m' (.ptr dw.stBid 0) "internal_state" g = readField? tags m (.ptr dw.stBid 0) "internal_state" g)
    (z_sl : readIntField? tags m' (.ptr dw.stBid 0) "internal_state" "slid" = some 0)
    (hwb : m'.blocks dw.winBid = m.blocks dw.winBid) :
    FwNewVals tags m m' dw wsize hsize := by
  obtain ⟨ss, lk, ins, hw, ih, ms, bs, sl, wblk, r_ss, r_lk, r_ins, r_hw, r_ih, r_ms, r_bs, r_sl,
    n1, n2, n3, n4, n5, n6, n7, n8, nma, n3l, hwb0, hinit⟩ := hnv
  exact ⟨ss, lk, ins, hw, ih, ms, bs, 0, wblk,
    (dapiW_nat_of_eq (heq _ (by decide))).trans r_ss, (dapiW_nat_of_eq (heq _ (by decide))).trans r_lk,
    (dapiW_nat_of_eq (heq _ (by decide))).trans r_ins, (dapiW_nat_of_eq (heq _ (by decide))).trans r_hw,
    (dapiW_nat_of_eq (heq _ (by decide))).trans r_ih, (dapiW_nat_of_eq (heq _ (by decide))).trans r_ms,
    (dapiW_int_of_eq (heq _ (by decide))).trans r_bs, z_sl,
    n1, n2, n3, n4, n5, n6, Or.inl rfl, n8, nma, n3l, hwb.trans hwb0, hinit⟩

/-- `DMFpCtx` along a step that keeps every non-owned block. -/
theorem dm_frame_ctx {prog : Prog} {mA mB : Mem} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hsbo : sb ∉ dw.ownedList) (C : DMFpCtx prog mA sb soff dw)
    (hfr : ∀ b, (mA.blocks b).isSome = true → b ∉ dw.ownedList → mB.blocks b = mA.blocks b) :
    DMFpCtx prog mB sb soff dw := by
  obtain ⟨Ctc, Csai, Cout, nO0, aO0, hno0, hao0⟩ := C
  obtain ⟨b0, o0, blk0, hp0, hb0, _⟩ := id Ctc
  cases hp0
  have hS : mB.blocks sb = mA.blocks sb := hfr sb (by simp [hb0]) hsbo
  have rN : ∀ fld, readNatField? prog.tags mB (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags mA (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hS
  have rF : ∀ fld, readField? prog.tags mB (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags mA (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hS
  refine ⟨?_, ?_, fun nO aO h1 h2 => ?_, nO0, aO0, (rF _).trans hno0, (rN _).trans hao0⟩
  · rcases Ctc with ⟨b, o, blk, hp, hb, h1, h2, h3⟩; cases hp; exact ⟨_, _, blk, rfl, hS.trans hb, h1, h2, h3⟩
  · obtain ⟨⟨ti, hti⟩, ⟨to_, hto⟩, ⟨ad, had⟩, ⟨dt, hdt⟩⟩ := Csai
    exact ⟨⟨ti, (rN _).trans hti⟩, ⟨to_, (rN _).trans hto⟩, ⟨ad, (rN _).trans had⟩,
      ⟨dt, by unfold readIntField? at hdt ⊢; rw [rF]; exact hdt⟩⟩
  · rw [rF] at h1; rw [rN] at h2
    obtain ⟨hdj, hw⟩ := Cout nO aO h1 h2
    refine ⟨hdj, hw.imp id fun hw' => ?_⟩
    rcases hw' with ⟨ob, ooff, oblk, rfl, hob, hop, hoin⟩
    exact ⟨ob, ooff, oblk, rfl, (hfr ob (by simp [hob]) (fun h => hdj ob rfl (Or.inl h))).trans hob, hop, hoin⟩

set_option maxHeartbeats 8000000 in
theorem dm_ch_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {mX m4 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInv prog.tags gEnv mX (.ptr sb soff) dw) (hlib : LibGlobalsOk prog gEnv m0 os0 mX os)
    (C : DMFpCtx prog mX sb soff dw) (hsbo : sb ∉ dw.ownedList)
    (hsn : readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0)
    (hmav : readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "match_available" = some 0)
    (hch : DMCHOut prog.tags mX m4 os dw) :
    LibGlobalsOk prog gEnv m0 os0 m4 os ∧ DeflateStateInv prog.tags gEnv m4 (.ptr sb soff) dw ∧
    DMFpCtx prog m4 sb soff dw ∧
    readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
  obtain ⟨hsize, m_h2, vals, W, hhs, hst2, hmut, hzero, shb, hsl, hcase⟩ := hch
  have hok_d := internalStateLayoutOK_of_init h
  have hcomp : StructSchemaComplete prog.tags internalStateSchema :=
    h.base.prog_tags_eq ▸ internalStateSchemaComplete
  have hnd : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hinv.1.1
  have hown := DeflateStateInvCore'.owned_heap hinv.1
  have mst : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have mwin : dw.winBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have mprv : dw.prevBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have mhd : dw.headBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have mpb : dw.pbufBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hst_hd : dw.headBid ≠ dw.stBid := fun e => by rw [e] at hnd; simp at hnd
  have hwin_st : dw.winBid ≠ dw.stBid := fun e => by rw [e] at hnd; simp at hnd
  have hwin_hd : dw.winBid ≠ dw.headBid := fun e => by rw [e] at hnd; simp at hnd
  have hprv_st : dw.prevBid ≠ dw.stBid := fun e => by rw [e] at hnd; simp at hnd
  have hprv_hd : dw.prevBid ≠ dw.headBid := fun e => by rw [e] at hnd; simp at hnd
  have hpb_st : dw.pbufBid ≠ dw.stBid := fun e => by rw [e] at hnd; simp at hnd
  have hpb_hd : dw.pbufBid ≠ dw.headBid := fun e => by rw [e] at hnd; simp at hnd
  have hsb_st : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact mst)
  have hsb_hd : sb ≠ dw.headBid := fun e => hsbo (by rw [e]; exact mhd)
  obtain ⟨stblk0, hstb0, _, hstp0, _⟩ := hinv.1.2.1
  have hstb2 : m_h2.blocks dw.stBid = some stblk0 := hst2.trans hstb0
  obtain ⟨stblk4, hstb4⟩ := shb.sh.sAt.blk_some
  -- blocks other than the state block, from `m_h2` to `m4`
  have h24 : ∀ b, b ≠ dw.stBid → (m_h2.blocks b).isSome = true → m4.blocks b = m_h2.blocks b :=
    fun b hb hs => shb.sh.eff_block.2.2.1 b hs (touchesBlock_nil _) hb id
  have hother : ∀ b, b ≠ dw.stBid → b ≠ dw.headBid → (mX.blocks b).isSome = true → m4.blocks b = mX.blocks b :=
    fun b h1 h2 hs => (h24 b h1 (by rw [hmut.2.1 b h2]; exact hs)).trans (hmut.2.1 b h2)
  obtain ⟨hblk0, hhb0, _, hhp0⟩ := hown _ mhd
  obtain ⟨hblk2, hhb2, hhm2, _⟩ := hmut.2.2 hblk0 hhb0
  have hhd4 : m4.blocks dw.headBid = m_h2.blocks dw.headBid := h24 _ hst_hd (by simp [hhb2])
  have hzero4 : ∀ i < hsize, Sem.readVal prog.tags m4 dw.headBid (Int64.ofNat (2 * i)) (.int .u16) =
      some (.int .u16 0#16) := fun i hi => by rw [readVal_eq_of_blocks_eq _ hhd4]; exact hzero i hi
  have hbo0 : StBytesOutside mX m_h2 dw.stBid 0 internalStateSchema [] := by
    intro b0 b hb0 hb
    rw [hstb2] at hb; rw [hstb0] at hb0; cases hb; cases hb0
    exact ⟨BlockMetaEq.refl _, fun _ _ => rfl⟩
  have hbo := StBytesOutside.trans ⟨_, hstb2⟩ hbo0 shb.bytesOut
  simp only [List.nil_append] at hbo
  have hD : dapiW_Disj W := by
    rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (unfold dapiW_Disj; decide)
  have hN := dapiW_stFrameW hok_d hcomp hbo hD hstb0 hstb4
  have hlib4 : LibGlobalsOk prog gEnv m0 os0 m4 os := by
    refine dapiW_lib_step hlib (fun b => b = dw.stBid ∨ b = dw.headBid)
      (fun b hb hs => hother b (fun e => hb (Or.inl e)) (fun e => hb (Or.inr e)) hs) ?_
    rintro b (rfl | rfl)
    · exact ⟨stblk0, stblk4, hstb0, hstp0, hstb4, (hbo stblk0 stblk4 hstb0 hstb4).1⟩
    · exact ⟨hblk0, hblk2, hhb0, hhp0, hhd4.trans hhb2, hhm2⟩
  have hwinX := hinv.toWindowInv
  obtain ⟨_, ws, _, _, _, r_ws, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, maS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_ma, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hma01, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hself, hnp1, _, _, _, hw512, _⟩ := dapiW_self hwinX r_ws hhs
  have hmaS : maS = 0 := by
    have h1 := readNatField?_of_readIntField?_nonneg r_ma (by omega)
    rw [hmav] at h1; injection h1 with e; omega
  subst hmaS
  have hisw : (mX.blocks dw.winBid).isSome = true := by obtain ⟨blk, hb, _⟩ := hown _ mwin; rw [hb]; rfl
  have hisp : (mX.blocks dw.prevBid).isSome = true := by obtain ⟨blk, hb, _⟩ := hown _ mprv; rw [hb]; rfl
  have hispb : (mX.blocks dw.pbufBid).isSome = true := by obtain ⟨blk, hb, _⟩ := hown _ mpb; rw [hb]; rfl
  have hissb : (mX.blocks sb).isSome = true := by
    obtain ⟨_, _, blk, hp, hb, _⟩ := C.1; cases hp; rw [hb]; rfl
  have hwin4' := hother _ hwin_st hwin_hd hisw
  have hprv4 := hother _ hprv_st hprv_hd hisp
  obtain ⟨wr, r_wr, w1, w2⟩ := hinv.1.2.2.2.2.2.2.2.2.2.1
  have hNat : ∀ g, g ∉ W → readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" g =
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" g := fun g hg => dapiW_nat_of_eq (hN g hg)
  have hInt : ∀ g, g ∉ W → readIntField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" g =
      readIntField? prog.tags mX (.ptr dw.stBid 0) "internal_state" g := fun g hg => dapiW_int_of_eq (hN g hg)
  have hhsW : "hash_size" ∉ W := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have key : FwNewVals prog.tags mX m4 dw ws hsize → (∀ x ∈ W, x ∈ dapiWChanged) →
      DeflateIdleLookExtra prog.tags m4 dw →
      LibGlobalsOk prog gEnv m0 os0 m4 os ∧ DeflateStateInv prog.tags gEnv m4 (.ptr sb soff) dw ∧
      DMFpCtx prog m4 sb soff dw ∧
      readNatField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "sym_next" = some 0 := by
    intro hnew hwW hidle
    have win4 := dapiW_transfer hok_d hcomp hwinX hbo hwW ⟨_, hstb4⟩ (hother _ hsb_st hsb_hd hissb)
      (hother _ hpb_st hpb_hd hispb)
      (fun wb hwb => ⟨wb, hwin4'.trans hwb, BlockMetaEq.refl _⟩)
      (fun pb hpb => ⟨pb, hprv4.trans hpb, BlockMetaEq.refl _⟩)
      (fun hb hhb => by rw [hhb0] at hhb; cases hhb; exact ⟨hblk2, hhd4.trans hhb2, hhm2⟩) r_ws hhs
      (NonPtrBytes.congr_block hprv4 hnp1)
      (fun i hi => ⟨0#16, hzero4 i hi, by simp; omega⟩) hnew ?_ ?_
      ⟨wr, (hInt "wrap" (by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)).trans r_wr, w1, w2⟩
    · refine ⟨hlib4, ⟨win4.1, win4.2.1, win4.2.2, hidle⟩,
        dm_frame_ctx hsbo C (fun b hs hb => hother b (fun e => hb (e ▸ mst)) (fun e => hb (e ▸ mhd)) hs),
        (hNat "sym_next" (by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide)).trans hsn⟩
    · intro lv mt ws' hs ss ins _ _ _ f4 _ _
      have e := Option.some.inj (((hNat "hash_size" hhsW).symm.trans f4).symm.trans hhs)
      subst e
      exact ⟨fun _ => (dapiW_chain_zero (pb := dw.prevBid) (ss := ss) (ins := ins) hzero4).1,
        fun _ => (dapiW_chain_zero (pb := dw.prevBid) (ss := ss) (ins := ins) hzero4).2⟩
    · intro lv mt hs ws' ss ins _ _ f3 _ _ _
      have e := Option.some.inj (((hNat "hash_size" hhsW).symm.trans f3).symm.trans hhs)
      subst e
      exact ⟨fun _ i hi => ⟨0#16, hzero4 i hi, Or.inl (by simp)⟩,
        fun _ => (dapiW_chain_zero (pb := dw.prevBid) (ss := ss) (ins := ins) hzero4).2⟩
  rcases hcase with ⟨rfl, hlk0, z_ss, z_bs, z_ins⟩ | ⟨rfl, hlkne⟩
  · refine key (dm_fwNewVals_clear hwinX r_ws hhs hlk0 r_ma (fun g hg => hN g (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl <;> decide)) hwin4' z_ss z_bs z_ins hsl) (by decide) ?_
    intro lk lv lf bs ss f1 f2 f3 f4 f5
    rw [hNat _ (by decide), hlk0] at f1; injection f1 with e1; subst e1
    rw [z_bs] at f4; injection f4 with e4; subst e4
    rw [z_ss] at f5; injection f5 with e5; subst e5
    exact ⟨fun _ => ⟨rfl, Int.le_refl _⟩, fun _ => ⟨rfl, rfl⟩⟩
  · refine key (dm_fwNewVals_slid hself (fun g hg => hN g (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hsl hwin4') (by decide) ?_
    intro lk lv lf bs ss f1 f2 f3 f4 f5
    rw [hNat _ (by decide)] at f1 f5; rw [hInt _ (by decide)] at f2 f3 f4
    exact hinv.2.2.2 lk lv lf bs ss f1 f2 f3 f4 f5


/-- `CLEAR_HASH` + the `lookahead == 0` reset leave the other `internal_state` fields unchanged. -/
theorem dm_ch_flds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {mX m4 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hinv : DeflateStateInv prog.tags gEnv mX (.ptr sb soff) dw) (hch : DMCHOut prog.tags mX m4 os dw) :
    ∀ g, g ∉ (["insert", "block_start", "strstart", "slid"] : List String) →
      readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" g =
        readField? prog.tags mX (.ptr dw.stBid 0) "internal_state" g := by
  obtain ⟨hsize, m_h2, vals, W, hhs, hst2, hmut, hzero, shb, hsl, hcase⟩ := hch
  have hok_d := internalStateLayoutOK_of_init h
  have hcomp : StructSchemaComplete prog.tags internalStateSchema :=
    h.base.prog_tags_eq ▸ internalStateSchemaComplete
  obtain ⟨stblk0, hstb0, _, _, _⟩ := hinv.1.2.1
  have hstb2 : m_h2.blocks dw.stBid = some stblk0 := hst2.trans hstb0
  obtain ⟨stblk4, hstb4⟩ := shb.sh.sAt.blk_some
  have hbo0 : StBytesOutside mX m_h2 dw.stBid 0 internalStateSchema [] := by
    intro b0 b hb0 hb
    rw [hstb2] at hb; rw [hstb0] at hb0; cases hb; cases hb0
    exact ⟨BlockMetaEq.refl _, fun _ _ => rfl⟩
  have hbo := StBytesOutside.trans ⟨_, hstb2⟩ hbo0 shb.bytesOut
  simp only [List.nil_append] at hbo
  have hD : dapiW_Disj W := by
    rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (unfold dapiW_Disj; decide)
  have hN := dapiW_stFrameW hok_d hcomp hbo hD hstb0 hstb4
  intro g hg
  refine hN g (dm_notin_sub ?_ hg)
  rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

/-- Named gap (spec pass, request 31, `TrAlignPost`): `_tr_align` leaves `bi_valid < 8`. -/
def DMTrAlignBiValid (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m2 os m' os' st, FrozenTrAlignLocalPost prog gEnv m0 os0 m2 os [.ptr st 0] .void m' os' →
    ∀ bv, readIntField? prog.tags m' (.ptr st 0) "internal_state" "bi_valid" = some bv → bv < 8

/-- Named gap (spec pass, request 32, `TrAlignPost`): `_tr_align` emits at least one pending byte. -/
def DMTrAlignEmits (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m2 os m' os' st, FrozenTrAlignLocalPost prog gEnv m0 os0 m2 os [.ptr st 0] .void m' os' →
    ∀ pend pend', readNatField? prog.tags m2 (.ptr st 0) "internal_state" "pending" = some pend →
      readNatField? prog.tags m' (.ptr st 0) "internal_state" "pending" = some pend' → pend + 1 ≤ pend'

/-- Named hypothesis (not a spec item): the `block_done` exits from `dmDoneOut` — the `avail_out == 0` return
post and `DMTrlPre` on the fall-through. -/
def DMDBDoneRest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → bs.toNat = 1 →
    (∀ m' os', dmDoneOut prog gEnv m0 os0 m2 os sb soff dw m' os' →
      (∀ m4, FrozenFlushPendingPost prog gEnv m0 os0 m' os' [.ptr sb soff] .void m4 os' →
        readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" = some 0 →
        ∀ m5, MemMutRange m4 m5 st 76 80 →
        readField? prog.tags m5 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
        (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn (.int .i32 0) m5 os') ∧
      (∀ m4 a, FrozenFlushPendingPost prog gEnv m0 os0 m' os' [.ptr sb soff] .void m4 os' →
        readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" = some a → a ≠ 0 →
        DMTrlPre prog gEnv m0 os0 m3 m4 os sb soff flush dw lf))

/-- `DMDBDoneParts5` without the `CLEAR_HASH` field (proved: `dm_ch_inv`). -/
def DMDBDoneParts6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  DMTrAlignBiValid prog gEnv m0 os0 ∧ DMDBDoneRest h userExt B

theorem dmDBDoneParts5_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hp : DMDBDoneParts6 h userExt B) :
    DMDBDoneParts5 h userExt B := by
  refine ⟨hp.1, fun m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 h1 => ⟨?_, hp.2 m mc m3 os sb soff
    flush st lf dw mm m1 os1 bs m2 E hco h2 h1⟩⟩
  intro m'' m4 hl _ hsn hmv hch
  obtain ⟨hos, _, C2, hsbo, _, _, _, _, _⟩ := dm_done_m2 h B E hco h2 h1
  obtain ⟨a1, a2, a3, a4⟩ := dm_ch_inv h hl.2.1 hl.1 (dm_local_ctx hsbo C2 hl) hsbo hsn hmv hch
  exact ⟨a1, a2, a3, a4, dm_ch_flds h hl.2.1 hch⟩

end Zlib.Proof.DeflateMain
