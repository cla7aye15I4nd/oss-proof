import Zlib.Proof.Deflate.Fill.WindowLoopExit

/-!
# `fill_window`: the insertion-loop exit state (`Zlib.Proof.DeflateFillWindowLoopMain`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 6400000

theorem fw_iW_disjoint : ∀ g ∈ internalStateSchema.fields, g.name ∉ (["insert", "ins_h"] : List String) →
    ∀ f ∈ internalStateSchema.fields, f.name ∈ (["insert", "ins_h"] : List String) →
      g.off + g.sz ≤ f.off ∨ f.off + f.sz ≤ g.off := by
  decide

theorem fw_sbo_mono {m m' : Mem} {b : BlockId} {off : Int64} {schema : StructSchema} {w W : List String}
    (h : StBytesOutside m m' b off schema w) (hsub : ∀ x ∈ w, x ∈ W) : StBytesOutside m m' b off schema W :=
  fun blk0 blk h0 h1 => let ⟨hm, hby⟩ := h blk0 blk h0 h1
    ⟨hm, fun idx hout => hby idx (fun f hf hfw => hout f hf (hsub _ hfw))⟩

theorem fw_ar1 {a b c d w : Nat} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c + d ≤ 2 * w) (h4 : w ≤ 32768) :
    a < 2 ^ 32 := by omega

theorem fw_ar3 {a b c d : Int} (g3 : a - b = c - d) (hbm : d = c) : b = a := by omega
theorem fw_ar4 {ai ai0 ai' r : Nat} (h1 : ai' = ai - r) (h2 : ai = ai0) : ai' ≤ ai0 := by omega
theorem fw_ar5 {ai ai0 ai' r look look0 more : Nat} (h1 : ai' = ai - r) (h2 : ai = ai0) (h3 : look = look0)
    (h4 : r = min ai more) : ai' + (look + r) = ai0 + look0 := by omega
theorem fw_ar6 {ai ai0 ai' r more : Nat} (h1 : ai' = ai - r) (h2 : ai = ai0) (h4 : r = min ai more)
    (he : ai' = ai0) : r = 0 := by omega
theorem fw_ar7 {ai ai0 ai' r : Nat} (h1 : ai' = ai - r) (h2 : ai = ai0) (hlt : ai' < ai0) : r > 0 := by omega
theorem fw_ar8 {ai ai0 ai' r more : Nat} (h1 : ai' = ai - r) (h2 : ai = ai0) (h4 : r = min ai more)
    (_hlt : ai' < ai0) : ((ai0 : Int) - (ai' : Int)) = (r : Int) := by omega

theorem fw_loopExit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler} {m : Mem} {os : OSState}
    {dw : DeflateWitness} {wsize more : Nat} {mX : Mem} :
    FwLoopLeaves4 h userExt m os dw wsize more mX os := by
  intro sb soff vals strstart look hstart hwinX htcX hsbn hs hsh hm ins hw wz hex hexw r_wsX hmeq v_strm v_ss v_lk
    v_win r_ss r_lk m' os' r hrb mL shb h3 mA b0 H hH shbA dw' vws' vmore' vn' S' L' I0' ins' hsh' hm' wk' vals0'
    vals1 wblk' pblk' hblk' m1 hregs hstI hdI hleI horI hgeI
  have hrb0 := hrb
  have hstart0 := hstart
  obtain ⟨v_hsh, v_hm, v_ins, v_hw, v_wz, r_hsh, r_hm, r_ins, r_hw, r_wz⟩ := hex
  have hok := internalStateLayoutOK_of_init h
  have hcomp : StructSchemaComplete prog.tags internalStateSchema :=
    h.base.prog_tags_eq ▸ internalStateSchemaComplete
  -- the loop-entry invariant
  rcases hwinX.1 with ⟨hnd, hst_rw, r_stateX, _, _, _, _, _, _, _, _,
    ⟨_, _, lfX, lvlX, _, _, _, _, r_lfX, r_lvlX, _⟩, hwg, hpgX, _⟩
  rcases hwg with ⟨wbits, wsize', wmask, winSize, _, r_ws', r_wmX, r_wsz, h9, h15, hws_eq, hwm_eq, hwinsz, r_winX,
    hwin_rw, r_prevX, hprev_rwX, _, _, hhash, hgrp⟩
  have e_ws : wsize = wsize' := Option.some.inj (r_wsX.symm.trans r_ws')
  have e_wz : wz = winSize := Option.some.inj (r_wz.symm.trans r_wsz)
  subst e_ws e_wz
  rcases hhash with ⟨_, hbits, hsize, hmask, hshift, hblkX, _, _, r_hsX, r_hm', r_hsh', _, h16, hhs_eq, hhm_eq, _, hsh2,
    _, r_headX, hhbX, _, hhpX, _, _, _, _⟩
  have e_hm : hm = hmask := Option.some.inj (r_hm.symm.trans r_hm')
  have e_hsh : hsh = hshift := Option.some.inj (r_hsh.symm.trans r_hsh')
  subst e_hm e_hsh
  rcases hgrp with ⟨_, _, _, _, strstart0, _, look0, _, _, _, _, _, insert0, _, hw0, wblkX, _, _, _, _, r_ss0, _,
    r_lk0, _, _, _, _, _, r_ins0, _, r_hw0, hins_le, hfit, hhw, hfit2, _, _, _, _, _, _, _, _, hwbX, hinitX⟩
  have e1 : strstart = strstart0 := Option.some.inj (r_ss.symm.trans r_ss0)
  have e2 : look = look0 := Option.some.inj (r_lk.symm.trans r_lk0)
  have e3 : ins = insert0 := Option.some.inj (r_ins.symm.trans r_ins0)
  have e4 : hw = hw0 := Option.some.inj (r_hw.symm.trans r_hw0)
  subst e1 e2 e3 e4
  rcases hwin_rw with ⟨wbX, hwbX', _, hwperm, hwsz, _⟩
  have e_wb : wblkX = wbX := Option.some.inj (hwbX.symm.trans hwbX')
  subst e_wb
  have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  have hsw : dw.stBid ≠ dw.winBid := hnd'.1.1
  have hsbst : sb ≠ dw.stBid := fun e => hsbn (e ▸ by simp [DeflateWitness.ownedList])
  have hsbw : sb ≠ dw.winBid := fun e => hsbn (e ▸ by simp [DeflateWitness.ownedList])
  have hpow_hi : 2 ^ wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) h15
  have hw15 : wsize ≤ 32768 := by rw [hws_eq]; exact hpow_hi
  have hhb16 : 2 ^ hbits ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) h16
  have hmore32 : more < 2 ^ 32 := by omega
  -- the `read_buf` postcondition
  obtain ⟨⟨hos', hlib', strmPtr, bufPtr, size, sb2, soff2, dw2, nI, nI', ai, ai', r2, hargs, hstrm, hwinA, hwinA',
    _, haccA, hzsA, hfldA, r_niA, r_aiA, r_niA', r_aiA', hret, hreq, hai', hr0, hrpos, hporA, hfpA, _, hlastA⟩,
    sb3, soff3, buf3, size3, ai3, mr, mb, hargs3, r_ai3, heffR, hsubR⟩ := hrb
  subst os'
  injection hargs with ea ta; injection ta with eb tb; injection tb with ec _
  subst ea eb
  injection ec with _ ec'
  injection hstrm with esb esoff
  subst esb esoff
  injection hargs3 with ea3 ta3; injection ta3 with eb3 tb3; injection tb3 with ec3 _
  injection ea3 with esb3 esoff3
  subst esb3 esoff3 eb3
  injection ec3 with _ ec3'
  have e_r : r = r2 := by injection hret with _ h2
  subst e_r
  have hst2 : dw2.stBid = dw.stBid := by
    have := hwinA.1.2.2.1
    rw [r_stateX] at this
    injection this with e; injection e with e'; exact e'.symm
  obtain ⟨_, hdw⟩ := fw_windowInv_unique hwinX hwinA hst2.symm
  subst hdw
  have e_ai3 : ai = ai3 := Option.some.inj (r_aiA.symm.trans r_ai3)
  subst e_ai3
  have hsz : (BitVec.ofNat 32 more).toNat = more := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hmore32)
  have hsize3 : size3.toNat = more := by rw [← ec3']; exact hsz
  have hsizeE : size.toNat = more := by rw [← ec']; exact hsz
  rw [hsizeE] at hreq
  have hreq' : r.toNat = min ai more := hreq
  have hai'' : ai' = ai - r.toNat := hai'
  have hr0' : r.toNat = 0 → nI' = nI := hr0
  have hrpos' : r.toNat > 0 → ∃ ib ioff bb boff, nI = .ptr ib ioff ∧
      Val.ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int)) = .ptr bb boff ∧
      nI' = .ptr ib (Int64.ofInt (ioff.toInt + r.toNat)) ∧
      (ai' = 0 ∨ Readable m' nI' ai') ∧
      Readable m' (.ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int))) r.toNat ∧
      PreservesOutsideRange mX m' bb boff r.toNat := hrpos
  have hfpA' : ∀ b, (mX.blocks b).isSome → ¬ (b = sb ∨ (r.toNat > 0 ∧
      PtrBlock (Val.ptr dw.winBid (Int64.ofInt ((strstart + look : Nat) : Int))) = some b)) →
      m'.blocks b = mX.blocks b := hfpA.1
  clear hreq hai' hr0 hrpos
  -- blocks
  have hle3 := shb.sh.eff_block
  have hmL : ∀ x, x ≠ dw.stBid → (m'.blocks x).isSome → mL.blocks x = m'.blocks x :=
    fun x hx hs' => hle3.2.2.1 x hs' (by simp [TouchesBlock]) hx (fun h => h)
  obtain ⟨stbX, hstbX, _, hstpX, _⟩ := hst_rw
  have hstm' : m'.blocks dw.stBid = mX.blocks dw.stBid :=
    hfpA' _ (by rw [hstbX]; rfl) (fun hh => hh.elim (fun e => hsbst e.symm)
      (fun ⟨_, e⟩ => by simp only [PtrBlock, Option.some.injEq] at e; exact hsw e.symm))
  obtain ⟨stbL, hstL, _⟩ := hle3.2.2.2.1 dw.stBid stbX (hstm'.trans hstbX) (Or.inr rfl) (fun h => h)
  -- window after `read_buf`
  have hwin' : ∃ wb', m'.blocks dw.winBid = some wb' ∧ BlockMetaEq wblkX wb' ∧
      ∀ j < max hw (strstart + look + r.toNat), ∃ u : UInt8, wb'.bytes j = .byte u := by
    by_cases hrp : r.toNat > 0
    · obtain ⟨ib, ioff, bb, boff, _, hbuf, _, _, hrdb, hporB⟩ := hrpos' hrp
      injection hbuf with ebb eboff
      subst ebb eboff
      obtain ⟨wb', hwb', m1', m2', m3', m4', m5'⟩ := hporB.1 wblkX hwbX
      obtain ⟨wb'', hwb'', hby⟩ := hporB.2 wblkX hwbX
      rw [hwb'] at hwb''; cases hwb''
      have hoff : (Int64.ofInt ((strstart + look : Nat) : Int)).toInt = ((strstart + look : Nat) : Int) :=
        int64_ofInt_toInt (by omega) (by omega)
      refine ⟨wb', hwb', ⟨m1', m2', m3', m4', m5'⟩, fun j hj => ?_⟩
      by_cases hin : strstart + look ≤ j ∧ j < strstart + look + r.toNat
      · obtain ⟨b1, o1, blk1, hp1, hb1, _, hc1⟩ := hrdb
        injection hp1 with eb1 eo1
        subst eb1 eo1
        rw [hwb'] at hb1; cases hb1
        obtain ⟨u, hu⟩ := hc1 (j - (strstart + look)) (by omega)
        rw [hoff, Int.toNat_natCast, Nat.add_sub_cancel' hin.1] at hu
        exact ⟨u, hu⟩
      · rw [hby j (by rw [hoff]; omega)]
        exact hinitX j (by omega)
    · have hr0' : r.toNat = 0 := by omega
      have e := hfpA' dw.winBid (by rw [hwbX]; rfl)
        (fun hh => hh.elim (fun e => hsbw e.symm) (fun ⟨h1, _⟩ => by omega))
      refine ⟨wblkX, e.trans hwbX, BlockMetaEq.refl _, fun j hj => hinitX j (by omega)⟩
  obtain ⟨wb', hwb', hwmeta, hinit'⟩ := hwin'
  have hwbL : mL.blocks dw.winBid = some wb' := (hmL _ (Ne.symm hsw) (by rw [hwb']; rfl)).trans hwb'
  -- reads at `mL`
  have hboL := shb.bytesOut
  have hFL := fw_stFrameGen fw_lW_disjoint hok hcomp hboL (fun x hx => hx) (hstm'.trans hstbX) hstL
  have hNL : ∀ g, g ≠ "lookahead" → readNatField? prog.tags mL (.ptr dw.stBid 0) "internal_state" g =
      readNatField? prog.tags mX (.ptr dw.stBid 0) "internal_state" g := fun g hg =>
    (fw_readNat_congr (hFL g (by simpa using hg))).trans (fw_readNat_congr (hfldA g))
  have hIL : ∀ g, g ≠ "lookahead" → readIntField? prog.tags mL (.ptr dw.stBid 0) "internal_state" g =
      readIntField? prog.tags mX (.ptr dw.stBid 0) "internal_state" g := fun g hg =>
    (fw_readInt_congr (hFL g (by simpa using hg))).trans (fw_readInt_congr (hfldA g))
  have hRL : ∀ g, g ≠ "lookahead" → readField? prog.tags mL (.ptr dw.stBid 0) "internal_state" g =
      readField? prog.tags mX (.ptr dw.stBid 0) "internal_state" g := fun g hg =>
    (hFL g (by simpa using hg)).trans (hfldA g)
  have hlk32 : look + r.toNat < 2 ^ 32 := by omega
  have rL_lk : readNatField? prog.tags mL (.ptr dw.stBid 0) "internal_state" "lookahead" = some (look + r.toNat) :=
    shb.sh.sAt.readNatField?_u32 (fld := "lookahead") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
      ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hlk32))
  have htc' : TypedCell prog.tags m' (.ptr sb soff) (.structTy "z_stream_s") := fw_typedCell_meta' htcX hporA
  have hsbS' : (m'.blocks sb).isSome := fw_typedCell_isSome htc'
  have hsbL : mL.blocks sb = m'.blocks sb := hmL sb hsbst hsbS'
  have hrle : r.toNat ≤ more := by rw [hreq']; exact Nat.min_le_right _ _
  have hfitL : strstart + (look + r.toNat) ≤ 2 * wsize := by omega
  -- the entry-to-loop relation
  obtain ⟨_, _, sb', soff', nI0, nIX, ai0, aiX, look0', lookX, r_strm0, _, hwin_m, _, hsiX, haccX, r_ni0, r_ai0,
    r_niX, r_aiX, r_lk0', r_lkX, eai, eni, elk, hdisj, b5, b6, b7, ⟨str1, wz1, r_s1, r_w1, h263⟩, hporX, _, hm5X,
    heffX⟩ := hstart
  have r_strmX : readField? prog.tags mX (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) := by
    rcases hwinX.1 with ⟨_, _, _, _, _, _, _, r, _⟩; exact r
  have e_sb : Val.ptr sb soff = Val.ptr sb' soff' :=
    Option.some.inj (r_strmX.symm.trans ((hm5X "strm" (by decide)).trans r_strm0))
  injection e_sb with e_sb1 e_sb2
  subst e_sb1 e_sb2
  have e_aiX : ai = aiX := Option.some.inj (r_aiA.symm.trans r_aiX)
  have e_nIX : nI = nIX := Option.some.inj (r_niA.symm.trans r_niX)
  have e_lkX : look = lookX := Option.some.inj (r_lk.symm.trans r_lkX)
  subst e_aiX e_nIX e_lkX
  have e_s1 : strstart = str1 := Option.some.inj (r_ss.symm.trans r_s1)
  have e_w1 : wz1 = 2 * wsize := Option.some.inj (r_w1.symm.trans (hwinsz ▸ r_wsz))
  subst e_s1 e_w1
  have hsbS3 : (mL.blocks sb).isSome := by rw [hsbL]; exact hsbS'
  have r_aiL : readNatField? prog.tags mL (.ptr sb soff) "z_stream_s" "avail_in" = some ai' :=
    (readNatField?_congr_block _ hsbL).trans r_aiA'
  have hm4 : 262 ≤ look + r.toNat ∨ ai' = 0 := by
    rcases Nat.le_total ai more with hle | hle
    · right; rw [hai'', hreq', Nat.min_eq_left hle]; exact Nat.sub_self _
    · left; rw [hreq', Nat.min_eq_right hle]; omega
  have hokS := zStreamLayoutOK_of_init h
  obtain ⟨hai32, rv_ai⟩ := readVal_u32_of_readNatField?_schema hokS rfl (by zlib_schema_field_tac) (by rfl) r_aiL
  -- the loop-exit parameters
  injection hregs with hstr h2
  simp only [fwRegs, List.cons.injEq, Prod.mk.injEq, Val.ptr.injEq] at h2
  obtain ⟨_, _, _, ⟨_, ⟨hstq, _⟩, _⟩, _⟩ := h2
  injection hstr with _ hstr2
  injection hstr2 with hstr3 _
  injection hstr3 with _ hbv
  have hbvN : (strstart - ins) % 2 ^ 32 = (S' - I0') % 2 ^ 32 := by
    have := congrArg BitVec.toNat hbv
    simpa only [BitVec.toNat_ofNat] using this
  obtain ⟨v0_lk, v0_ss, _, v0_hm, _, v0_pv, v0_hd, v0_wm, _, hhm', hwk', hIS', hSL', hS2w', _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _⟩ := hstI
  obtain ⟨hs1, hfeq, v1_ins, ⟨H1, v1_ih, hH1⟩, ⟨w1, hw1, hbo1⟩, heff1, hhash1, _, hnp1, hhz1⟩ := hdI
  rw [← hstq] at hs1 hbo1 heff1
  obtain ⟨stbA, hstA⟩ := shbA.sh.sAt.blk_some
  obtain ⟨stb1, hst1⟩ := hs1.blk_some
  have hboL1 := StBytesOutside.trans ⟨_, hstA⟩ shbA.bytesOut hbo1
  have hF1 := fw_stFrameGen fw_iW_disjoint hok hcomp hboL1 (fun x hx => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl) | hx
    · simp
    · simp
    · rcases hw1 x hx with rfl | rfl <;> simp) hstL hst1
  have hN1 : ∀ g, g ∉ (["insert", "ins_h"] : List String) →
      readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" g =
        readNatField? prog.tags mL (.ptr dw.stBid 0) "internal_state" g := fun g hg => fw_readNat_congr (hF1 g hg)
  have hI1 : ∀ g, g ∉ (["insert", "ins_h"] : List String) →
      readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" g =
        readIntField? prog.tags mL (.ptr dw.stBid 0) "internal_state" g := fun g hg => fw_readInt_congr (hF1 g hg)
  -- reads at `m1` through `vals1`
  have q_ss := hs1.readNatField?_u32 (fld := "strstart") rfl (by deflate_schema_field_tac)
    ((hfeq _ (by decide) (by decide)).trans v0_ss) (BitVec.toNat_ofNat _ _)
  have q_lk := hs1.readNatField?_u32 (fld := "lookahead") rfl (by deflate_schema_field_tac)
    ((hfeq _ (by decide) (by decide)).trans v0_lk) (BitVec.toNat_ofNat _ _)
  have q_hm := hs1.readNatField?_u32 (fld := "hash_mask") rfl (by deflate_schema_field_tac)
    ((hfeq _ (by decide) (by decide)).trans v0_hm) (BitVec.toNat_ofNat _ _)
  have q_wm := hs1.readNatField?_u32 (fld := "w_mask") rfl (by deflate_schema_field_tac)
    ((hfeq _ (by decide) (by decide)).trans v0_wm) (BitVec.toNat_ofNat _ _)
  have q_pv := hs1.readField?_eq (fld := "prev") rfl (by deflate_schema_field_tac)
    ((hfeq _ (by decide) (by decide)).trans v0_pv)
  have q_hd := hs1.readField?_eq (fld := "head") rfl (by deflate_schema_field_tac)
    ((hfeq _ (by decide) (by decide)).trans v0_hd)
  have r1_ss := (hN1 _ (by decide)).trans ((hNL _ (by decide)).trans r_ss)
  have r1_lk := (hN1 _ (by decide)).trans rL_lk
  have r1_hm := (hN1 _ (by decide)).trans ((hNL _ (by decide)).trans r_hm)
  have r1_wm := (hN1 _ (by decide)).trans ((hNL _ (by decide)).trans r_wmX)
  have eS : strstart = S' := by
    have := Option.some.inj (r1_ss.symm.trans q_ss)
    rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
  have eL : look + r.toNat = L' := by
    have := Option.some.inj (r1_lk.symm.trans q_lk)
    rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
  have eHM : hm = hm' := by
    have := Option.some.inj (r1_hm.symm.trans q_hm)
    rw [Nat.mod_eq_of_lt (by omega)] at this; exact this
  subst eS eL eHM
  have eI : ins = I0' := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hbvN; omega
  subst eI
  clear hbvN
  have hpow15 : 2 ^ wk' ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hwk'
  have e2w : 2 ^ wk' = wsize := by
    have := Option.some.inj (r1_wm.symm.trans q_wm)
    rw [Nat.mod_eq_of_lt (by omega)] at this
    have h1 := Nat.two_pow_pos wk'
    have h2 : 1 ≤ wsize := by rw [hws_eq]; exact Nat.two_pow_pos _
    omega
  rw [e2w] at hhash1 hhz1
  have r1_pv := (hF1 "prev" (by decide)).trans ((hRL _ (by decide)).trans r_prevX)
  have r1_hd := (hF1 "head" (by decide)).trans ((hRL _ (by decide)).trans r_headX)
  rw [q_pv] at r1_pv; rw [q_hd] at r1_hd
  injection r1_pv with ep1; injection ep1 with hpq
  injection r1_hd with eh1; injection eh1 with hhq
  rw [hpq] at heff1 hhash1 hnp1
  rw [hhq] at heff1 hhash1 hhz1
  -- blocks
  have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  obtain ⟨⟨_, hsp_, hsh_, _, _⟩, ⟨hwp, hwh, _, _⟩, ⟨hph, _, _⟩, _, _⟩ := hnd'
  have hA_eq : ∀ x, x ≠ dw.stBid → (mL.blocks x).isSome → mA.blocks x = mL.blocks x :=
    fun x hx hs' => shbA.sh.eff_block.2.2.1 x hs' (by simp [TouchesBlock]) hx (fun h => h)
  have hrel1 : ∀ x, x ≠ dw.stBid → x ≠ dw.prevBid → x ≠ dw.headBid → (m'.blocks x).isSome →
      m1.blocks x = m'.blocks x := by
    intro x h1 h2 h3' hs'
    have eL' := hmL x h1 hs'
    have eA := hA_eq x h1 (by rw [eL']; exact hs')
    have e1 := heff1.2.2.1 x (by rw [eA, eL']; exact hs') (by simp [TouchesBlock])
      (by rintro (h | h | h) <;> contradiction) id
    rw [e1, eA, eL']
  rcases hprev_rwX with ⟨pbX, hpbX, _, hppX, _, _⟩
  have hpm' : m'.blocks dw.prevBid = mX.blocks dw.prevBid :=
    hfpA' _ (by rw [hpbX]; rfl) (fun hh => hh.elim (fun e => hsbn (e ▸ by simp [DeflateWitness.ownedList]))
      (fun ⟨_, e⟩ => by simp only [PtrBlock, Option.some.injEq] at e; exact hwp e))
  have hhm'' : m'.blocks dw.headBid = mX.blocks dw.headBid :=
    hfpA' _ (by rw [hhbX]; rfl) (fun hh => hh.elim (fun e => hsbn (e ▸ by simp [DeflateWitness.ownedList]))
      (fun ⟨_, e⟩ => by simp only [PtrBlock, Option.some.injEq] at e; exact hwh e))
  have hpvA : mA.blocks dw.prevBid = m'.blocks dw.prevBid :=
    (hA_eq _ (Ne.symm hsp_) (by rw [hmL _ (Ne.symm hsp_) (by rw [hpm', hpbX]; rfl), hpm', hpbX]; rfl)).trans
      (hmL _ (Ne.symm hsp_) (by rw [hpm', hpbX]; rfl))
  have hhdA : mA.blocks dw.headBid = m'.blocks dw.headBid :=
    (hA_eq _ (Ne.symm hsh_) (by rw [hmL _ (Ne.symm hsh_) (by rw [hhm'', hhbX]; rfl), hhm'', hhbX]; rfl)).trans
      (hmL _ (Ne.symm hsh_) (by rw [hhm'', hhbX]; rfl))
  -- reads at `m'` and the hash state at the loop entry
  obtain ⟨_, _, _, _, _, _, _, _, mtX, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_mtX, _⟩ := hpgX
  have r'_lv : readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "level" = some lvlX :=
    (fw_readInt_congr (hfldA _)).trans r_lvlX
  have r'_mt := (fw_readNat_congr (hfldA "matches")).trans r_mtX
  have r'_ws := (fw_readNat_congr (hfldA "w_size")).trans r_wsX
  have r'_hs := (fw_readNat_congr (hfldA "hash_size")).trans r_hsX
  have r'_ss := (fw_readNat_congr (hfldA "strstart")).trans r_ss
  have r'_ins := (fw_readNat_congr (hfldA "insert")).trans r_ins
  rcases hwinA'.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwgA, _, _, _, _, _, _, _, _, hchainA, _⟩
  rcases hwgA with ⟨_, wsA, _, _, _, r_wsA, _, _, _, _, _, _, _, _, _, _, _, _, hnpA, hhashA, _⟩
  rcases hhashA with ⟨_, _, hsA, _, _, _, _, _, r_hsA, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhdA'⟩
  have e_wsA : wsize = wsA := Option.some.inj (r'_ws.symm.trans r_wsA)
  have e_hsA : hsize = hsA := Option.some.inj (r'_hs.symm.trans r_hsA)
  subst e_wsA e_hsA
  have hFHA : FwHashState prog.tags mA dw.headBid dw.prevBid hsize wsize strstart ins (lvlX ≠ 0 ∨ mtX = 0)
      (lvlX = 0 ∧ mtX = 1) := by
    have hc := hchainA lvlX mtX wsize hsize strstart ins r'_lv r'_mt r'_ws r'_hs r'_ss r'_ins
    have hsx := hwinA'.2.2.1 lvlX mtX hsize wsize strstart ins r'_lv r'_mt r'_hs r'_ws r'_ss r'_ins
    refine ⟨fun hA => (hc.1 hA).congr_blocks hhdA hpvA, fun hB => (hc.2 hB).congr_blocks hhdA hpvA,
      fun hA i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨v, hv, hc'⟩ := hsx.1 hA i hi
      exact ⟨v, (readVal_eq_of_blocks_eq prog.tags hhdA _ _).trans hv, hc'⟩
    · obtain ⟨v, hv, hc'⟩ := hhdA' i hi
      exact ⟨v, (readVal_eq_of_blocks_eq prog.tags hhdA _ _).trans hv, hc'⟩
  have hsize1 : 1 ≤ hsize := by rw [hhs_eq]; exact Nat.two_pow_pos _
  have ehs : hm + 1 = hsize := by rw [hhm_eq]; exact Nat.sub_add_cancel hsize1
  rw [ehs] at hhash1 hhz1
  have hFH1 := hhash1 _ _ hFHA
  have hFZA : FwHorizon prog.tags mA dw.headBid hsize wsize (strstart + (look + r.toNat)) (lvlX ≠ 0 ∨ mtX = 0)
      (lvlX = 0 ∧ mtX = 1) :=
    ((DeflateHeadHorizon.toFw hwinA'.2.2.2 r'_lv r'_mt r'_hs r'_ws r'_ss ((fw_readNat_congr (hfldA _)).trans r_lk)).congr_blocks
      hhdA).mono (by omega)
  have hFZ1 := hhz1 _ _ _ (by omega) hFZA
  have hnpm1 : NonPtrBytes m1 dw.prevBid (2 * wsize) := hnp1 _ (NonPtrBytes.congr_block hpvA hnpA)
  -- the relaxed mid state at the loop exit
  have hins'32 : ins' < 2 ^ 32 := fw_ar1 hleI hins_le hfitL hw15
  have r1_ins := hs1.readNatField?_u32 (fld := "insert") rfl (by deflate_schema_field_tac) v1_ins
    ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hins'32))
  have r1_ih := hs1.readNatField?_u32 (fld := "ins_h") rfl (by deflate_schema_field_tac) v1_ih rfl
  have r1_hs := (hN1 _ (by decide)).trans ((hNL _ (by decide)).trans r_hsX)
  have r1_ws := (hN1 _ (by decide)).trans ((hNL _ (by decide)).trans r_wsX)
  have r1_lv := (hI1 _ (by decide)).trans ((hIL _ (by decide)).trans r_lvlX)
  have r1_mt := (hN1 _ (by decide)).trans ((hNL _ (by decide)).trans r_mtX)
  have r1_hw := (hN1 _ (by decide)).trans ((hNL _ (by decide)).trans r_hw)
  have r1_wz := (hN1 _ (by decide)).trans ((hNL _ (by decide)).trans (hwinsz ▸ r_wsz))
  have hwb1 : m1.blocks dw.winBid = some wb' := (hrel1 _ (Ne.symm hsw) hwp hwh (by rw [hwb']; rfl)).trans hwb'
  have hbo3 : StBytesOutside m' m1 dw.stBid 0 internalStateSchema ["lookahead", "insert", "ins_h"] :=
    fw_sbo_mono (StBytesOutside.trans ⟨_, hstL⟩ hboL hboL1) (fun x hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | (rfl | rfl) | hx
      · simp
      · simp
      · simp
      · rcases hw1 x hx with rfl | rfl <;> simp)
  have hmid2 : FwMidW2 prog gEnv dw sb soff m1 :=
    ⟨m', stb1, look, look + r.toNat, strstart, hw, 2 * wsize, wb', ins', H1.toNat, hsize, wsize, mtX, lvlX,
      hwinA', hrel1, hsbS',
      fun pblk hp => by
        obtain ⟨b', h1, h2, _⟩ := heff1.2.2.2.1 dw.prevBid pblk (hpvA.trans hp) (Or.inr (Or.inr (Or.inl rfl))) id
        exact ⟨b', h1, h2⟩,
      fun hblk hp => by
        obtain ⟨b', h1, h2, _⟩ := heff1.2.2.2.1 dw.headBid hblk (hhdA.trans hp) (Or.inr (Or.inr (Or.inr rfl))) id
        exact ⟨b', h1, h2⟩,
      hbo3, hst1, (fw_readNat_congr (hfldA _)).trans r_lk, Nat.le_add_right _ _, r1_lk, r1_ss, r1_hw, r1_wz,
      hfitL, hwinsz ▸ hhw, Nat.mul_le_mul_left 2 hw15, hwb1, by rw [hwmeta.2.2.1]; exact hwperm,
      by rw [hwmeta.1, ← hwinsz]; exact hwsz, hsw,
      fun j hj => hinit' j (by rwa [Nat.add_assoc]), r1_ins, r1_ih, r1_hs, r1_ws, r1_lv, r1_mt,
      Nat.le_trans hleI hins_le, Nat.lt_of_le_of_lt hH1 (ehs ▸ Nat.lt_succ_self hm),
      fun h3' => horI.resolve_right (Nat.not_lt.mpr (Nat.le_trans h3' (Nat.le_add_right _ _))), hnpm1, hFH1, hFZ1⟩
  have hsb1 : m1.blocks sb = m'.blocks sb := hrel1 sb hsbst
    (fun e => hsbn (e ▸ by simp [DeflateWitness.ownedList]))
    (fun e => hsbn (e ▸ by simp [DeflateWitness.ownedList])) hsbS'
  have hsbS1 : (m1.blocks sb).isSome := by rw [hsb1]; exact hsbS'
  have r_ai1 : readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_in" = some ai' :=
    (readNatField?_congr_block _ hsb1).trans r_aiA'
  have heffm1 : LocalEffect m' m1 os os [] (fun b => b = dw.stBid ∨ b = dw.prevBid ∨ b = dw.headBid)
      (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_blocks_noAlloc (LocalEffect.trans_blocks_noAlloc hle3 shbA.sh.eff_block
      (fun _ h => Or.inl h) (fun _ h => Or.inl h)) heff1 (fun _ h => h) (fun _ h => h)
  have hlib1 : LibGlobalsOk prog gEnv m0 os0 m1 os := by
    refine LocalEffect.to_libGlobalsOk hlib' heffm1 (fun x hm0x hne => ⟨touchesBlock_nil x, ?_, id⟩)
    obtain ⟨blk0, hblk0_g⟩ := Option.isSome_iff_exists.mp hm0x
    have hro := hlib'.2.1.1 _ blk0 hblk0_g hne
    have hm_g := (hlib'.2.2.roGlobals _ hm0x hne).trans hblk0_g
    rintro (rfl | rfl | rfl)
    · rw [hstm', hstbX] at hm_g; cases hm_g; rw [hstpX] at hro; cases hro.1
    · rw [hpm', hpbX] at hm_g; cases hm_g; rw [hppX] at hro; cases hro.1
    · rw [hhm'', hhbX] at hm_g; cases hm_g; rw [hhpX] at hro; cases hro.1
  have hsi1 : ∀ lvl,
      readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "level" = some lvl → lvl ≠ 0 →
      ((∃ lf, readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧ lf ≠ -2) ∨
       (look + r.toNat = 0 ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw)) →
      DeflateIdleLookExtra prog.tags m1 dw := by
    intro lvl e1 e2 hc
    intro la lv lf bs ss f1 f2 f3 f4 f5
    rw [hN1 _ (by decide)] at f1 f5
    rw [hI1 _ (by decide)] at f2 f3 f4
    rw [hIL _ (by decide), fw_readInt_congr (b6 "level" (by decide))] at f2
    rw [hIL _ (by decide), fw_readInt_congr (b6 "last_flush" (by decide))] at f3
    have elv : lv = lvl := Option.some.inj (f2.symm.trans e1)
    refine ⟨fun h0 => absurd (elv ▸ h0) e2, fun hlf => ?_⟩
    have ela : la = look + r.toNat := Option.some.inj (f1.symm.trans rL_lk)
    rcases hc with ⟨lf0, r_lf0, hlf0⟩ | ⟨hl0, hsi⟩
    · exact absurd ((Option.some.inj (f3.symm.trans r_lf0)) ▸ hlf) hlf0
    · rcases hwin_m.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwgm, _⟩
      rcases hwgm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgrpm⟩
      rcases hgrpm with ⟨bsm, _, _, _, ssm, _, _, _, _, _, _, _, _, _, _, _, r_bsm, _, _, _, r_ssm, _⟩
      obtain ⟨_, hbm⟩ := (hsi.2.2.2 look0' lvl lf bsm ssm r_lk0' e1 f3 r_bsm r_ssm).2 hlf
      obtain ⟨s1, b1, g1, g2, g3⟩ := b7 ssm bsm r_ssm r_bsm
      rw [hNL _ (by decide)] at f5
      rw [hIL _ (by decide)] at f4
      have es : ss = s1 := Option.some.inj (f5.symm.trans g1)
      have eb : bs = b1 := Option.some.inj (f4.symm.trans g2)
      subst es eb
      exact ⟨ela.trans hl0, fw_ar3 g3 hbm⟩
  have hp1 : FwPost0L2 prog gEnv m0 os0 m os dw m1 os := by
    refine ⟨rfl, hlib1, sb, soff, nI0, nI', ai0, ai', look0', look + r.toNat, r_strm0, hsbn, hwin_m, hmid2, hsi1,
      (haccX.trans ⟨haccA, hlastA.2⟩).congr_right hsb1, r_ni0, r_ai0, (readField?_congr_block _ hsb1).trans r_niA',
      r_ai1, r_lk0', r1_lk, fw_ar4 hai'' eai, fw_ar5 hai'' eai elk hreq', fun he => ?_, fun hlt => ?_,
      fun fld hm => (readField?_congr_block _ hsb1).trans ((hzsA fld hm).trans (b5 fld hm)),
      fun fld hm => (hF1 fld (fun hmem => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;> exact absurd hm (by decide))).trans
        ((hRL fld (by rintro rfl; exact absurd hm (by decide))).trans (b6 fld hm)),
      fun s0 b0 f1 f2 => let ⟨s1, b1, g1, g2, g3⟩ := b7 s0 b0 f1 f2
        ⟨s1, b1, (hN1 _ (by decide)).trans ((hNL _ (by decide)).trans g1),
          (hI1 _ (by decide)).trans ((hIL _ (by decide)).trans g2), g3⟩,
      ⟨strstart, 2 * wsize, r1_ss, (hN1 _ (by decide)).trans ((hNL _ (by decide)).trans (hwinsz ▸ r_wsz)), h263⟩,
      fw_por_congr hsb1 (hporX.trans hporA), hsbS1, hm4,
      fun fld hm => (hF1 fld (fun hmem => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;> exact hm (by decide))).trans
        ((hRL fld (by rintro rfl; exact hm (by decide))).trans (hm5X fld hm)),
      fw_eff_trans (fw_eff_trans2 heffX (fw_eff_reshape heffR (fun b hb => ?_) hporA)) heffm1
        (fun b hb => by rcases hb with h | h | h
                        · exact Or.inl h
                        · exact Or.inr (Or.inr (Or.inl h))
                        · exact Or.inr (Or.inr (Or.inr h)))⟩
    · have hr0 : r.toNat = 0 := fw_ar6 hai'' eai hreq' he
      rw [hr0' hr0]; exact eni
    · have hrp : r.toNat > 0 := fw_ar7 hai'' eai hlt
      obtain ⟨ib, ioff, bb, boff, e_nI, _, e_nI', hrd', _, _⟩ := hrpos' hrp
      have hd0 : DisjointFrom nI0 (fun b => b = sb ∨ b ∈ dw.ownedList) := hdisj.resolve_left (Nat.pos_iff_ne_zero.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))
      rw [← eni] at hd0
      refine ⟨ib, ioff, eni ▸ e_nI, ?_, hrd'.imp id fun hrd => ⟨fw_readable_congr (fun b hb => ?_) hrd, ?_⟩⟩
      · have : ((ai0 : Int) - (ai' : Int)) = (r.toNat : Int) := fw_ar8 hai'' eai hreq' hlt
        rw [this]; exact e_nI'
      · have hbib : b = ib := by subst e_nI'; simp only [PtrBlock, Option.some.injEq] at hb; exact hb.symm
        subst hbib
        have hnot : b ∉ dw.ownedList := fun hm => hd0 b (by rw [e_nI]; rfl) (Or.inr hm)
        exact hrel1 b (fun e => hnot (e ▸ by simp [DeflateWitness.ownedList]))
          (fun e => hnot (e ▸ by simp [DeflateWitness.ownedList]))
          (fun e => hnot (e ▸ by simp [DeflateWitness.ownedList])) (fw_readable_isSome hrd hb)
      · intro b hb
        subst e_nI'
        simp only [PtrBlock, Option.some.injEq] at hb
        subst hb
        exact hd0 _ (by rw [e_nI]; rfl)
    · rcases hsubR b hb with h1 | ⟨_, h2⟩
      · exact Or.inl h1
      · simp only [PtrBlock, Option.some.injEq] at h2
        exact Or.inr (Or.inr (Or.inl h2.symm))
  exact ⟨hp1, fw_typedCell_congr hsb1 htc'⟩

end Zlib.Proof
