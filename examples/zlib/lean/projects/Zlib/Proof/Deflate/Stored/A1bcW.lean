import Zlib.Proof.Deflate.Stored.A1bcV

/-!
# `deflate_stored` A1 sub-segments b and c: `DsTailA1bcVC` from a pure obligation (`Zlib.Proof.DeflateStoredA1bcW`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- The conditional A1 slide from `m` to `mB`. -/
def DsBcSl (tags : TypeEnv) (stBid winBid : BlockId) (os : OSState) (wsz ws ss0 ins0 mtN u : Nat) (m mB : Mem) : Prop :=
  (ws - ss0 ≤ u ∧ ∃ mS mC m1, MemMutRange m mS stBid 172 176 ∧
    readNatField? tags mS (.ptr stBid 0) "internal_state" "strstart" = some (ss0 - wsz) ∧
    (∀ fld, fld ≠ "strstart" → readField? tags mS (.ptr stBid 0) "internal_state" fld =
      readField? tags m (.ptr stBid 0) "internal_state" fld) ∧
    MemcpyPost mS os [.ptr winBid (Int64.ofNat 0), .ptr winBid (Int64.ofNat wsz),
      .int .u64 (BitVec.ofNat 64 (ss0 - wsz))] (.ptr winBid (Int64.ofNat 0)) mC os ∧
    DsMtStep tags stBid mtN mC m1 ∧
    readNatField? tags m1 (.ptr stBid 0) "internal_state" "insert" = some ins0 ∧
    readNatField? tags m1 (.ptr stBid 0) "internal_state" "strstart" = some (ss0 - wsz) ∧
    DsInsClamp tags stBid ins0 (ss0 - wsz) m1 mB) ∨
  (u < ws - ss0 ∧ mB = m)

/-- State after A1 sub-segments b and c (`n`: registers at the block entry). -/
def DsBc4 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (n : Nat) (t : SymState) : Prop :=
  ∃ (sp : SymState) (u : BitVec IntKind.u32.bits) (dw : DeflateWitness) (sb : BlockId) (soff : Int64)
      (ib : BlockId) (io : Nat) (iblk : Block) (wsz ws ss0 ins0 mtN ssB insB : Nat) (mB mC m2 : Mem)
      (d : BitVec IntKind.u32.bits),
    DsA1Pre prog gEnv m0 os0 s0 sp u ∧ sp.stack = [] ∧ sp.regs.length = n ∧ t.regs = sp.regs ∧ t.stack = [] ∧
    t.os = sp.os ∧ stBid = dw.stBid ∧ DeflateStateInv prog.tags gEnv sp.mem (.ptr sb soff) dw ∧
    readField? prog.tags sp.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readField? prog.tags sp.mem (.ptr sb soff) "z_stream_s" "next_in" = some (.ptr ib (Int64.ofNat io)) ∧
    sp.mem.blocks ib = some iblk ∧ u.toNat ≤ io ∧ io ≤ iblk.size ∧
    (∀ j, io - u.toNat ≤ j → j < io → ∃ byte : UInt8, iblk.bytes j = .byte byte) ∧
    ib ∉ dw.ownedList ∧ ib ≠ sb ∧
    readNatField? prog.tags sp.mem (.ptr stBid 0) "internal_state" "w_size" = some wsz ∧
    readNatField? prog.tags sp.mem (.ptr stBid 0) "internal_state" "window_size" = some ws ∧
    readNatField? prog.tags sp.mem (.ptr stBid 0) "internal_state" "strstart" = some ss0 ∧
    readNatField? prog.tags sp.mem (.ptr stBid 0) "internal_state" "insert" = some ins0 ∧
    readNatField? prog.tags sp.mem (.ptr stBid 0) "internal_state" "matches" = some mtN ∧ u.toNat < wsz ∧
    DsBcSl prog.tags stBid dw.winBid sp.os wsz ws ss0 ins0 mtN u.toNat sp.mem mB ∧
    readNatField? prog.tags mB (.ptr stBid 0) "internal_state" "strstart" = some ssB ∧
    readNatField? prog.tags mB (.ptr stBid 0) "internal_state" "insert" = some insB ∧
    MemcpyPost mB sp.os [.ptr dw.winBid (Int64.ofNat ssB), .ptr ib (Int64.ofNat (io - u.toNat)),
      .int .u64 (BitVec.ofNat 64 u.toNat)] (.ptr dw.winBid (Int64.ofNat ssB)) mC sp.os ∧
    MemMutRange mC m2 stBid 172 176 ∧ MemMutRange m2 t.mem stBid 5932 5936 ∧
    readNatField? prog.tags t.mem (.ptr stBid 0) "internal_state" "strstart" = some ((ssB + u.toNat) % 2 ^ 32) ∧
    d.toNat = min u.toNat (BitVec.ofNat IntKind.u32.bits wsz - BitVec.ofNat IntKind.u32.bits insB).toNat ∧
    readNatField? prog.tags t.mem (.ptr stBid 0) "internal_state" "insert" = some ((insB + d.toNat) % 2 ^ 32) ∧
    (∀ fld, fld ≠ "strstart" → fld ≠ "insert" → readField? prog.tags t.mem (.ptr stBid 0) "internal_state" fld =
      readField? prog.tags mC (.ptr stBid 0) "internal_state" fld)

/-- Obligation (A1bc end, a pure state implication): the block exit after A1 sub-segments b and c gives
`DsA1Q`. -/
def DsTailA1bcEndOk (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 t : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (mb used : BitVec IntKind.u32.bits)
    (n : Nat),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsBc4 prog gEnv m0 os0 s0 stBid n t → DsA1Q prog gEnv m0 os0 s0 stBid flush n (t.exitBlock n 0)

theorem dsTailA1bcVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hEnd : DsTailA1bcEndOk prog gEnv m0 os0) : DsTailA1bcVC h userExt := by
  intro K s0 s stBid flush mb used u hr0 hs0 hent hpre hwle _
  obtain ⟨r, stk, m, os⟩ := s
  have hpre' := hpre
  obtain ⟨hm, hu, hu0⟩ := hpre'
  obtain ⟨hstk, hsr, hT⟩ := ds_m1_facts hr0 hs0 hm
  simp only at hstk hsr hT hu hwle
  subst hstk
  obtain ⟨dw, sb, soff, ib, io, iblk, hstd, hinv, hstrm, hni, hib, huio, hiosz, hbytesI, hibO, hibsb⟩ :=
    ds_aa_input h hr0 hs0 hent hm hu hu0
  simp only at hinv hstrm hni hib
  subst hstd
  have hm' := hm
  obtain ⟨s2, ⟨⟨_, _, hreg2, _, _⟩, _⟩, _, _, _, _, hregs3, _⟩ := hm'
  have hmc : r.lookup "memcpy" = none :=
    (hregs3 _ (by decide)).trans ((hreg2 _ (by simp [dsLoopLocals])).trans (by rw [hr0]; rfl))
  obtain ⟨_, dwT, sbT, soffT, _, _, _, _, _, _, _, _, hstdT, _, _, _, _, _, _, htc, hinvT, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hsbo, _⟩ := hT
  have edw : dwT = dw := ds_dw_unique hinvT.1 hinv.1 hstdT.symm
  subst dwT
  have esb := Option.some.inj (hinvT.1.2.2.2.2.2.2.2.1.symm.trans hstrm)
  simp only [Val.ptr.injEq] at esb
  obtain ⟨e1, e2⟩ := esb
  subst sbT soffT
  obtain ⟨wsz, wsA, ss, look, bs, hwz, hwsA, hss, hbs, hws2, hw32k, hsslook, _, _⟩ := ds_inv_win hinv
  have huw := hwle wsz hwz
  obtain ⟨wsB, hw, wblk, hwsB, hwin, hwb, hwbsz, _, hhwws, hsshw, hbytes0⟩ := ds_inv_win2 hinv
  have ewsAB : wsA = wsB := Option.some.inj (hwsA.symm.trans hwsB)
  subst ewsAB
  have hssh := hsshw ss hss
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    _, ⟨wb0, hwb0, _, hwp, _, _⟩, _⟩
  have ewb : wb0 = wblk := Option.some.inj (hwb0.symm.trans hwb)
  subst wb0
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, mtN, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, rmt, _⟩
  obtain ⟨ins, ssI, rins, rssI, _⟩ := ds_inv_ins hinv
  have essI := Option.some.inj (rssI.symm.trans hss)
  subst ssI
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsb_st : sb ≠ dw.stBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  have hsbW : sb ≠ dw.winBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  have hibS : ib ≠ dw.stBid := fun e => hibO (by simp [e, DeflateWitness.ownedList])
  have hibW : ib ≠ dw.winBid := fun e => hibO (by simp [e, DeflateWitness.ownedList])
  have hSW : dw.stBid ≠ dw.winBid := hnd.1.1
  have hst0 := hinv.1.2.1
  have htcS := ds_structAt_typedCell (TreesCore.DeflateStateInvCore.to_structAt_empty h hinv.1)
  have hszi := iblk.sizeLt; rw [ptrDiffLimit_val] at hszi
  have hrd : Readable m (.ptr ib (Int64.ofNat (io - u.toNat))) u.toNat := by
    have hto := int64_ofNat_toInt_dw (n := io - u.toNat) (by omega)
    refine ⟨ib, _, iblk, rfl, hib, inBounds_iff.mpr ⟨by rw [hto]; omega,
      by rw [hto, Int.toNat_natCast]; omega⟩, fun i hi => ?_⟩
    rw [hto, Int.toNat_natCast]
    exact hbytesI _ (by omega) (by omega)
  obtain ⟨hws64, hws_rf⟩ := ds_rf_u64 hok rfl (by deflate_schema_field_tac) rfl hwsA
  obtain ⟨hss32, hss_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss
  have hwsT : (BitVec.ofNat IntKind.u64.bits wsA).toNat = wsA := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hws64
  have hssT : (BitVec.ofNat IntKind.u32.bits ss).toNat = ss := ds_toNat_ofNat32 ss hss32
  have hle0 : (BitVec.ofNat IntKind.u32.bits ss).toNat ≤ (BitVec.ofNat IntKind.u64.bits wsA).toNat := by
    rw [hwsT, hssT]; omega
  have hdT : (BitVec.ofNat IntKind.u64.bits ((BitVec.ofNat IntKind.u64.bits wsA).toNat -
      (BitVec.ofNat IntKind.u32.bits ss).toNat)).toNat = wsA - ss := by
    rw [hwsT, hssT, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [dsA1bc_shape, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  unfold dsBcSlide dsBcCond
  rw [vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_)
    (dsEval_bin (op := .le) (prog := prog) (cfg := zlibPointerConfig)
      (contracts := (dsSpecs h userExt).toContracts) (baseEnv := gEnv)
      (dsEval_bin (op := .sub)
        (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hws_rf)
        (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hss_rf)
        rfl rfl (ds_s_sub_64_32 _ _) (ds_v_sub_64_32 _ _ hle0))
      (dsEval_var_mk hu rfl Val.noConfusion) rfl rfl trivial (ds_v_le_64_32 _ _))
  subst hs hmv hmh hv' ht
  unfold vcBranch vcTruthy
  rw [hdT]
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · -- the slide
    have hx := ds_ite_ne' hb
    rw [vcStmtGen_block_cons_mk]
    refine ds_bc_slide_list h userExt hsr hmc hss hwz (mtN := mtN) (by unfold readNatField? at rmt ⊢; exact rmt) rins hwin
      (by omega) (by omega) hwb hwp (by omega) (fun j hj => hbytes0 (wsz + j) (by omega)) hst0 hsb_st hsbW hSW
      htc htcS (fun mS mC m1 mB hmS hssS hfS hpost hmt1 hins1 hss1 hcl => ?_)
    change vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy _
      ((SymState.mk r [] mB os).exitBlock r.length ([] : Env).length) [dsBcCpy, dsBcSs, dsBcIns]
    rw [SymState.exitBlock_self_ds (SymState.mk r [] mB os) (L := r.length) (S := ([] : Env).length) rfl rfl]
    have hwbS : mS.blocks dw.winBid = some wblk := (hmS.2.1 _ (fun e => hSW e.symm)).trans hwb
    obtain ⟨_, hmmW, wblk2, hwbC, hmetaW, _⟩ := ds_slide_mc (hw := 0) hpost hwbS (by omega)
      (fun j hj => hbytes0 (wsz + j) (by omega)) (fun j hj => absurd hj (Nat.not_lt_zero _))
    have hmm1 : MemMutRange mC m1 dw.stBid 5928 5932 := by
      rcases hmt1 with ⟨_, hmm, _⟩ | ⟨_, rfl⟩
      · exact hmm
      · exact MemMutRange.refl _ _ _ _
    have hmmB : MemMutRange m1 mB dw.stBid 5932 5936 := by
      rcases hcl with ⟨_, hmm, _, _⟩ | ⟨_, rfl⟩
      · exact hmm
      · exact MemMutRange.refl _ _ _ _
    have hothB : ∀ x, x ≠ dw.stBid → x ≠ dw.winBid → mB.blocks x = m.blocks x := fun x h1 h2 =>
      (hmmB.2.1 x h1).trans ((hmm1.2.1 x h1).trans ((hmmW.2.1 x h2).trans (hmS.2.1 x h1)))
    have hSC : mC.blocks dw.stBid = mS.blocks dw.stBid := hmmW.2.1 _ hSW
    have htcSC : TypedCell prog.tags mC (.ptr dw.stBid 0) (.structTy "internal_state") :=
      ds_typedCell_congr hSC (ds_typedCell_mm hmS htcS)
    have hsAC := TypedCell.to_structAt_empty hok htcSC
    have hmtF : internalStateSchema.field? "matches" =
        some ⟨"matches", 5928, .typedef "uInt" (.int .u32), 4, 4⟩ := rfl
    have hR1 : ∀ fld, fld ≠ "matches" → readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mC (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
      ds_rf_frame hsAC hcs (StructSchema.field?_mem hmtF).1 hf hmm1
    have hRB : ∀ fld, fld ≠ "strstart" → fld ≠ "matches" → fld ≠ "insert" →
        readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
          readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld h1 h2 h3 => by
      have e1 : readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
          readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := by
        rcases hcl with ⟨_, _, _, hr⟩ | ⟨_, rfl⟩
        · exact hr fld h3
        · rfl
      rw [e1, hR1 fld h2, readField?_congr_block _ hSC, hfS fld h1]
    obtain ⟨insB, hinsB⟩ : ∃ insB, readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "insert" = some insB := by
      rcases hcl with ⟨_, _, hr, _⟩ | ⟨_, rfl⟩
      · exact ⟨_, hr⟩
      · exact ⟨_, hins1⟩
    have hssB : readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss - wsz) := by
      have e1 : readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "strstart" =
          readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "strstart" := by
        rcases hcl with ⟨_, _, _, hr⟩ | ⟨_, rfl⟩
        · unfold readNatField?; rw [hr _ (by decide)]
        · rfl
      rw [e1]; exact hss1
    have hNB : ∀ fld, fld ≠ "strstart" → fld ≠ "matches" → fld ≠ "insert" →
        readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
          readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld h1 h2 h3 => by
      unfold readNatField?; rw [hRB fld h1 h2 h3]
    have hwbB : mB.blocks dw.winBid = some wblk2 :=
      (hmmB.2.1 _ (fun e => hSW e.symm)).trans ((hmm1.2.1 _ (fun e => hSW e.symm)).trans hwbC)
    have htcSB : TypedCell prog.tags mB (.ptr dw.stBid 0) (.structTy "internal_state") :=
      ds_typedCell_mm hmmB (ds_typedCell_mm hmm1 htcSC)
    refine ds_bc_rest h userExt hsr hmc hu ((hRB _ (by decide) (by decide) (by decide)).trans hwin) hssB hinsB
      ((hNB _ (by decide) (by decide) (by decide)).trans hwz) ((hRB _ (by decide) (by decide) (by decide)).trans hstrm)
      ((readField?_congr_block _ (hothB sb hsb_st hsbW)).trans hni) hwbB (hmetaW.2.2.1.trans hwp)
      (by rw [hmetaW.1]; omega) ((hothB ib hibS hibW).trans hib) huio hiosz
      (readable_congr_block (hothB ib hibS hibW) hrd) hibW hsb_st hsbW hSW
      (ds_typedCell_congr (hothB sb hsb_st hsbW) htc) htcSB (fun mC2 m2 m3 d hp2 h1 h2 h3 h4 h5 h6 => ?_)
    exact hEnd s0 _ dw.stBid flush mb used r.length hr0 hs0 hent
      ⟨SymState.mk r [] m os, u, dw, sb, soff, ib, io, iblk, wsz, wsA, ss, ins, mtN, ss - wsz, insB, mB, mC2, m2, d,
        hpre, rfl, rfl, rfl, rfl, rfl, rfl, hinv, hstrm, hni, hib, huio, hiosz, hbytesI, hibO, hibsb, hwz, hwsA, hss,
        rins, (by unfold readNatField? at rmt ⊢; exact rmt), huw,
        Or.inl ⟨by omega, mS, mC, m1, hmS, hssS, hfS, hpost, hmt1, hins1, hss1, hcl⟩,
        hssB, hinsB, hp2, h1, h2, h3, h4, h5, h6⟩
  · -- no slide
    have hx := ds_ite_eq' hb
    refine ds_bc_rest h userExt hsr hmc hu hwin hss rins hwz hstrm hni hwb hwp (by omega) hib huio hiosz hrd hibW
      hsb_st hsbW hSW htc htcS (fun mC2 m2 m3 d hp2 h1 h2 h3 h4 h5 h6 => ?_)
    exact hEnd s0 _ dw.stBid flush mb used r.length hr0 hs0 hent
      ⟨SymState.mk r [] m os, u, dw, sb, soff, ib, io, iblk, wsz, wsA, ss, ins, mtN, ss, ins, m, mC2, m2, d,
        hpre, rfl, rfl, rfl, rfl, rfl, rfl, hinv, hstrm, hni, hib, huio, hiosz, hbytesI, hibO, hibsb, hwz, hwsA, hss,
        rins, (by unfold readNatField? at rmt ⊢; exact rmt), huw, Or.inr ⟨by omega, rfl⟩,
        hss, rins, hp2, h1, h2, h3, h4, h5, h6⟩

end Zlib.Proof
