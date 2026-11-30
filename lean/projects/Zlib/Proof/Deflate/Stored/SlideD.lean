import Zlib.Proof.Deflate.Stored.SlideC

/-!
# `deflate_stored` C1 slide end: `DsTailSlideBVC` from a pure obligation (`Zlib.Proof.DeflateStoredSlideD`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- State after `if (matches < 2) matches++; have += w_size; if (insert > strstart) insert = strstart;`,
recorded against the state `⟨r, [], m, os⟩` after the slide copy (`DsSl3`). -/
def DsSlB3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (n : Nat) (t : SymState) : Prop :=
  ∃ (r : RegEnv) (m : Mem) (os : OSState) (m1 m2 : Mem) (hv : BitVec IntKind.u32.bits) (wsz mtN iN ssN : Nat),
    DsSl3 prog gEnv m0 os0 s0 stBid flush n (SymState.mk r [] m os) ∧
    r.lookup "have" = some (.int .u32 hv, .int .u32) ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some wsz ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "matches" = some mtN ∧
    ((mtN < 2 ∧ MemMutRange m m1 stBid 5928 5932 ∧
      Sem.readVal prog.tags m1 stBid (Int64.ofNat 5928) (.int .u32) =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits mtN + BitVec.ofNat IntKind.u32.bits 1))) ∨
     (2 ≤ mtN ∧ m1 = m)) ∧
    readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "insert" = some iN ∧
    readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ssN ∧
    DsInsClamp prog.tags stBid iN ssN m1 m2 ∧
    t = SymState.mk (r.set "have" (.int .u32 (hv + BitVec.ofNat IntKind.u32.bits wsz)) (.int .u32)) [] m2 os

/-- Obligation (C1 slide end, a pure state implication): the block exit after the three statements gives
`DsC1B` (invariant after the slide: `ds_inv_setSl`, `ds_slidOnce_of_vpc`). -/
def DsTailSlideBEndOk (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 t : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (mb used : BitVec IntKind.u32.bits)
    (n : Nat),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsSlB3 prog gEnv m0 os0 s0 stBid flush n t → DsC1B prog gEnv m0 os0 s0 stBid flush (t.exitBlock n 0)

theorem dsTailSlideBVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hEnd : DsTailSlideBEndOk prog gEnv m0 os0) : DsTailSlideBVC h userExt := by
  intro K s0 s stBid flush mb used n hr0 hs0 hent h3
  obtain ⟨r, stk, m, os⟩ := s
  have h3' := h3
  obtain ⟨s2, winBid, wsz, ss, hS2, hreg, hstk, hos, hwin2, hws2, hss2, hpost⟩ := h3'
  simp only at hreg hstk hos
  subst hstk
  have hS2' := hS2
  obtain ⟨sp, hC1A, _, _, _, _, hreg2, hsr2, _, _, _, _, _, _, _, _, _, _, _, _, hfld2, hmut2, _⟩ := hS2'
  obtain ⟨rp, stkp, mp, osp⟩ := sp
  obtain ⟨hC, hv, _, _, hH, _⟩ := hC1A
  obtain ⟨_, _, _, dw, sb, soff, _, hstd, hinv, _, _, htc, hsbo⟩ := ds_tailC_facts hC
  simp only at hH hreg2 hfld2 hmut2
  subst hstd
  have hsr : r.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) := by rw [hreg]; exact hsr2
  have hHr : r.lookup "have" = some (.int .u32 hv, .int .u32) := by rw [hreg, hreg2]; exact hH
  obtain ⟨_, _, _, _, hwin0, _, _, _, _, _, _⟩ := ds_inv_win2 hinv
  have ew : winBid = dw.winBid := by
    have := hwin2.symm.trans ((hfld2 "window" (by decide) (by decide)).trans hwin0)
    simp only [Option.some.injEq, Val.ptr.injEq, and_true] at this; exact this
  subst ew
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hSW : dw.stBid ≠ dw.winBid := hnd.1.1
  have hsbS : sb ≠ dw.stBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  have hsbW : sb ≠ dw.winBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  have hpost' := hpost
  obtain ⟨bd, bs_, od, os_, nn, hargs_mc, _, _, _, hother, _⟩ := hpost'
  injection hargs_mc with e0 _; injection e0 with e_bd _
  subst e_bd
  have hmS : m.blocks dw.stBid = s2.mem.blocks dw.stBid := hother _ hSW
  have hmZ : m.blocks sb = mp.blocks sb := (hother _ hsbW).trans (hmut2.2.1 sb hsbS)
  have hRm : ∀ fld, fld ≠ "block_start" → fld ≠ "strstart" →
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mp (.ptr dw.stBid 0) "internal_state" fld := fun fld h1 h2 =>
    (readField?_congr_block _ hmS).trans (hfld2 fld h1 h2)
  have hwsm : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "w_size" = some wsz := by
    unfold readNatField? at hws2 ⊢; rw [readField?_congr_block _ hmS]; exact hws2
  have hssm : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss := by
    unfold readNatField? at hss2 ⊢; rw [readField?_congr_block _ hmS]; exact hss2
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, mtN, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, rmt, _⟩
  have hmtm : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "matches" = some mtN := by
    unfold readNatField? at rmt ⊢; rw [hRm _ (by decide) (by decide)]; exact rmt
  obtain ⟨iN, _, rins, _, _⟩ := ds_inv_ins hinv
  have hinsm : readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" "insert" = some iN := by
    unfold readNatField? at rins ⊢; rw [hRm _ (by decide) (by decide)]; exact rins
  obtain ⟨sblk0, hsb0, _, hrw0, hsz0, _⟩ := hinv.1.2.1
  obtain ⟨sblk, hsb2, hmeta, _⟩ := hmut2.2.2 sblk0 hsb0
  have hsbm : m.blocks dw.stBid = some sblk := hmS.trans hsb2
  have htcS0 := ds_structAt_typedCell (TreesCore.DeflateStateInvCore.to_structAt_empty h hinv.1)
  have htcSm : TypedCell prog.tags m (.ptr dw.stBid 0) (.structTy "internal_state") :=
    ds_typedCell_congr hmS (ds_typedCell_mm hmut2 htcS0)
  have hba := Zlib.Proof.TreesBuild.baseAddr_mod8_of_typedCell_internalState h hsbm htcSm
  have hperm : sblk.perm = .rw := hmeta.2.2.1.trans hrw0
  have hsz : 5968 ≤ sblk.size := by rw [hmeta.1]; exact hsz0
  have htcZm : TypedCell prog.tags m (.ptr sb soff) (.structTy "z_stream_s") := ds_typedCell_congr hmZ htc
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨hmt32, hmt_rf⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hmtm
  have hmT := ds_toNat_ofNat32 mtN hmt32
  rw [vcStmtListGen_cons_mk]
  unfold dsSlMt
  rw [vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_)
    (dsEval_bin (op := .lt) (prog := prog) (cfg := zlibPointerConfig)
      (contracts := (dsSpecs h userExt).toContracts) (baseEnv := gEnv)
      (dsEval_arrow_mk hok hsr (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hmt_rf)
      (dsEval_lit (n := 2)) rfl rfl trivial (ds_v_lt_lit _))
  subst hs hmv hmh hv' ht
  unfold vcBranch vcTruthy
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have hx := ds_ite_ne' hb
    rw [hmT] at hx
    have hrdmt : Sem.readVal prog.tags m dw.stBid (Int64.ofNat 5928) (.int .u32) =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits mtN)) := by
      have e := hmt_rf
      unfold readField? at e
      simp only [ds_fl_state' h (fld := "matches") (fd := ⟨"matches", 5928, .typedef "uInt" (.int .u32), 4, 4⟩) rfl, bind,
        Option.bind, ds_i64_zero_add] at e
      simpa [Sem.readVal, CTy.unqual] using e
    rw [vcStmtGen_expr_mk]
    refine ds_stField_postInc_u32 (fld := "matches") (off := 5928) (oldV := BitVec.ofNat IntKind.u32.bits mtN) hsr
      (ds_fl_state h (fd := ⟨"matches", 5928, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
      hsbm hperm hsz hba hrdmt (fun m1 hbm hrd1 => ?_)
    dsimp only
    have hmm1 : MemMutRange m m1 dw.stBid 5928 5932 := ⟨hbm.nextLe, hbm.otherEq, fun blk hb => by
      obtain ⟨s1, h1, h2, h3⟩ := hbm.blkRel blk hb
      exact ⟨s1, h1, h2, fun i hi => h3 i (by omega)⟩⟩
    have hrf1 : ∀ fld off, internalStateSchema.field? fld = some ⟨fld, off, .typedef "uInt" (.int .u32), 4, 4⟩ →
        off + 4 ≤ 5968 → (off + 4 ≤ 5928 ∨ 5932 ≤ off) →
        readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
          readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld off hf ho hd => by
      unfold readNatField?
      rw [ds_rf_mm32 h hf hmm1 hsbm (by omega) (by omega)]
    have hws1 := (hrf1 "w_size" 80 rfl (by decide) (by decide)).trans hwsm
    have hins1 := (hrf1 "insert" 5932 rfl (by decide) (by decide)).trans hinsm
    have hss1 := (hrf1 "strstart" 172 rfl (by decide) (by decide)).trans hssm
    refine ds_slB_rest h userExt hsr hHr hws1 hins1 hss1 hsbS
      (ds_typedCell_congr (hmm1.2.1 sb hsbS) htcZm) (ds_typedCell_mm hmm1 htcSm) (fun m2 hcl => ?_)
    exact hEnd s0 _ dw.stBid flush mb used n hr0 hs0 hent
      ⟨r, m, os, m1, m2, hv, wsz, mtN, iN, ss, h3, hHr, hwsm, hmtm, Or.inl ⟨hx, hmm1, hrd1⟩, hins1, hss1, hcl, rfl⟩
  · have hx := ds_ite_eq' hb
    rw [hmT] at hx
    refine ds_slB_rest h userExt hsr hHr hwsm hinsm hssm hsbS htcZm htcSm (fun m2 hcl => ?_)
    exact hEnd s0 _ dw.stBid flush mb used n hr0 hs0 hent
      ⟨r, m, os, m, m2, hv, wsz, mtN, iN, ss, h3, hHr, hwsm, hmtm, Or.inr ⟨by omega, rfl⟩, hinsm, hssm, hcl, rfl⟩

end Zlib.Proof
