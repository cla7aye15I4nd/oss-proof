import Zlib.Proof.Deflate.Stored.A1bcW
import Zlib.Proof.Deflate.Stored.A1bcT

/-!
# `deflate_stored` A1 sub-segments b and c: the state after the copy (`Zlib.Proof.DeflateStoredA1bcY`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_bc_arith (ss0 wsz ws u ssB insB ins0 dN : Nat) (hws : ws = 2 * wsz) (hw32 : wsz ≤ 32768) (huw : u < wsz)
    (hd : dN ≤ u) (hcase : (ssB = ss0 ∧ insB = ins0 ∧ ss0 + u < ws) ∨
      (ssB = ss0 - wsz ∧ insB ≤ ssB ∧ wsz ≤ ss0 ∧ ss0 ≤ ws))
    (hins : ins0 ≤ ss0) :
    (ssB + u) % 2 ^ 32 = ssB + u ∧ (insB + dN) % 2 ^ 32 = insB + dN ∧ insB + dN ≤ ssB + u ∧
    ssB + u ≤ 2 * wsz ∧ ssB ≤ ss0 ∧ insB ≤ ssB ∧ ssB + u ≤ ws := by
  rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
  · subst h1 h2
    refine ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), by omega, by omega, by omega, by omega, by omega⟩
  · subst h1
    refine ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), by omega, by omega, by omega, by omega, by omega⟩

theorem dsTailA1bcEndOk_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DsTailA1bcEndOk prog gEnv m0 os0 := by
  intro s0 t stBid flush mb used n hr0 hs0 hent hB
  obtain ⟨r, stk, m3, os⟩ := t
  obtain ⟨sp, u, dw, sb, soff, ib, io, iblk, wsz, ws, ss0, ins0, mtN, ssB, insB, mB, mC, m2, d, hpre, hspstk,
    hsplen, hreg, hstk, hos, hstd, hinv, hstrm, hni, hib, huio, hiosz, hbytesI, hibO, hibsb, hwz, hwsA, hss, hins,
    hmt, huw, hsl, hssB, hinsB, hpost, hmut2, hmut3, hss3, hd, hins3, hf3⟩ := hB
  obtain ⟨rp, stkp, mp, osp⟩ := sp
  simp only at hreg hstk hos hspstk hsplen hinv hstrm hni hib hwz hwsA hss hins hmt hsl hpost hpre hmut3 hss3
  simp only at hins3 hf3 hbytesI
  subst hreg hstk hstd hspstk hos
  obtain ⟨hm, hu, hu0⟩ := hpre
  have hbkss := ds_m1_bkss h hr0 hent hm hu hu0
  have hm' := hm
  obtain ⟨s2, ⟨⟨hos2, _, hreg2, hloc2, _⟩, l, stB, fl, mb', hl, hl01, hs0s, hs0f, hs0m, hL, hlastF, hstrict, hbrk⟩,
    hm3, hos3, _, _, hregs3, _⟩ := hm'
  obtain ⟨_, hsr, hT⟩ := ds_m1_facts hr0 hs0 hm
  simp only at hm3 hos3 hregs3 hsr hT
  subst hm3 hos3
  have e1 : s0.regs.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) := by rw [hr0]; rfl
  have e2 : s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) := by rw [hr0]; rfl
  have hq := hs0s.symm.trans e1
  have hq2 := hs0f.symm.trans e2
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at hq
  simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at hq2
  subst hq hq2
  have hR3 : ∀ x, x ∉ dsLoopLocals → x ≠ "used" → r.lookup x = (dsRegs0 dw.stBid fl mb used).lookup x :=
    fun x h1 h2 => (hregs3 x h2).trans ((hreg2 x h1).trans (by rw [hr0]))
  obtain ⟨_, dwL, sbL, soffL, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstdL, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htcL, hinvL, hx, hpo, hpend, _, _, rni, rai, rno, rao, _, _, _, _, _, _, _, _, hfz, _, hemit, _, _, _, _, _,
    _, hsboL, _⟩ := hL
  have edw : dwL = dw := ds_dw_unique hinvL.1 hinv.1 hstdL.symm
  subst dwL
  have hstrm0 := hinv.1.2.2.2.2.2.2.2.1
  have esb := Option.some.inj (hinvL.1.2.2.2.2.2.2.2.1.symm.trans hstrm0)
  simp only [Val.ptr.injEq] at esb
  obtain ⟨e3, e4⟩ := esb
  subst sbL soffL
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsbS : sb ≠ dw.stBid := fun e => hsboL (by simp [e, DeflateWitness.ownedList])
  have hsbW : sb ≠ dw.winBid := fun e => hsboL (by simp [e, DeflateWitness.ownedList])
  have hibS : ib ≠ dw.stBid := fun e => hibO (by simp [e, DeflateWitness.ownedList])
  have hibW : ib ≠ dw.winBid := fun e => hibO (by simp [e, DeflateWitness.ownedList])
  have hWS : dw.winBid ≠ dw.stBid := fun e => hnd.1.1 e.symm
  have hSW : dw.stBid ≠ dw.winBid := hnd.1.1
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  -- old facts
  obtain ⟨wszI, wsI, ssI, look, bsI, hwzI, hwsI, hssI, hbsI, e_ws, hw32k, hsslook, _, _⟩ := ds_inv_win hinv
  have q1 := Option.some.inj (hwzI.symm.trans hwz)
  have q2 := Option.some.inj (hwsI.symm.trans hwsA)
  have q3 := Option.some.inj (hssI.symm.trans hss)
  subst wszI wsI ssI
  obtain ⟨wsW, hw, wblk, hwsW, hwin0, hwb, hwbsz, rhw, hhwws, hsshw, hbytes0⟩ := ds_inv_win2 hinv
  have q4 := Option.some.inj (hwsW.symm.trans hwsA)
  subst wsW
  have hssh := hsshw ss0 hss
  obtain ⟨insI, ssJ, rinsI, rssJ, hinsle0⟩ := ds_inv_ins hinv
  have q5 := Option.some.inj (rssJ.symm.trans hss)
  have q6 := Option.some.inj (rinsI.symm.trans hins)
  subst ssJ insI
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    _, ⟨wb0, hwb0, _, hwp, _, _⟩, _⟩
  have ewb : wb0 = wblk := Option.some.inj (hwb0.symm.trans hwb)
  subst wb0
  have hst0 := hinv.1.2.1
  have htcS0 := ds_structAt_typedCell (TreesCore.DeflateStateInvCore.to_structAt_empty h hinv.1)
  have hszlt := wblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hmtF : internalStateSchema.field? "matches" =
      some ⟨"matches", 5928, .typedef "uInt" (.int .u32), 4, 4⟩ := rfl
  -- level / last_flush
  obtain ⟨_, sP2, fl2, hargs2, hlvl⟩ := hpreE.1
  have esp : sP2 = .ptr dw.stBid 0 := ((List.cons.inj hargs2).1).symm
  subst esp
  have hlvlm : readIntField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "level" = some 0 := by
    have : readIntField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "level" =
        readIntField? prog.tags s0.mem (.ptr dw.stBid 0) "internal_state" "level" := by
      unfold readIntField?; rw [hfz "level" (by decide)]
    rw [this]; exact hlvl
  have hlf : ∃ lf, readIntField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧
      lf ≠ -2 := by
    obtain ⟨lf, hlf0, hne⟩ := (ds_extra_of_pre hpreE.1).1
    refine ⟨lf, ?_, hne⟩
    unfold readIntField? at hlf0 ⊢; rw [hfz "last_flush" (by decide)]; exact hlf0
  -- the (possible) slide: common facts at `mB`
  obtain ⟨mtB, wblkB, hmtB, hwbB, hmetaB, hbytesB, hothB, hRB, hstB, htcSB, hrvB, hcaseB, hTgen⟩ :
      ∃ (mtB : Nat) (wblkB : Block),
      readNatField? prog.tags mB (.ptr dw.stBid 0) "internal_state" "matches" = some mtB ∧
      mB.blocks dw.winBid = some wblkB ∧ BlockMetaEq wblk wblkB ∧
      (∀ j < hw, ∃ x : UInt8, wblkB.bytes j = .byte x) ∧
      (∀ x, x ≠ dw.stBid → x ≠ dw.winBid → mB.blocks x = s2.mem.blocks x) ∧
      (∀ fld, fld ∉ (["strstart", "insert", "matches"] : List String) →
        readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
          readField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" fld) ∧
      HeapRwBlock mB dw.stBid 5968 8 ∧ TypedCell prog.tags mB (.ptr dw.stBid 0) (.structTy "internal_state") ∧
      (∀ (off : Nat), 212 ≤ off → off < 5968 → ∀ (ty : CTy), off + sizeofTy prog.tags ty ≤ 5888 →
        Sem.readVal prog.tags mB dw.stBid (Int64.ofNat off) ty =
          Sem.readVal prog.tags s2.mem dw.stBid (Int64.ofNat off) ty) ∧
      ((ssB = ss0 ∧ insB = ins0 ∧ ss0 + u.toNat < ws ∧ mtB = mtN) ∨
        (ssB = ss0 - wsz ∧ insB ≤ ins0 ∧ insB ≤ ssB ∧ wsz ≤ ss0 ∧ ss0 ≤ ws ∧ mtB ≠ 0 ∧ (mtB = 1 → mtN = 0))) ∧
      (∀ mW m4 lo hi, MemMutRange mB mW dw.winBid lo hi → MemMutRange mW m4 dw.stBid 0 5968 →
        (∀ (dw' : DeflateWitness) sb' soff', dw.stBid = dw'.stBid →
          DeflateStateInv prog.tags gEnv s2.mem (.ptr sb' soff') dw' →
          DeflateStateInv prog.tags gEnv m4 (.ptr sb' soff') dw') →
        (∀ fld, fld ∈ dsTailFixed → readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" fld =
          readField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" fld) →
        DsTailSt prog gEnv m0 os0 s0.mem m4 s2.os dw.stBid fl) := by
    rcases hsl with ⟨hge, mS, mCs, m1, hmS, hssS, hfS, hpostS, hmt1, hins1, hss1, hcl⟩ | ⟨hlt, rfl⟩
    · have hwbS : mS.blocks dw.winBid = some wblk := (hmS.2.1 _ hWS).trans hwb
      obtain ⟨_, hmmW, wblk2, hwbC, hmetaW, hbytesW⟩ := ds_slide_mc (hw := hw) hpostS hwbS (by omega)
        (fun j hj => hbytes0 (wsz + j) (by omega)) hbytes0
      have hmm1 : MemMutRange mCs m1 dw.stBid 5928 5932 := by
        rcases hmt1 with ⟨_, hmm, _⟩ | ⟨_, rfl⟩
        · exact hmm
        · exact MemMutRange.refl _ _ _ _
      have hmmB : MemMutRange m1 mB dw.stBid 5932 5936 := by
        rcases hcl with ⟨_, hmm, _, _⟩ | ⟨_, rfl⟩
        · exact hmm
        · exact MemMutRange.refl _ _ _ _
      have hSC : mCs.blocks dw.stBid = mS.blocks dw.stBid := hmmW.2.1 _ hSW
      have htcSC : TypedCell prog.tags mCs (.ptr dw.stBid 0) (.structTy "internal_state") :=
        ds_typedCell_congr hSC (ds_typedCell_mm hmS htcS0)
      have hsAC := TypedCell.to_structAt_empty hok htcSC
      have hR1 : ∀ fld, fld ≠ "matches" → readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
          readField? prog.tags mCs (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
        ds_rf_frame hsAC hcs (StructSchema.field?_mem hmtF).1 hf hmm1
      have hRBi : ∀ fld, fld ≠ "insert" → readField? prog.tags mB (.ptr dw.stBid 0) "internal_state" fld =
          readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
        rcases hcl with ⟨_, _, _, hr⟩ | ⟨_, rfl⟩
        · exact hr fld hf
        · rfl
      have hmtCs : readNatField? prog.tags mCs (.ptr dw.stBid 0) "internal_state" "matches" = some mtN := by
        unfold readNatField? at hmt ⊢; rw [readField?_congr_block _ hSC, hfS _ (by decide)]; exact hmt
      obtain ⟨mt1, hmt1r, hmt1ne, hmt10⟩ : ∃ mt1, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state"
          "matches" = some mt1 ∧ mt1 ≠ 0 ∧ (mt1 = 1 → mtN = 0) := by
        rcases hmt1 with ⟨hlt2, _, hrd1⟩ | ⟨hge2, rfl⟩
        · refine ⟨mtN + 1, ?_, by omega, fun h1 => by omega⟩
          unfold readNatField? readField?
          simp only [ds_fl_state' h hmtF, bind, Option.bind, ds_i64_zero_add]
          have e : Sem.readVal prog.tags m1 dw.stBid (Int64.ofNat 5928) (.typedef "uInt" (.int .u32)) =
              some (.int .u32 (BitVec.ofNat IntKind.u32.bits mtN + BitVec.ofNat IntKind.u32.bits 1)) := by
            simpa [Sem.readVal, CTy.unqual] using hrd1
          rw [e]
          simp only [show (!IntKind.u32.signed) = true from rfl, ↓reduceIte]
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          simp only [IntKind.bits]
          congr 1; omega
        · exact ⟨mtN, hmtCs, by omega, fun h1 => by omega⟩
      have hst1 := ds_heapRw_mm hmm1 (ds_heapRw_eq hSC (ds_heapRw_mm hmS hst0))
      have hstC := ds_heapRw_eq hSC (ds_heapRw_mm hmS hst0)
      have hssBv : ssB = ss0 - wsz := by
        have := hssB; unfold readNatField? at this hss1; rw [hRBi _ (by decide)] at this
        exact Option.some.inj (this.symm.trans hss1)
      have hinsBv : insB ≤ ins0 ∧ insB ≤ ss0 - wsz := by
        rcases hcl with ⟨hlt2, _, hr, _⟩ | ⟨hle2, rfl⟩
        · have := Option.some.inj (hinsB.symm.trans hr); omega
        · have := Option.some.inj (hinsB.symm.trans hins1); omega
      refine ⟨mt1, wblk2, by unfold readNatField? at hmt1r ⊢; rw [hRBi _ (by decide)]; exact hmt1r,
        (hmmB.2.1 _ hWS).trans ((hmm1.2.1 _ hWS).trans hwbC), hmetaW, hbytesW,
        fun x h1 h2 => (hmmB.2.1 x h1).trans ((hmm1.2.1 x h1).trans ((hmmW.2.1 x h2).trans (hmS.2.1 x h1))),
        fun fld hf => (hRBi fld (fun e => hf (by simp [e]))).trans ((hR1 fld (fun e => hf (by simp [e]))).trans
          ((readField?_congr_block _ hSC).trans (hfS fld (fun e => hf (by simp [e]))))),
        ds_heapRw_mm hmmB hst1, ds_typedCell_mm hmmB (ds_typedCell_mm hmm1 htcSC),
        fun off h1 _ ty hsz => (ds_readVal_mm hmmB hst1 (by omega) (Or.inr (by omega))).trans
          ((ds_readVal_mm hmm1 hstC (by omega) (Or.inr (by omega))).trans
          ((ds_readVal_blk hSC).trans (ds_readVal_mm hmS hst0 (by omega) (Or.inl (by omega))))),
        Or.inr ⟨hssBv, hinsBv.1, by omega, by omega, by omega, hmt1ne, hmt10⟩,
        fun mW m4 lo hi hmW hm4 hinv' hfix => ds_tailSt_five hT hwin0 hmS hmmW
          ((ds_memMut_widen hmm1 (Nat.le_refl _) (by decide)).trans (ds_memMut_widen hmmB (by decide) (Nat.le_refl _)))
          hmW hm4 hinv' hfix⟩
    · refine ⟨mtN, wblk, hmt, hwb, BlockMetaEq.refl _, hbytes0, fun _ _ _ => rfl, fun _ _ => rfl, hst0, htcS0,
        fun _ _ _ _ _ => rfl, Or.inl ⟨Option.some.inj (hssB.symm.trans hss), Option.some.inj (hinsB.symm.trans hins),
          by omega, rfl⟩,
        fun mW m4 lo hi hmW hm4 hinv' hfix => ds_tailSt_three hT hwin0 (MemMutRange.refl _ dw.stBid 0 0) hmW hm4
          hinv' hfix⟩
  -- the copy
  have hszB : ssB + u.toNat ≤ wblkB.size := by
    rw [hmetaB.1]; rcases hcaseB with ⟨e, _, h3, _⟩ | ⟨e, _, _, h4, h5, _⟩ <;> subst e <;> omega
  have hibB : mB.blocks ib = some iblk := (hothB ib hibS hibW).trans hib
  obtain ⟨_, hmmC, wblkC, hwbC, hmetaC, hrdC, hbytesC⟩ := ds_cp_mc hpost hwbB hszB hibB huio hiosz hbytesI hbytesB
  have hSC : mC.blocks dw.stBid = mB.blocks dw.stBid := hmmC.2.1 _ hSW
  have hdle : d.toNat ≤ u.toNat := by rw [hd]; exact Nat.min_le_left _ _
  obtain ⟨A1, A2, A3, A4, A5, A6, A7⟩ := ds_bc_arith ss0 wsz ws u.toNat ssB insB ins0 d.toNat e_ws hw32k huw hdle
    (by rcases hcaseB with ⟨e1, e2, e3, _⟩ | ⟨e1, _, e3, e4, e5, _⟩
        · exact Or.inl ⟨e1, e2, e3⟩
        · exact Or.inr ⟨e1, e3, e4, e5⟩) hinsle0
  rw [A1] at hss3
  rw [A2] at hins3
  have h53 : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      fld ∉ (["strstart", "insert", "matches"] : List String) := by
    intro fld hf hm
    apply hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with h | h | h <;> simp [h]
  have hR3m : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (hf3 fld (fun e => hf (by simp [e])) (fun e => hf (by simp [e]))).trans
      ((readField?_congr_block _ hSC).trans (hRB fld (h53 fld hf)))
  have hmt3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "matches" = some mtB := by
    unfold readNatField? at hmtB ⊢; rw [hf3 _ (by decide) (by decide), readField?_congr_block _ hSC]; exact hmtB
  have hst2 := ds_heapRw_mm hmut2 (ds_heapRw_eq hSC hstB)
  have hst3 := ds_heapRw_mm hmut3 hst2
  have htcS3 : TypedCell prog.tags m3 (.ptr dw.stBid 0) (.structTy "internal_state") :=
    ds_typedCell_mm hmut3 (ds_typedCell_mm hmut2 (ds_typedCell_congr hSC htcSB))
  have h3sb : m3.blocks sb = s2.mem.blocks sb :=
    (hmut3.2.1 sb hsbS).trans ((hmut2.2.1 sb hsbS).trans ((hmmC.2.1 sb hsbW).trans (hothB sb hsbS hsbW)))
  rw [SymState.exitBlock_self_ds (SymState.mk r [] m3 s2.os) (S := 0) hsplen rfl]
  refine ⟨rfl, hsplen, hsr, ⟨_, hss3⟩, ⟨sb, soff, hsbS, ds_typedCell_congr h3sb htcL⟩, htcS3, fun m5 hbsS => ?_⟩
  obtain ⟨ssX, hssX, mut5, hbs5, hf5⟩ := hbsS
  have essX := Option.some.inj (hssX.symm.trans hss3)
  subst essX
  have hR5 : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (hf5 fld (fun e => hf (by simp [e]))).trans (hR3m fld hf)
  have rhw3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "high_water" = some hw := by
    unfold readNatField? at rhw ⊢
    rw [hf3 _ (by decide) (by decide), readField?_congr_block _ hSC, hRB _ (by decide)]; exact rhw
  have rhw5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "high_water" = some hw := by
    unfold readNatField? at rhw3 ⊢; rw [hf5 _ (by decide)]; exact rhw3
  have hss5 : readNatField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ssB + u.toNat) := by
    unfold readNatField? at hss3 ⊢; rw [hf5 _ (by decide)]; exact hss3
  have h5sb : m5.blocks sb = s2.mem.blocks sb := (mut5.2.1 sb hsbS).trans h3sb
  refine ⟨rfl, hsr, ⟨hw, _, rhw5, hss5⟩, ⟨sb, soff, hsbS, ds_typedCell_congr h5sb htcL⟩,
    ds_typedCell_mm mut5 htcS3, fun mF hstep => ?_⟩
  obtain ⟨mutF, hhwF, hfF⟩ := ds_hwstep_norm rhw5 hss5 hstep
  have hRF : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readField? prog.tags mF (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (hfF fld (fun e => hf (by simp [e]))).trans (hR5 fld hf)
  have hNFb : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readNatField? prog.tags mF (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hRF fld hf]
  have hssF : readNatField? prog.tags mF (.ptr dw.stBid 0) "internal_state" "strstart" = some (ssB + u.toNat) := by
    unfold readNatField? at hss5 ⊢; rw [hfF _ (by decide)]; exact hss5
  have hinsF : readNatField? prog.tags mF (.ptr dw.stBid 0) "internal_state" "insert" = some (insB + d.toNat) := by
    unfold readNatField? at hins3 ⊢; rw [hfF _ (by decide), hf5 _ (by decide)]; exact hins3
  have hmtFF : readNatField? prog.tags mF (.ptr dw.stBid 0) "internal_state" "matches" = some mtB := by
    unfold readNatField? at hmt3 ⊢; rw [hfF _ (by decide), hf5 _ (by decide)]; exact hmt3
  have hbsF : readIntField? prog.tags mF (.ptr dw.stBid 0) "internal_state" "block_start" =
      some ((ssB + u.toNat : Nat) : Int) := by
    unfold readIntField? at hbs5 ⊢; rw [hfF _ (by decide)]; exact hbs5
  have hFsb : mF.blocks sb = s2.mem.blocks sb := (mutF.2.1 sb hsbS).trans h5sb
  have hothF : ∀ x, x ≠ dw.stBid → x ≠ dw.winBid → mF.blocks x = s2.mem.blocks x := fun x h1 h2 =>
    (mutF.2.1 x h1).trans ((mut5.2.1 x h1).trans ((hmut3.2.1 x h1).trans ((hmut2.2.1 x h1).trans
      ((hmmC.2.1 x h2).trans (hothB x h1 h2)))))
  have hwbF : mF.blocks dw.winBid = some wblkC :=
    (mutF.2.1 _ hWS).trans ((mut5.2.1 _ hWS).trans ((hmut3.2.1 _ hWS).trans ((hmut2.2.1 _ hWS).trans hwbC)))
  have hstC := ds_heapRw_eq hSC hstB
  have hst5 := ds_heapRw_mm mut5 hst3
  have hstF := ds_heapRw_mm mutF hst5
  have hmetaT : BlockMetaEq wblk wblkC := ⟨hmetaC.1.trans hmetaB.1, hmetaC.2.1.trans hmetaB.2.1,
    hmetaC.2.2.1.trans hmetaB.2.2.1, hmetaC.2.2.2.1.trans hmetaB.2.2.2.1, hmetaC.2.2.2.2.trans hmetaB.2.2.2.2⟩
  have hinvC := hinv
  rcases hinvC with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchain, _⟩, _, hstrictH, _⟩
  have hHd : mF.blocks dw.headBid = s2.mem.blocks dw.headBid :=
    hothF _ (fun e => hnd.1.2.2.1 e.symm) (fun e => hnd.2.1.2.1 e.symm)
  have hPv : mF.blocks dw.prevBid = s2.mem.blocks dw.prevBid :=
    hothF _ (fun e => hnd.1.2.1 e.symm) (fun e => hnd.2.1.1 e.symm)
  have hinvF : DeflateStateInv prog.tags gEnv mF (.ptr sb soff) dw := by
    refine ds_gen_inv hinv hsboL hothF hstF (fun blk hb => ?_) hwbF hRF
      (fun off h1 _ ty hsz =>
        (ds_readVal_mm mutF hst5 (by omega) (Or.inr (by omega))).trans
        ((ds_readVal_mm mut5 hst3 (by omega) (Or.inl (by omega))).trans
        ((ds_readVal_mm hmut3 hst2 (by omega) (Or.inr (by omega))).trans
        ((ds_readVal_mm hmut2 hstC (by omega) (Or.inl (by omega))).trans
        ((ds_readVal_blk hSC).trans (hrvB off h1 (by omega) ty hsz))))))
      hssF hinsF hhwF hmtFF ?_ ?_ hbsF A3 (by omega) (Nat.le_max_right _ _) (by omega) (by omega)
      (fun w hw' => by
        have := Option.some.inj (hw'.symm.trans hwz); subst this
        exact ⟨A4, Nat.max_le.mpr ⟨by rw [← e_ws]; exact hhwws, A4⟩⟩)
      (ds_bc_bytes hwbB hwbC hmmC hrdC hbytesB (by omega) (by omega)) hlvlm hlf
    · rw [hwb] at hb; cases hb
      exact ⟨wblkC, hwbF, hmetaT⟩
    · intro hs ws' fh fw
      have fh0 : readNatField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs := by
        rw [← hNFb _ (by decide)]; exact fh
      have fw0 : readNatField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "w_size" = some ws' := by
        rw [← hNFb _ (by decide)]; exact fw
      have ew' := Option.some.inj (fw0.symm.trans hwz)
      subst ew'
      refine ⟨fun h0 => ?_, fun h1 => ?_⟩
      · rcases hcaseB with ⟨e1, e2, _, e4⟩ | ⟨_, _, _, _, _, hne, _⟩
        · subst e1 e2
          rw [h0] at e4
          subst e4
          have hvpc := (hchain 0 0 ws' hs ssB insB hlvlm hmt fw0 fh0 hss hins).1 (Or.inr rfl)
          have hstr := (hstrictH.1 0 0 hs ws' ssB insB hlvlm hmt fh0 fw0 hss hins).1 (Or.inr rfl)
          refine ⟨ValidPrevChain.congr_blocks hHd hPv (ds_vpc_mono hvpc (Nat.le_add_right _ _)), fun i hi => ?_⟩
          obtain ⟨x, hrx, hx2⟩ := hstr i hi
          exact ⟨x, by rw [readVal_eq_of_blocks_eq _ hHd]; exact hrx, by omega⟩
        · exact absurd h0 hne
      · rcases hcaseB with ⟨e1, e2, _, e4⟩ | ⟨e1, e2, _, e5, _, _, h10⟩
        · subst e1 e2
          rw [h1] at e4
          subst e4
          have hsov0 := (hchain 0 1 ws' hs ssB insB hlvlm hmt fw0 fh0 hss hins).2 ⟨rfl, rfl⟩
          exact SlidOnceValid.congr_blocks hHd hPv (ds_sov_mono hsov0 (Nat.le_add_right _ _) (by omega))
        · have hm0 := h10 h1
          subst hm0
          have hvpc := (hchain 0 0 ws' hs ss0 ins0 hlvlm hmt fw0 fh0 hss hins).1 (Or.inr rfl)
          have hstr := (hstrictH.1 0 0 hs ws' ss0 ins0 hlvlm hmt fh0 fw0 hss hins).1 (Or.inr rfl)
          have hstr' : ∀ i < hs, ∃ x : BitVec 16,
              Sem.readVal prog.tags s2.mem dw.headBid (Int64.ofNat (2 * i)) (.int .u16) = some (.int .u16 x) ∧
              (x.toNat = 0 ∨ x.toNat + (insB + d.toNat) < ss0 + u.toNat) := fun i hi => by
            obtain ⟨x, hrx, hx2⟩ := hstr i hi
            exact ⟨x, hrx, by omega⟩
          have hso := ds_slidOnce_of_vpc (ds_vpc_mono hvpc (Nat.le_add_right ss0 u.toNat)) hstr' (by omega) (Nat.le_refl _)
          rw [show ssB + u.toNat = ss0 + u.toNat - ws' by omega]
          exact SlidOnceValid.congr_blocks hHd hPv hso
    · have eLv : readIntField? prog.tags mF (.ptr dw.stBid 0) "internal_state" "level" =
          readIntField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "level" := by
        unfold readIntField?; rw [hRF _ (by decide)]
      refine ds_hz_gen eLv (hNFb _ (by decide)) (hNFb _ (by decide)) (hNFb _ (by decide)) hlvlm hwz hss hssF hmt
        hmtFF ?_ hHd hstrictH.2
      rcases hcaseB with ⟨e1, _, _, e4⟩ | ⟨e1, _, _, e5, _, hne, h10⟩
      · exact Or.inl ⟨e4, by omega⟩
      · exact Or.inr ⟨hne, h10, e5, by omega⟩
  -- the tail state
  have hmutAll : MemMutRange mC mF dw.stBid 0 5968 :=
    ((ds_memMut_widen hmut2 (Nat.zero_le _) (by decide)).trans (ds_memMut_widen hmut3 (Nat.zero_le _) (by decide))).trans
      ((ds_memMut_widen mut5 (Nat.zero_le _) (by decide)).trans (ds_memMut_widen mutF (Nat.zero_le _) (by decide)))
  have hTF := hTgen mC mF _ _ hmmC hmutAll
    (fun dw' sb' soff' e hinvm => by
      have ed := ds_dw_unique hinvm.1 hinv.1 e.symm
      subst dw'
      have es := Option.some.inj (hinvm.1.2.2.2.2.2.2.2.1.symm.trans hstrm0)
      simp only [Val.ptr.injEq] at es
      obtain ⟨e1, e2⟩ := es
      subst sb' soff'
      exact hinvF)
    (fun fld hf => hRF fld (by
      simp only [dsTailFixed, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  -- remaining `DsTailB` components
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, biValid, _, _,
      _, _, r3, _, _, _, _, _, _, _, _, _, r13, _, _, _, _, _, _, _, k7, _⟩
  obtain ⟨_, hsym, bvN, hbvN, hbv8⟩ := hx
  have ebv := Option.some.inj (hbvN.symm.trans (readNatField?_of_readIntField?_nonneg r13 k7))
  have hNF : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readNatField? prog.tags mF (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hRF fld hf]
  have hIF : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readIntField? prog.tags mF (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?; rw [hRF fld hf]
  have hzN : ∀ fld, readNatField? prog.tags mF (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags s2.mem (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hFsb
  refine ⟨rfl, hos2, hsr, (hR3 "flush" (by simp [dsLoopLocals]) (by decide)).trans rfl,
    (hR3 "finish_done" (by simp [dsLoopLocals]) (by decide)).trans rfl,
    (hR3 "block_done" (by simp [dsLoopLocals]) (by decide)).trans rfl,
    ⟨l, (hregs3 "last" (by decide)).trans hl, hl01, fun h1 => ?_⟩, hTF,
    by rw [hNF _ (by decide)]; exact hpend, by rw [hNF _ (by decide)]; exact hsym,
    ⟨dw.pbufBid, (hRF _ (by decide)).trans r3, (hRF _ (by decide)).trans hpo⟩, ?_,
    ⟨biValid, by rw [hIF _ (by decide)]; exact r13, by omega⟩, fun x hx => ?_,
    (hR3 "finish_started" (by simp [dsLoopLocals]) (by decide)).trans rfl,
    (hR3 "need_more" (by simp [dsLoopLocals]) (by decide)).trans rfl, fun x hx => ?_,
    ⟨_, hbsF, by omega⟩, ?_, ?_⟩
  · obtain ⟨hf4', sbX, soffX, hstrmX, haiX, _⟩ := hlastF h1
    have es := hstrmX.symm.trans hstrm0
    simp only [Option.some.injEq, Val.ptr.injEq] at es
    obtain ⟨e1, e2⟩ := es
    subst sbX soffX
    refine ⟨hf4', sb, soff, (hRF _ (by decide)).trans hstrm0, by rw [hzN]; exact haiX, fun bks ss2 f1 f2 => ?_⟩
    have := Option.some.inj (f1.symm.trans hbsF)
    have := Option.some.inj (f2.symm.trans hssF)
    subst bks ss2; rfl
  · intro l' dw' sb' soff' aInE' aOE' aOut' hl' hl0 hst' f1 f2 f3 f4 hlt
    have el : l' = l := by
      have := hl'.symm.trans ((hregs3 "last" (by decide)).trans hl)
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at this
      exact this
    subst el
    have es := f1.symm.trans hstrmE
    simp only [Option.some.injEq, Val.ptr.injEq] at es
    obtain ⟨e6, e7⟩ := es
    subst e6 e7
    rw [hzN] at f4
    have := hstrict hl0 dw' sb' soff' aInE' aOE' aIn aOut' hst'.symm f1 f2 f3 rai f4 hlt
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · obtain ⟨v, hv⟩ := hloc2 "have" (by simp)
      exact ⟨v, (hregs3 _ (by decide)).trans hv⟩
    · exact ⟨_, (hR3 "min_block" (by simp [dsLoopLocals]) (by decide)).trans rfl⟩
    · obtain ⟨v, hv⟩ := hloc2 "left" (by simp)
      exact ⟨v, (hregs3 _ (by decide)).trans hv⟩
    · obtain ⟨v, hv⟩ := hloc2 "len" (by simp)
      exact ⟨v, (hregs3 _ (by decide)).trans hv⟩
  · have hx' := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx'
    obtain ⟨n1, n2, n3, n4, n5, n6, _, _, _⟩ := hx'
    have hnl : x ∉ dsLoopLocals := by
      simp only [dsLoopLocals, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨n4, n3, n2, n5, n6⟩
    rw [hR3 x hnl n1]
    exact ds_regs0_none hx
  · intro l' hl' hl0 dw' sb' soff' aInE' aOE' aIn' aOut' hst' f1 f2 f3 f4 f5
    have el : l' = l := by
      have := hl'.symm.trans ((hregs3 "last" (by decide)).trans hl)
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at this
      exact this
    subst el
    rw [← hst'] at f1
    have es := f1.symm.trans hstrmE
    simp only [Option.some.injEq, Val.ptr.injEq] at es
    obtain ⟨e6, e7⟩ := es
    subst e6 e7
    rw [hzN] at f4 f5
    have ea1 : aInE' = aInE := Option.some.inj (f2.symm.trans raiE)
    have ea2 : aIn' = aIn := Option.some.inj (f4.symm.trans rai)
    subst aInE' aIn'
    have edw : ∀ mm a, deflateEmitTuple prog.tags mm dw' a fl.toInt = deflateEmitTuple prog.tags mm dw a fl.toInt :=
      fun mm a => by simp only [deflateEmitTuple, hst']
    have key : (deflateEmitTuple prog.tags mF dw aIn fl.toInt).1 ≤
        (deflateEmitTuple prog.tags s2.mem dw aIn fl.toInt).1 :=
      ds_tuple1_a1a (fun fld hf => hNF fld (by
          rcases (by simpa using hf : fld = "lookahead" ∨ fld = "match_available") with rfl | rfl <;> decide))
        hssF hbsF
    rw [edw, edw]
    refine ⟨Nat.le_trans key hemit, fun hlt => Nat.lt_of_le_of_lt key ?_⟩
    have := hstrict hl0 dw' sb' soff' aInE aOE' aIn aOut' hst'.symm f1 f2 f3 f4 f5 hlt
    rw [edw, edw] at this
    exact this
  · intro l' mbv hl' hl0 hmb
    have el : l' = l := by
      have := hl'.symm.trans ((hregs3 "last" (by decide)).trans hl)
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at this
      exact this
    subst el
    have emb := hmb.symm.trans hs0m
    simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at emb
    subst emb
    have ebs := hbkss bsI ss0 hbsI hss
    exact ds_brk_move (hbrk hl0) hstrm0 ((hRF _ (by decide)).trans hstrm0)
      (by unfold readNatField?; rw [hRF _ (by decide)]) (hzN _) hss hbsI rai hssF hbsF (by rw [hzN]; exact rai)
      (by rw [ebs]; omega)


end Zlib.Proof
