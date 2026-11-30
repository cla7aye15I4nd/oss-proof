import Zlib.Proof.Deflate.Stored.SlideG

/-!
# `deflate_stored` C1 slide end: `dsTailSlideBEndOk_holds` (`Zlib.Proof.DeflateStoredSlideH`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_slB_arith (hvN ws ss0 wsz : Nat) (bs0 : Int) (hhv : hvN = ws - ss0) (hws : ws = 2 * wsz)
    (hwsz : wsz ≤ 32768) (hss : ss0 ≤ ws) (hbw : (wsz : Int) ≤ bs0) (hbs : bs0 ≤ ss0) :
    (hvN + wsz) % 2 ^ 32 = ws - (ss0 - wsz) ∧ wsz ≤ ss0 ∧ bs0 - wsz ≤ wsz ∧ 0 ≤ bs0 - wsz ∧
    ss0 - wsz ≤ ws := by
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- M11 across the level-0 window slide (`strstart -= w_size`, `matches` 0 → 1): a horizon entry
`hv = 0 ∨ hv + 3 ≤ strstart + lookahead` becomes `hv ≤ w_size ∨ hv - w_size + 3 ≤ strstart' + lookahead`. -/
theorem ds_hz_slide {hv w ss lk : Nat} {bs : Int} (hw : (w : Int) ≤ bs) (hbs : bs ≤ ss)
    (h : hv = 0 ∨ hv + 3 ≤ ss + lk) : hv ≤ w ∨ hv - w + 3 ≤ ss - w + lk := by
  omega

theorem ds_slB_arith2 (ss : Nat) (bs : Int) (w : Nat) (hw : (w : Int) ≤ bs) (hbs : bs ≤ ss)
    (hB : (ss : Int) - bs ≤ 2 ^ 30) :
    0 ≤ ((ss - w : Nat) : Int) - (bs - w) ∧ ((ss - w : Nat) : Int) - (bs - w) ≤ 2 ^ 30 := by
  constructor <;> omega

theorem ds_slB_hv (a : BitVec IntKind.u32.bits) (w X : Nat) (hw : w < 2 ^ 32) (h : (a.toNat + w) % 2 ^ 32 = X) :
    (a + BitVec.ofNat IntKind.u32.bits w).toNat = X := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show w < 2 ^ IntKind.u32.bits from hw)]; exact h

theorem ds_slB_ne (ss w : Nat) (bs : Int) (hbs : bs ≤ ss) (h : (ss : Int) ≠ bs) :
    ((ss - w : Nat) : Int) ≠ bs - w := by omega

theorem ds_slB_T (ss w : Nat) (bs : Int) (a : Nat) (h : w ≤ ss) :
    ((ss - w : Nat) : Int) - (bs - w) + a = ss - bs + a := by omega

theorem dsTailSlideBEndOk_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DsTailSlideBEndOk prog gEnv m0 os0 := by
  intro s0 t stBid flush mb used n _ _ _ hB
  obtain ⟨r, m, os, m1, m2, hv, wsz, mtN, iN, ssN, h3, hHr, hwsm, hmtm, hmcase, hins1, hss1, hcl, rfl⟩ := hB
  have h3' := h3
  obtain ⟨s2, winBid, wszC, ss, hS2, hreg, _, hos, hwin2, hws2, hss2, hpost⟩ := h3'
  simp only at hreg hos
  obtain ⟨sp, hC1A, hC5, hlen, _, hos2, hreg2, _, _, winB', wsz', ss0, bs0, wblk, hss0, hbs0, hwin2', hws2',
    hss2', hbs2', hfld2, _, hwb2, _, hwsz2, hssle2, hbytes2, mA, hmA1, hmA2⟩ := hS2
  obtain ⟨rp, stkp, mp, osp⟩ := sp
  simp only at hss0 hbs0 hfld2 hmA1 hlen hos2 hreg2
  have hrr : r = rp := hreg.trans hreg2
  subst hrr
  have eos : os = osp := hos.trans hos2
  subst eos
  obtain ⟨hC, hv0, ws, ssA, hH0, hwsA, hssA, hhv⟩ := hC1A
  simp only at hH0 hwsA hssA
  have ehv : hv = hv0 := ds_reg_u32_uniq hHr hH0
  subst hv
  obtain ⟨_, _, _, dw, sb, soff, ai, hstd, hinv, hstrm, hai, htc, hsbo⟩ := ds_tailC_facts hC
  subst hstd
  have hC' := hC
  obtain ⟨⟨_, hos0, hsr0, hfl0, hfd0, hbd0, _, hT0, hpend0, hsym0, hpb0, hprog0, hbv0, hpres0, hfs0, hnm0, hoth0,
    _, htup0, hbrk0⟩, hlast0, hflc⟩ := hC'
  simp only at hos0 hsr0 hfl0 hfd0 hbd0 hT0 hpend0 hsym0 hpb0 hprog0 hbv0 hpres0 hfs0 hnm0 hoth0 htup0 hlast0 hflc
  -- the invariant at the slide entry
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hSW : dw.stBid ≠ dw.winBid := hnd.1.1
  have hsbS : sb ≠ dw.stBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  have hsbW : sb ≠ dw.winBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  obtain ⟨wsW, hw, wblk0, hwsW, hwin0, hwb0, _, rhw, hhwws, hsshw, hbytes0⟩ := ds_inv_win2 hinv
  obtain ⟨wszI, wsI, ssI, look, bsI, hwzI, hwsI, hssI, hbsI, e_ws, hwsz32k, hsslook, hbsA0, hbsB0⟩ := ds_inv_win hinv
  have ew0 : winBid = dw.winBid := by
    have := hwin2.symm.trans ((hfld2 "window" (by decide) (by decide)).trans hwin0)
    simp only [Option.some.injEq, Val.ptr.injEq, and_true] at this; exact this
  subst ew0
  have ew1 : winB' = dw.winBid := by
    have := hwin2'.symm.trans hwin2
    simp only [Option.some.injEq, Val.ptr.injEq, and_true] at this; exact this
  subst ew1
  have ews1 : wszC = wsz' := Option.some.inj (hws2.symm.trans hws2')
  subst ews1
  have ess1 : ss = ss0 - wszC := Option.some.inj (hss2.symm.trans hss2')
  subst ess1
  have hwzS : readNatField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" "w_size" = some wszI := by
    unfold readNatField? at hwzI ⊢; rw [hfld2 _ (by decide) (by decide)]; exact hwzI
  have ews2 : wszC = wszI := Option.some.inj (hws2.symm.trans hwzS)
  subst ews2
  have ess2 : ssI = ss0 := Option.some.inj (hssI.symm.trans hss0)
  have ebs2 : bsI = bs0 := Option.some.inj (hbsI.symm.trans hbs0)
  have ews3 : wsI = wsW := Option.some.inj (hwsI.symm.trans hwsW)
  subst ess2 ebs2 ews3
  have essA : ssA = ssI := Option.some.inj (hssA.symm.trans hssI)
  have ewsA : ws = wsI := Option.some.inj (hwsA.symm.trans hwsI)
  subst essA ewsA
  -- the slide condition at the entry
  have hc5 := (hC5 hv0 sb soff ai bsI wszC hH0 hstrm hai hbsI hwzI).mpr rfl
  have hbss : bsI ≤ (ssA : Int) := by omega
  obtain ⟨A1, A2, A3, A4, A5⟩ := ds_slB_arith hv0.toNat ws ssA wszC bsI hhv e_ws hwsz32k (by omega) hc5.2 hbss
  -- window and frames
  have hs2W : s2.mem.blocks dw.winBid = mp.blocks dw.winBid :=
    (hmA2.2.1 _ (fun e => hSW e.symm)).trans (hmA1.2.1 _ (fun e => hSW e.symm))
  have ewb : wblk = wblk0 := Option.some.inj (hwb2.symm.trans (hs2W.trans hwb0))
  subst ewb
  obtain ⟨hosE, hmmW, wblk2, hwbm, hmetaW, hbytesW⟩ := ds_slide_mc (hw := hw) hpost hwb2 hwsz2 hbytes2 hbytes0
  have hmS : m.blocks dw.stBid = s2.mem.blocks dw.stBid := hmmW.2.1 _ hSW
  have ewz : wsz = wszC := by
    have := hwsm; unfold readNatField? at this hws2; rw [readField?_congr_block _ hmS] at this
    exact Option.some.inj (this.symm.trans hws2)
  subst wsz
  -- matches step
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have htcS0 := ds_structAt_typedCell (TreesCore.DeflateStateInvCore.to_structAt_empty h hinv.1)
  have htcSm : TypedCell prog.tags m (.ptr dw.stBid 0) (.structTy "internal_state") :=
    ds_typedCell_congr hmS (ds_typedCell_mm hmA2 (ds_typedCell_mm hmA1 htcS0))
  have hsAm := TypedCell.to_structAt_empty hok htcSm
  have hmtF : internalStateSchema.field? "matches" = some ⟨"matches", 5928, .typedef "uInt" (.int .u32), 4, 4⟩ := rfl
  have hinsF : internalStateSchema.field? "insert" = some ⟨"insert", 5932, .typedef "uInt" (.int .u32), 4, 4⟩ := rfl
  obtain ⟨mt1, hmt1, hmt1ne, hmt10, hR1, hmm1⟩ : ∃ mt1, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" "matches" =
      some mt1 ∧ mt1 ≠ 0 ∧ (mt1 = 1 → mtN = 0) ∧
      (∀ fld, fld ≠ "matches" → readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld) ∧ MemMutRange m m1 dw.stBid 5928 5932 := by
    rcases hmcase with ⟨hlt, hmm, hrd1⟩ | ⟨hge, rfl⟩
    · refine ⟨mtN + 1, ?_, by omega, fun h1 => by omega, fun fld hf =>
        ds_rf_frame hsAm hcs (StructSchema.field?_mem hmtF).1 hf hmm, hmm⟩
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
    · exact ⟨mtN, hmtm, by omega, fun h1 => by omega, fun _ _ => rfl, MemMutRange.refl _ _ _ _⟩
  -- insert step
  have hst1 : ∀ fld, fld ≠ "insert" → readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld := fun fld hf2 => by
    rcases hcl with ⟨_, _, _, hr⟩ | ⟨_, rfl⟩
    · exact hr fld hf2
    · rfl
  have hmm2 : MemMutRange m1 m2 dw.stBid 5932 5936 := by
    rcases hcl with ⟨_, hmm, _, _⟩ | ⟨_, rfl⟩
    · exact hmm
    · exact MemMutRange.refl _ _ _ _
  obtain ⟨insF, hinsF2, hinsFle, hinsFle2⟩ : ∃ insF, readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "insert" =
      some insF ∧ insF ≤ ssN ∧ insF ≤ iN := by
    rcases hcl with ⟨hlt, _, hr, _⟩ | ⟨hle, rfl⟩
    · exact ⟨ssN, hr, Nat.le_refl _, Nat.le_of_lt hlt⟩
    · exact ⟨iN, hins1, hle, Nat.le_refl _⟩
  -- all-fields frame to the slide entry
  have hRF : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags mp (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (hst1 fld (fun e => hf (by simp [e]))).trans
      ((hR1 fld (fun e => hf (by simp [e]))).trans ((readField?_congr_block _ hmS).trans
        (hfld2 fld (fun e => hf (by simp [e])) (fun e => hf (by simp [e])))))
  have hNF : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags mp (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hRF fld hf]
  have hIF : ∀ fld, fld ∉ (["strstart", "insert", "high_water", "matches", "block_start"] : List String) →
      readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags mp (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?; rw [hRF fld hf]
  have hSm : ∀ fld, fld ≠ "matches" → fld ≠ "insert" → readField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags s2.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld h1 h2 =>
    (hst1 fld h2).trans ((hR1 fld h1).trans (readField?_congr_block _ hmS))
  have hss2F : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ssA - wszC) := by
    unfold readNatField? at hss2 ⊢; rw [hSm _ (by decide) (by decide)]; exact hss2
  have hbs2F : readIntField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "block_start" = some (bsI - wszC) := by
    unfold readIntField? at hbs2' ⊢; rw [hSm _ (by decide) (by decide)]; exact hbs2'
  have hhwF : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "high_water" = some hw := by
    unfold readNatField? at rhw ⊢
    rw [hSm _ (by decide) (by decide), hfld2 _ (by decide) (by decide)]; exact rhw
  have hmt2F : readNatField? prog.tags m2 (.ptr dw.stBid 0) "internal_state" "matches" = some mt1 := by
    unfold readNatField? at hmt1 ⊢; rw [hst1 _ (by decide)]; exact hmt1
  have essN : ssN = ssA - wszC := by
    have := hss1; unfold readNatField? at this hss2
    rw [hR1 _ (by decide), readField?_congr_block _ hmS] at this
    exact Option.some.inj (this.symm.trans hss2)
  subst essN
  obtain ⟨ins, ssJ, rins, rssJ, hinsle⟩ := ds_inv_ins hinv
  have essJ : ssJ = ssA := Option.some.inj (rssJ.symm.trans hssI)
  subst ssJ
  have eiN : iN = ins := by
    have := hins1; unfold readNatField? at this rins
    rw [hR1 _ (by decide), readField?_congr_block _ hmS, hfld2 _ (by decide) (by decide)] at this
    exact Option.some.inj (this.symm.trans rins)
  subst iN
  -- blocks
  have hothF : ∀ x, x ≠ dw.stBid → x ≠ dw.winBid → m2.blocks x = mp.blocks x := fun x h1 h2 =>
    (hmm2.2.1 x h1).trans ((hmm1.2.1 x h1).trans ((hmmW.2.1 x h2).trans ((hmA2.2.1 x h1).trans (hmA1.2.1 x h1))))
  have hFw : m2.blocks dw.winBid = some wblk2 :=
    (hmm2.2.1 _ (fun e => hSW e.symm)).trans ((hmm1.2.1 _ (fun e => hSW e.symm)).trans hwbm)
  have hst0 := hinv.1.2.1
  have hstA := ds_heapRw_mm hmA1 hst0
  have hst2 := ds_heapRw_mm hmA2 hstA
  have hstm := ds_heapRw_eq hmS hst2
  have hstm1 := ds_heapRw_mm hmm1 hstm
  have hstF := ds_heapRw_mm hmm2 hstm1
  -- level / last_flush
  have hT0c := hT0
  obtain ⟨_, dwT, _, _, _, _, _, _, _, _, _, _, hstdT, hpreE, hstrmE, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hfz, _⟩ := hT0
  obtain ⟨_, sP2, fl2, hargs2, hlvl⟩ := hpreE.1
  have esp : sP2 = .ptr dw.stBid 0 := by rw [((List.cons.inj hargs2).1).symm, ← hstdT]
  subst esp
  rw [← hstdT] at hfz
  have hlvlm : readIntField? prog.tags mp (.ptr dw.stBid 0) "internal_state" "level" = some 0 := by
    unfold readIntField? at hlvl ⊢; rw [hfz "level" (by decide)]; exact hlvl
  have hlf : ∃ lf, readIntField? prog.tags mp (.ptr dw.stBid 0) "internal_state" "last_flush" = some lf ∧
      lf ≠ -2 := by
    obtain ⟨lf, hlf0, hne⟩ := (ds_extra_of_pre hpreE.1).1
    rw [← hstdT] at hlf0
    refine ⟨lf, ?_, hne⟩
    unfold readIntField? at hlf0 ⊢; rw [hfz "last_flush" (by decide)]; exact hlf0
  -- the invariant after the slide
  have hinvC := hinv
  rcases hinvC with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchain, _⟩, _, hstrictH, _⟩
  have hmtmp : readNatField? prog.tags mp (.ptr dw.stBid 0) "internal_state" "matches" = some mtN := by
    unfold readNatField? at hmtm ⊢
    rw [readField?_congr_block _ hmS, hfld2 _ (by decide) (by decide)] at hmtm; exact hmtm
  have hHd : m2.blocks dw.headBid = mp.blocks dw.headBid :=
    hothF _ (fun e => hnd.1.2.2.1 e.symm) (fun e => hnd.2.1.2.1 e.symm)
  have hPv : m2.blocks dw.prevBid = mp.blocks dw.prevBid :=
    hothF _ (fun e => hnd.1.2.1 e.symm) (fun e => hnd.2.1.1 e.symm)
  have hinvF : DeflateStateInv prog.tags gEnv m2 (.ptr sb soff) dw := by
    refine ds_sl_inv hinv hsbo hothF hstF (fun blk hb => ?_) hFw hRF
      (fun off h1 _ ty hsz =>
        (ds_readVal_mm hmm2 hstm1 (by omega) (Or.inr (by omega))).trans
        ((ds_readVal_mm hmm1 hstm (by omega) (Or.inr (by omega))).trans
        ((ds_readVal_blk hmS).trans
        ((ds_readVal_mm hmA2 hstA (by omega) (Or.inl (by omega))).trans
        (ds_readVal_mm hmA1 hst0 (by omega) (Or.inl (by omega)))))))
      hss2F hinsF2 hhwF hmt2F hmt1ne ?_ ?_ hbs2F hinsFle A4 (Nat.le_trans (Nat.sub_le _ _) (hsshw _ hssI))
      (ds_slB_arith2 ssA bsI wszC hc5.2 hbss hbsB0).1 (ds_slB_arith2 ssA bsI wszC hc5.2 hbss hbsB0).2
      (fun w hw' => by
        have := Option.some.inj (hw'.symm.trans hwzI); subst this
        exact ⟨by rw [← e_ws]; exact A5, by rw [← e_ws]; exact hhwws⟩)
      (hbytesW) hlvlm hlf
    · rw [hwb0] at hb; cases hb
      exact ⟨wblk2, hFw, hmetaW⟩
    · intro hm1 hs ws' fh fw
      have hm0 := hmt10 hm1
      subst hm0
      have fh0 : readNatField? prog.tags mp (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs := by
        rw [← hNF _ (by decide)]; exact fh
      have fw0 : readNatField? prog.tags mp (.ptr dw.stBid 0) "internal_state" "w_size" = some ws' := by
        rw [← hNF _ (by decide)]; exact fw
      have ew' := Option.some.inj (fw0.symm.trans hwzI)
      subst ew'
      have hvpc := (hchain 0 0 ws' hs ssA ins hlvlm hmtmp fw0 fh0 hssI rins).1 (Or.inr rfl)
      have hstr := (hstrictH.1 0 0 hs ws' ssA ins hlvlm hmtmp fh0 fw0 hssI rins).1 (Or.inr rfl)
      exact SlidOnceValid.congr_blocks hHd hPv (ds_slidOnce_of_vpc hvpc hstr A2 hinsFle2)
    · intro hm1 hs ws' lk fh fw fl i hi
      have hm0 := hmt10 hm1
      subst hm0
      have fh0 : readNatField? prog.tags mp (.ptr dw.stBid 0) "internal_state" "hash_size" = some hs := by
        rw [← hNF _ (by decide)]; exact fh
      have fw0 : readNatField? prog.tags mp (.ptr dw.stBid 0) "internal_state" "w_size" = some ws' := by
        rw [← hNF _ (by decide)]; exact fw
      have fl0 : readNatField? prog.tags mp (.ptr dw.stBid 0) "internal_state" "lookahead" = some lk := by
        rw [← hNF _ (by decide)]; exact fl
      have ew' := Option.some.inj (fw0.symm.trans hwzI)
      subst ew'
      obtain ⟨hv, hrv, hlt⟩ := (hstrictH.2 0 0 hs ws' ssA lk hlvlm hmtmp fh0 fw0 hssI fl0).1 (Or.inr rfl) i hi
      exact ⟨hv, by rw [readVal_eq_of_blocks_eq _ hHd]; exact hrv, ds_hz_slide hc5.2 hbss hlt⟩
  -- the tail state
  have hmutS0 : MemMutRange mp s2.mem dw.stBid 152 176 :=
    (ds_memMut_widen hmA1 (Nat.le_refl _) (by decide)).trans (ds_memMut_widen hmA2 (by decide) (Nat.le_refl _))
  have hmutS : MemMutRange m m2 dw.stBid 5928 5936 :=
    (ds_memMut_widen hmm1 (Nat.le_refl _) (by decide)).trans (ds_memMut_widen hmm2 (by decide) (Nat.le_refl _))
  have hTF := ds_tailSt_three hT0c hwin0 hmutS0 hmmW hmutS
    (fun dw' sb' soff' e hinvm => by
      have ed := ds_dw_unique hinvm.1 hinv.1 e.symm
      subst dw'
      have es := Option.some.inj (hinvm.1.2.2.2.2.2.2.2.1.symm.trans hstrm)
      simp only [Val.ptr.injEq] at es
      obtain ⟨e1, e2⟩ := es
      subst sb' soff'
      exact hinvF)
    (fun fld hf => hRF fld (by
      simp only [dsTailFixed, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have hFsb : m2.blocks sb = mp.blocks sb := hothF sb hsbS hsbW
  have hzN : ∀ fld, readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags mp (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hFsb
  have hsbU : ∀ (sb' : BlockId) (soff' : Int64),
      readField? prog.tags s0.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb' soff') →
      sb' = sb ∧ soff' = soff := by
    intro sb' soff' f1'
    have := hstrm.symm.trans ((hfz "strm" (by decide)).trans f1')
    simp only [Option.some.injEq, Val.ptr.injEq] at this
    exact ⟨this.1.symm, this.2.symm⟩
  have hL : ∀ y, "have" ≠ y → (r.set "have" (.int .u32 (hv0 + BitVec.ofNat IntKind.u32.bits wszC)) (.int .u32)).lookup y =
      r.lookup y := fun y hy => RegEnv.lookup_set_ne _ _ _ hy
  obtain ⟨hws32, _⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hwzI
  have hwT := ds_toNat_ofNat32 wszC hws32
  rw [SymState.exitBlock_self_ds _ (S := 0) (by simp [hlen]) rfl]
  refine ⟨⟨⟨rfl, hos0, (hL "s" (by decide)).trans hsr0, (hL "flush" (by decide)).trans hfl0,
    (hL "finish_done" (by decide)).trans hfd0, (hL "block_done" (by decide)).trans hbd0,
    ⟨0, (hL "last" (by decide)).trans hlast0, Or.inl rfl, fun h1 => absurd h1 (by decide)⟩, hTF,
    by rw [hNF _ (by decide)]; exact hpend0, by rw [hNF _ (by decide)]; exact hsym0, ?_, ?_, ?_, ?_,
    (hL "finish_started" (by decide)).trans hfs0, (hL "need_more" (by decide)).trans hnm0, ?_,
    ⟨bsI - wszC, hbs2F, A4⟩, ?_, ?_⟩, (hL "last" (by decide)).trans hlast0, ?_⟩,
    hv0 + BitVec.ofNat IntKind.u32.bits wszC, ws, ssA - wszC, RegEnv.lookup_set_eq _ hH0,
    by rw [hNF _ (by decide)]; exact hwsI, hss2F, ?_, ?_⟩
  · obtain ⟨pb, a1, a2⟩ := hpb0
    exact ⟨pb, (hRF _ (by decide)).trans a1, (hRF _ (by decide)).trans a2⟩
  · intro l dw' sb' soff' aInE aOE aOut hl hl0 hst f1 f2 f3 f4 hlt
    obtain ⟨e1, e2⟩ := hsbU sb' soff' f1
    subst e1 e2
    rw [hzN] at f4
    exact hprog0 l dw' sb' soff' aInE aOE aOut ((hL "last" (by decide)).symm.trans hl) hl0 hst f1 f2 f3 f4 hlt
  · obtain ⟨bv, a1, a2⟩ := hbv0
    exact ⟨bv, by rw [hIF _ (by decide)]; exact a1, a2⟩
  · intro x hx
    by_cases hxh : x = "have"
    · subst hxh; exact ⟨_, RegEnv.lookup_set_eq _ hH0⟩
    · obtain ⟨v, hv⟩ := hpres0 x hx
      exact ⟨v, (hL x (Ne.symm hxh)).trans hv⟩
  · intro x hx
    have hxh : "have" ≠ x := fun e => hx (by subst e; simp)
    exact (hL x hxh).trans (hoth0 x hx)
  · intro l hl hl0 dw' sb' soff' aInE aOE aIn aOut hst f1 f2 f3 f4 f5
    obtain ⟨e1, e2⟩ := hsbU sb' soff' (by rw [hst]; exact f1)
    subst e1 e2
    rw [hzN] at f4 f5
    have P := htup0 l ((hL "last" (by decide)).symm.trans hl) hl0 dw' sb' soff' aInE aOE aIn aOut hst f1 f2 f3 f4 f5
    have edw : ∀ mm a, deflateEmitTuple prog.tags mm dw' a flush.toInt = deflateEmitTuple prog.tags mm dw a flush.toInt :=
      fun mm a => by simp only [deflateEmitTuple, hst]
    have key := ds_tuple1_slide (m := mp) (mX := m2) (dw := dw) (f := flush.toInt) (a := aIn)
      (fun fld hf => hNF fld (by
        rcases (by simpa using hf : fld = "lookahead" ∨ fld = "match_available") with rfl | rfl <;> decide))
      (hIF _ (by decide)) hssI hss2F hbsI hbs2F hlvlm hc5.2 hbss
    rw [edw, edw] at P ⊢
    rw [key]; exact P
  · intro l mbv hl hl0 hmb
    exact ds_brk_move (hbrk0 l mbv ((hL "last" (by decide)).symm.trans hl) hl0 hmb) hstrm
      ((hRF _ (by decide)).trans hstrm) (by unfold readNatField?; rw [hRF _ (by decide)]) (hzN _) hssI hbsI hai
      hss2F hbs2F (by rw [hzN]; exact hai) (ds_slB_T ssA wszC bsI ai A2)
  · rcases hflc with h0 | h4 | hall
    · exact Or.inl h0
    · exact Or.inr (Or.inl h4)
    · refine Or.inr (Or.inr fun sb' soff' f1 ai' ss' bks f2 f3 f4 => ?_)
      have es := f1.symm.trans ((hRF _ (by decide)).trans hstrm)
      simp only [Option.some.injEq, Val.ptr.injEq] at es
      obtain ⟨e1, e2⟩ := es
      subst e1 e2
      rw [hzN] at f2
      have ea := Option.some.inj (f2.symm.trans hai)
      have es3 := Option.some.inj (f3.symm.trans hss2F)
      have eb := Option.some.inj (f4.symm.trans hbs2F)
      subst ea es3 eb
      rcases hall sb' soff' hstrm ai' ssA bsI hai hssI hbsI with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (ds_slB_ne ssA wszC bsI hbss h1)
  · exact ds_slB_hv hv0 wszC _ (Nat.lt_of_le_of_lt hwsz32k (by decide)) A1
  · intro sb' soff' ai' bs' wsz'' _ _ f3 f4 _
    have eb := Option.some.inj (f3.symm.trans hbs2F)
    have ew := Option.some.inj (f4.symm.trans ((hNF _ (by decide)).trans hwzI))
    subst eb ew
    exact A3

end Zlib.Proof
