import Zlib.Proof.Deflate.Stored.Tail.V

/-!
# `deflate_stored` C1 fill: the state after the fill body (`Zlib.Proof.DeflateStoredTailX`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_inv_ins {tags : TypeEnv} {gEnv : Env} {m : Mem} {sp : Val} {dw : DeflateWitness}
    (hinv : DeflateStateInv tags gEnv m sp dw) :
    ∃ ins ss, readNatField? tags m (.ptr dw.stBid 0) "internal_state" "insert" = some ins ∧
      readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss ∧ ins ≤ ss := by
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, ssS, _, _, _, _, _, _, _, insV, _, _, _, _, _, _, _, q5,
    _, _, _, _, _, _, _, rins, _, _, c1, _⟩
  exact ⟨insV, ssS, rins, q5, c1⟩

/-- Normal form of the `high_water` update. -/
theorem ds_hwstep_norm {tags : TypeEnv} {stBid : BlockId} {m mF : Mem} {hw ss : Nat}
    (hhw : readNatField? tags m (.ptr stBid 0) "internal_state" "high_water" = some hw)
    (hss : readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hstep : DsHwStep tags stBid m mF) :
    MemMutRange m mF stBid 5952 5960 ∧
    readNatField? tags mF (.ptr stBid 0) "internal_state" "high_water" = some (max hw ss) ∧
    ∀ fld, fld ≠ "high_water" → readField? tags mF (.ptr stBid 0) "internal_state" fld =
      readField? tags m (.ptr stBid 0) "internal_state" fld := by
  obtain ⟨hw', ss', e1, e2, hcase⟩ := hstep
  have ehw : hw' = hw := Option.some.inj (e1.symm.trans hhw)
  have ess : ss' = ss := Option.some.inj (e2.symm.trans hss)
  subst hw' ss'
  rcases hcase with ⟨hle, rfl⟩ | ⟨hlt, hmut, hnew, hrest⟩
  · exact ⟨MemMutRange.refl _ _ _ _, by rw [Nat.max_eq_left hle]; exact hhw, fun _ _ => rfl⟩
  · exact ⟨hmut, by rw [Nat.max_eq_right (Nat.le_of_lt hlt)]; exact hnew, hrest⟩

theorem ds_fe_arith (ss ws wsz ai hvN ins insD hw0 : Nat) (bs : Int)
    (hmin : hvN = min (ws - ss) ai) (hssws : ss ≤ ws) (hws : ws = 2 * wsz) (hwsz : wsz ≤ 32768)
    (hpos : 0 < hvN) (hbs0 : 0 ≤ bs) (hbss : bs ≤ ss) (hins : ins ≤ ss) (_hhw0 : ss ≤ hw0) (hhw0w : hw0 ≤ ws)
    (hD : insD ≤ hvN) (hbw : ws - ss < ai → bs ≤ wsz) :
    ss + hvN < 2 ^ 32 ∧ ss + hvN ≤ ws ∧ max hw0 (ss + hvN) ≤ ws ∧ ss + hvN ≤ max hw0 (ss + hvN) ∧
    (ins + insD) % 2 ^ 32 ≤ ss + hvN ∧ (ins + insD) % 2 ^ 32 + ss ≤ ins + (ss + hvN) ∧
    0 ≤ ((ss + hvN : Nat) : Int) - bs ∧ ((ss + hvN : Nat) : Int) - bs ≤ 2 ^ 30 ∧ hvN ≤ ai ∧
    (0 < ai - hvN → (wsz : Int) ≤ ((ss + hvN : Nat) : Int) - bs) ∧ ((ss + hvN : Nat) : Int) ≠ bs := by
  have hm : (ins + insD) % 2 ^ 32 ≤ ins + insD := Nat.mod_le _ _
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, by omega⟩
  intro hlt
  have h1 : hvN = ws - ss := by omega
  have h2 := hbw (by omega)
  omega

theorem ds_tuple1_fill {tags : TypeEnv} {m m' : Mem} {dw : DeflateWitness} {f : Int} {ai hvN ss : Nat} {bs : Int}
    (hN : ∀ fld, fld ∈ (["lookahead", "match_available"] : List String) →
      readNatField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hI : ∀ fld, fld ∈ (["level", "block_start"] : List String) →
      readIntField? tags m' (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? tags m (.ptr dw.stBid 0) "internal_state" fld)
    (hss : readNatField? tags m (.ptr dw.stBid 0) "internal_state" "strstart" = some ss)
    (hss' : readNatField? tags m' (.ptr dw.stBid 0) "internal_state" "strstart" = some (ss + hvN))
    (hlvl : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "level" = some 0)
    (hbs : readIntField? tags m (.ptr dw.stBid 0) "internal_state" "block_start" = some bs)
    (hbs0 : 0 ≤ bs) (hbss : bs ≤ ss) (hle : hvN ≤ ai) :
    (deflateEmitTuple tags m' dw (ai - hvN) f).1 = (deflateEmitTuple tags m dw ai f).1 := by
  simp only [deflateEmitTuple]
  rw [hN "lookahead" (by simp), hN "match_available" (by simp), hI "level" (by simp), hI "block_start" (by simp),
    hss, hss', hlvl, hbs]
  simp only [Option.getD_some, beq_self_eq_true, Bool.true_and, hbs0, decide_true,
    ↓reduceIte]
  omega

theorem ds_heapRw_mm {m m' : Mem} {b : BlockId} {lo hi sz al : Nat} (hmut : MemMutRange m m' b lo hi)
    (hb : HeapRwBlock m b sz al) : HeapRwBlock m' b sz al := by
  obtain ⟨blk, hblk, hk, hp, hsz, hal⟩ := hb
  obtain ⟨blk', hblk', hmeta, _⟩ := hmut.2.2 blk hblk
  exact ⟨blk', hblk', hmeta.2.2.2.1.trans hk, hmeta.2.2.1.trans hp, by rw [hmeta.1]; exact hsz,
    by rw [hmeta.2.1]; exact hal⟩

theorem ds_readVal_mm {tags : TypeEnv} {m m' : Mem} {b : BlockId} {lo hi al : Nat} {ty : CTy} {off : Nat}
    (hmut : MemMutRange m m' b lo hi) (hb : HeapRwBlock m b 5968 al)
    (hsz : off + sizeofTy tags ty ≤ 5968) (hdisj : hi ≤ off ∨ off + sizeofTy tags ty ≤ lo) :
    Sem.readVal tags m' b (Int64.ofNat off) ty = Sem.readVal tags m b (Int64.ofNat off) ty := by
  obtain ⟨blk, hblk, _, _, hbsz, _⟩ := hb
  have hto := int64_ofNat_toInt_dw (n := off) (by omega)
  exact ds_readVal_memMut hmut hblk (by rw [hto]; omega) (by rw [hto, Int.toNat_natCast]; omega)
    (by rw [hto, Int.toNat_natCast]; exact hdisj)

theorem ds_fill_bytes {m m1 : Mem} {b : BlockId} {wblk wblk1 : Block} {ss hvN hw0 : Nat}
    (hb : m.blocks b = some wblk) (hb1 : m1.blocks b = some wblk1)
    (hpor : PreservesOutsideRange m m1 b (Int64.ofNat ss) hvN) (hrd : Readable m1 (.ptr b (Int64.ofNat ss)) hvN)
    (hold : ∀ j < hw0, ∃ u : UInt8, wblk.bytes j = .byte u) (hss : ss ≤ hw0) (hlt : ss < 2 ^ 63) :
    ∀ j < max hw0 (ss + hvN), ∃ u : UInt8, wblk1.bytes j = .byte u := by
  intro j hj
  have hto := int64_ofNat_toInt_dw hlt
  by_cases hin : ss ≤ j ∧ j < ss + hvN
  · obtain ⟨_, _, blk, hp, hbb, _, hby⟩ := hrd
    cases hp
    rw [hb1] at hbb; cases hbb
    obtain ⟨u, hu⟩ := hby (j - ss) (by omega)
    rw [hto, Int.toNat_natCast, show ss + (j - ss) = j by omega] at hu
    exact ⟨u, hu⟩
  · obtain ⟨blk', hb', hout⟩ := hpor.2 wblk hb
    rw [hb1] at hb'; cases hb'
    rw [hout j (by rw [hto]; omega)]
    exact hold j (by omega)

theorem dsTailFillEndOk_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DsTailFillEndOk prog gEnv m0 os0 := by
  intro s0 s stBid flush mb used n _ _ _ hf3
  obtain ⟨r, stk, m3, os3⟩ := s
  obtain ⟨s1, hv, ss, ins, wsz, _, _, v2, w2, hf1, hreg, hstk, hos, hH1, hss1, hins1, hws1, hss3, hins3, sh3,
    hw2, mm, hmutA, hmutB⟩ := hf3
  obtain ⟨r1, st1, m1, os1⟩ := s1
  obtain ⟨sp, hv', h3, hH, hnz, hstkp, hlen, hreg1, _, sbq, soffq, winBid, ssq, rv, hstrm, hwin, hssP, hpost⟩ := hf1
  obtain ⟨rp, stkp, mp, osp⟩ := sp
  simp only at hreg hstk hos hss3 hins3 hreg1 hH1 hstkp hlen hH hstrm hwin hssP hpost hss1 hins1 hws1
  subst hstk hstkp hreg hreg1
  have ehv : hv' = hv := ds_reg_u32_uniq hH hH1
  subst hv'
  have h3' := h3
  obtain ⟨hc, hvC, ws, ssC, hHC, hwsC, hssC, hcl⟩ := h3'
  have ehvC := ds_reg_u32_uniq hHC hH
  subst hvC
  have hc' := hc
  obtain ⟨hb, hlast0, _⟩ := hc'
  obtain ⟨_, hosp, hsr, hfr, hfd, hbd, _, hT, hpend, hsym, ⟨pb, hpb1, hpb2⟩, hprog, ⟨bvI, hbvI, hbv8⟩, hpres, hfs,
    hnm, hoth, ⟨bsB, hbsB, hbsB0⟩, htup, hbrk⟩ := hb
  simp only at hosp hsr hfr hfd hbd hT hpend hsym hpb1 hpb2 hprog hbvI hpres hfs hnm hoth hbsB htup hlast0
  obtain ⟨_, _, _, dw, sbT, soffT, ai, hstd, hinv, hstrmT, hai, htc, hsbo⟩ := ds_tailC_facts hc
  subst hstd
  have es := hstrm.symm.trans hstrmT
  simp only [Option.some.injEq, Val.ptr.injEq] at es
  obtain ⟨e1, e2⟩ := es
  subst e1 e2
  have hpos : 0 < hv.toNat := Nat.pos_of_ne_zero (fun h0 => hnz (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)))
  obtain ⟨wsz', ws', ss', look, bs, hwz, hws', hss', hbs, w9, w15, l2, e5, _⟩ := ds_inv_win hinv
  have ebs : bsB = bs := Option.some.inj (hbsB.symm.trans hbs)
  subst bsB
  have e3 : ss' = ssC := Option.some.inj (hss'.symm.trans hssC)
  have e4 : ws' = ws := Option.some.inj (hws'.symm.trans hwsC)
  have e6 : ssq = ssC := Option.some.inj (hssP.symm.trans hssC)
  subst ss' ssq e4
  obtain ⟨hmin, hbw⟩ := hcl sbq soffq ai bs wsz' hstrmT hai hbs hwz
  obtain ⟨hosE, hT1, hst1, hrdW, hporW, hai1, hkeep, hzf⟩ := ds_tailSt_rbWin hT hstrmT hwin hpost hpos
    (fun ai' h' => by rw [Option.some.inj (h'.symm.trans hai), hmin] at *; exact Nat.min_le_right _ _)
  -- strstart / insert / w_size values at `m1` agree with `mp`
  have hN1 : ∀ fld, readNatField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags mp (.ptr dw.stBid 0) "internal_state" fld := fun fld => by
    unfold readNatField?; rw [hst1]
  have hI1 : ∀ fld, readIntField? prog.tags m1 (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags mp (.ptr dw.stBid 0) "internal_state" fld := fun fld => by
    unfold readIntField?; rw [hst1]
  have ess := Option.some.inj (hss1.symm.trans ((hN1 _).trans hssC))
  subst ss
  have ewz := Option.some.inj (hws1.symm.trans ((hN1 _).trans hwz))
  subst wsz
  obtain ⟨hw0, ssH, rhw, rssH, hle0⟩ := ds_inv_hw hinv
  have essH := Option.some.inj (rssH.symm.trans hssC)
  subst ssH
  obtain ⟨insI, ssI, rinsI, rssI, hinsle⟩ := ds_inv_ins hinv
  have essI := Option.some.inj (rssI.symm.trans hssC)
  have einsI := Option.some.inj (rinsI.symm.trans ((hN1 _).symm.trans hins1))
  subst ssI insI
  obtain ⟨wsW, hwW, wblk, hwsW, hwin0, hwb, hwbsz, rhwW, hhwws, _, hbytes0⟩ := ds_inv_win2 hinv
  have ews := Option.some.inj (hwsW.symm.trans hwsC)
  have ehw := Option.some.inj (rhwW.symm.trans rhw)
  subst ews ehw
  have ewin := Option.some.inj (hwin0.symm.trans hwin)
  simp only [Val.ptr.injEq, and_true] at ewin
  subst ewin
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hss32, _⟩ := ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hssC
  obtain ⟨B1, B2, B3, B4, B5, B6, B7, B8, _, B10, B11⟩ := ds_fe_arith ssC wsW wsz' ai hv.toNat ins
    (min hv.toNat (BitVec.ofNat IntKind.u32.bits wsz' - BitVec.ofNat IntKind.u32.bits ins).toNat) hwW bs hmin
    (by omega) w9 w15 hpos hbsB0 (by omega) hinsle hle0 hhwws (Nat.min_le_left _ _) hbw
  have hss3' : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "strstart" = some (ssC + hv.toNat) := by
    rw [hss3, Nat.mod_eq_of_lt B1]
  have hnw : ∀ fld, fld ∉ (["strstart", "insert", "high_water"] : List String) → fld ∉ w2 := fun fld hf hm => by
    rcases hw2 _ hm with e | e <;> exact hf (by simp [e])
  have rhw3 : readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "high_water" = some hwW := by
    unfold readNatField? at rhw ⊢
    rw [sh3.readField?_unchanged2 hcs rfl (fun hm => by rcases hw2 _ hm with e | e <;> exact absurd e (by decide)), hst1]; exact rhw
  -- the invariant and the stream cell at 
  have hT1c := hT1
  obtain ⟨_, dw1, sb1, soff1, _, _, _, _, _, _, _, _, hstd1, _, _, _, _, _, _, htc1, hinv1, _⟩ := hT1
  have es1 := Option.some.inj (hinv1.1.2.2.2.2.2.2.2.1.symm.trans (by rw [← hstd1, hst1]; exact hstrmT))
  simp only [Val.ptr.injEq] at es1
  obtain ⟨es1a, es1b⟩ := es1
  subst es1a es1b
  have edw1 : dw1 = dw := ds_dw_unique2 hinv1.1 hinv.1 hstd1.symm (fun fld _ => by rw [← hstd1]; exact hst1 fld)
  subst edw1
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hnd
  have hsbst : sb1 ≠ dw1.stBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
  have hstB1 := hinv1.1.2.1
  have hstBmm := ds_heapRw_mm hmutA hstB1
  have hstB3 := ds_heapRw_mm hmutB hstBmm
  have hsb3 : m3.blocks sb1 = m1.blocks sb1 := (hmutB.2.1 sb1 hsbst).trans (hmutA.2.1 sb1 hsbst)
  rw [SymState.exitBlock_self_ds (SymState.mk r [] m3 os3) (S := 0) hlen rfl]
  refine ⟨rfl, hsr, ⟨hwW, _, rhw3, hss3'⟩, ⟨sb1, soff1, hsbst, ds_typedCell_congr hsb3 htc1⟩,
    ds_structAt_typedCell sh3.s2, fun mF hstep => ?_⟩
  obtain ⟨hmutC, hhwF, hfldC⟩ := ds_hwstep_norm rhw3 hss3' hstep
  have hRF1 : ∀ fld, fld ∉ (["strstart", "insert", "high_water"] : List String) →
      readField? prog.tags mF (.ptr dw1.stBid 0) "internal_state" fld =
        readField? prog.tags m1 (.ptr dw1.stBid 0) "internal_state" fld := fun fld hf =>
    (hfldC fld (fun e => hf (by simp [e]))).trans (sh3.readField?_unchanged2 hcs rfl (hnw fld hf))
  have hRF : ∀ fld, fld ∉ (["strstart", "insert", "high_water"] : List String) →
      readField? prog.tags mF (.ptr dw1.stBid 0) "internal_state" fld =
        readField? prog.tags mp (.ptr dw1.stBid 0) "internal_state" fld := fun fld hf =>
    (hRF1 fld hf).trans (hst1 fld)
  have hNF : ∀ fld, fld ∉ (["strstart", "insert", "high_water"] : List String) →
      readNatField? prog.tags mF (.ptr dw1.stBid 0) "internal_state" fld =
        readNatField? prog.tags mp (.ptr dw1.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hRF fld hf]
  have hIF : ∀ fld, fld ∉ (["strstart", "insert", "high_water"] : List String) →
      readIntField? prog.tags mF (.ptr dw1.stBid 0) "internal_state" fld =
        readIntField? prog.tags mp (.ptr dw1.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?; rw [hRF fld hf]
  have hssF : readNatField? prog.tags mF (.ptr dw1.stBid 0) "internal_state" "strstart" = some (ssC + hv.toNat) := by
    unfold readNatField? at hss3' ⊢; rw [hfldC _ (by decide)]; exact hss3'
  have hinsF : readNatField? prog.tags mF (.ptr dw1.stBid 0) "internal_state" "insert" =
      some ((ins + min hv.toNat (BitVec.ofNat IntKind.u32.bits wsz' - BitVec.ofNat IntKind.u32.bits ins).toNat) % 2 ^ 32) := by
    unfold readNatField? at hins3 ⊢; rw [hfldC _ (by decide)]; exact hins3
  have hmutAll : MemMutRange m1 mF dw1.stBid 0 5968 :=
    ((ds_memMut_widen hmutA (Nat.zero_le _) (by decide)).trans (ds_memMut_widen hmutB (Nat.zero_le _) (by decide))).trans
      (ds_memMut_widen hmutC (Nat.zero_le _) (by decide))
  -- level and  from the entry
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hstdT, hpreE, hstrmE, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hfz, _⟩ := hT
  obtain ⟨_, sP2, fl2, hargs2, hlvl⟩ := hpreE.1
  have esp2 : sP2 = .ptr dw1.stBid 0 := by rw [((List.cons.inj hargs2).1).symm, hstdT]
  subst esp2
  have hxE := ds_extra_of_pre hpreE.1
  have hfzI : ∀ fld, fld ∈ dsTailFixed → readIntField? prog.tags mp (.ptr dw1.stBid 0) "internal_state" fld =
      readIntField? prog.tags s0.mem (.ptr dw1.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?; rw [← hstdT] at hfz; rw [hfz fld hf]
  have hlvlp : readIntField? prog.tags mp (.ptr dw1.stBid 0) "internal_state" "level" = some 0 := by
    rw [hfzI "level" (by decide)]; exact hlvl
  have hlf1 : ∃ lf, readIntField? prog.tags m1 (.ptr dw1.stBid 0) "internal_state" "last_flush" = some lf ∧
      lf ≠ -2 := by
    obtain ⟨lf, hlf, hne⟩ := hxE.1
    refine ⟨lf, by rw [hI1, hfzI "last_flush" (by decide), hstdT]; exact hlf, hne⟩
  -- window bytes at 
  obtain ⟨wblk1, hwb1⟩ : ∃ wblk1, m1.blocks dw1.winBid = some wblk1 := by
    obtain ⟨_, _, blkr, hpr, hbr, _⟩ := hrdW
    cases hpr; exact ⟨blkr, hbr⟩
  have hbytes1 := ds_fill_bytes hwb hwb1 hporW hrdW hbytes0 hle0 (by omega)
  have hinvF : DeflateStateInv prog.tags gEnv mF (.ptr sb1 soff1) dw1 :=
    ds_inv_setStrIns hinv1 (fun _ _ => readField?_congr_block _ (hmutAll.2.1 sb1 hsbst))
      (hmutAll.2.1 _ (fun e => hnd.1.1 e.symm)) (hmutAll.2.1 _ (fun e => hnd.1.2.1 e.symm))
      (hmutAll.2.1 _ (fun e => hnd.1.2.2.1 e.symm)) (hmutAll.2.1 _ (fun e => hnd.1.2.2.2 e.symm))
      (ds_heapRw_mm hmutAll hstB1) hRF1
      (fun off h1 h2 ty hsz => (ds_readVal_mm hmutC hstB3 (by omega) (Or.inr (by omega))).trans
        ((ds_readVal_mm hmutB hstBmm (by omega) (Or.inr (by omega))).trans
          (ds_readVal_mm hmutA hstB1 (by omega) (Or.inl (by omega)))))
      hss1 hins1 (by rw [hI1]; exact hbs) (by rw [hN1]; exact hwsC) hssF hinsF hhwF
      (Nat.le_add_right _ _) B6 B5 B2 B3 B4 B7 B8
      (fun wb hb j hj => by
        rw [hmutAll.2.1 _ (fun e => hnd.1.1 e.symm), hwb1] at hb; cases hb; exact hbytes1 j hj)
      (by rw [hI1]; exact hlvlp) rfl hlf1
  have hTF := ds_tailSt_stwrite hT1c hmutAll (fun dw' sb' soff' e hinvm => by
      have ed := ds_dw_unique hinvm.1 hinv1.1 e.symm
      subst dw'
      have es := Option.some.inj (hinvm.1.2.2.2.2.2.2.2.1.symm.trans hinv1.1.2.2.2.2.2.2.2.1)
      simp only [Val.ptr.injEq] at es
      obtain ⟨e1, e2⟩ := es
      subst sb' soff'
      exact hinvF)
    (fun fld hf => hRF1 fld (by
      simp only [dsTailFixed, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have hfzR : ∀ fld, fld ∈ dsTailFixed → readField? prog.tags mp (.ptr dw1.stBid 0) "internal_state" fld =
      readField? prog.tags s0.mem (.ptr dw1.stBid 0) "internal_state" fld := by
    rw [hstdT]; exact hfz
  have hmF : mF.blocks sb1 = m1.blocks sb1 := hmutAll.2.1 sb1 hsbst
  have hsbU : ∀ (sb' : BlockId) (soff' : Int64),
      readField? prog.tags s0.mem (.ptr dw1.stBid 0) "internal_state" "strm" = some (.ptr sb' soff') →
      sb' = sb1 ∧ soff' = soff1 := by
    intro sb' soff' f1'
    have := hstrmT.symm.trans ((hfzR "strm" (by decide)).trans f1')
    simp only [Option.some.injEq, Val.ptr.injEq] at this
    exact ⟨this.1.symm, this.2.symm⟩
  have hzF : ∀ fld, fld ∈ (["next_out", "avail_out", "total_out", "data_type", "msg"] : List String) →
      readNatField? prog.tags mF (.ptr sb1 soff1) "z_stream_s" fld =
        readNatField? prog.tags mp (.ptr sb1 soff1) "z_stream_s" fld := fun fld hf => by
    unfold readNatField?; rw [readField?_congr_block _ hmF, hzf fld hf]
  have haiF : readNatField? prog.tags mF (.ptr sb1 soff1) "z_stream_s" "avail_in" = some (ai - hv.toNat) := by
    rw [readNatField?_congr_block _ hmF]; exact hai1 ai hai
  refine ⟨⟨rfl, hos.trans (hosE.trans hosp), hsr, hfr, hfd, hbd, ⟨0, hlast0, Or.inl rfl, fun h => absurd h (by decide)⟩,
    (by show DsTailSt prog gEnv m0 os0 s0.mem mF os3 dw1.stBid flush; rw [hos, hosE]; exact hTF), ?_, ?_, ⟨pb, (hRF _ (by decide)).trans hpb1, (hRF _ (by decide)).trans hpb2⟩, ?_, ⟨bvI, ?_, hbv8⟩, hpres,
    hfs, hnm, hoth, ⟨bs, ?_, hbsB0⟩, ?_, ?_⟩, hlast0, hpres, ?_⟩
  · unfold readNatField? at hpend ⊢; rw [hRF _ (by decide)]; exact hpend
  · unfold readNatField? at hsym ⊢; rw [hRF _ (by decide)]; exact hsym
  · intro l dw' sb' soff' aInE aOE aOut' hl hl0 hst' f1 f2 f3 f4 hlt
    obtain ⟨e1, e2⟩ := hsbU sb' soff' f1
    subst e1 e2
    exact hprog l dw' sb' soff' aInE aOE aOut' hl hl0 hst' f1 f2 f3 (by rw [← hzF _ (by simp)]; exact f4) hlt
  · unfold readIntField? at hbvI ⊢; rw [hRF _ (by decide)]; exact hbvI
  · unfold readIntField? at hbs ⊢; rw [hRF _ (by decide)]; exact hbs
  · intro l hl hl0 dw' sb' soff' aInE aOE aIn' aOut' hst' f1 f2 f3 f4 f5
    obtain ⟨e1, e2⟩ := hsbU sb' soff' (by rw [hst']; exact f1)
    subst e1 e2
    have eaI := Option.some.inj (f4.symm.trans haiF)
    subst eaI
    have hT0 := htup 0 hlast0 rfl dw' sb' soff' aInE aOE ai aOut' hst' f1 f2 f3 hai
      (by rw [← hzF _ (by simp)]; exact f5)
    have hleA : hv.toNat ≤ ai := by rw [hmin]; exact Nat.min_le_right _ _
    have keyT := ds_tuple1_fill (m := mp) (m' := mF) (dw := dw') (f := flush.toInt)
      (fun fld hf => by
        rw [← hst']
        exact hNF fld (by
          rcases (by simpa using hf : fld = "lookahead" ∨ fld = "match_available") with rfl | rfl <;> decide))
      (fun fld hf => by
        rw [← hst']
        exact hIF fld (by
          rcases (by simpa using hf : fld = "level" ∨ fld = "block_start") with rfl | rfl <;> decide))
      (by rw [← hst']; exact hssC) (by rw [← hst']; exact hssF) (by rw [← hst']; exact hlvlp)
      (by rw [← hst']; exact hbs) hbsB0 (by omega) hleA
    exact ⟨by rw [keyT]; exact hT0.1, fun hlt => by rw [keyT]; exact hT0.2 hlt⟩
  · intro l mbv hl hl0 hmb
    have hleA : hv.toNat ≤ ai := by rw [hmin]; exact Nat.min_le_right _ _
    exact ds_brk_move (hbrk l mbv hl hl0 hmb) hstrmT ((hRF _ (by decide)).trans hstrmT)
      (by unfold readNatField?; rw [hRF _ (by decide)]) (hzF _ (by simp)) hssC hbs hai hssF
      (by unfold readIntField? at hbs ⊢; rw [hRF _ (by decide)]; exact hbs) haiF (by omega)
  · intro sb' soff' ai' ss' bs' wsz'' f1 f2 f3 f4 f5
    have es := f1.symm.trans ((hRF _ (by decide)).trans hstrmT)
    simp only [Option.some.injEq, Val.ptr.injEq] at es
    obtain ⟨e1, e2⟩ := es
    subst e1 e2
    have ea := Option.some.inj (f2.symm.trans haiF)
    have es3 := Option.some.inj (f3.symm.trans hssF)
    have eb := Option.some.inj (f4.symm.trans ((hIF _ (by decide)).trans hbs))
    have ew := Option.some.inj (f5.symm.trans ((hNF _ (by decide)).trans hwz))
    subst ea es3 eb ew
    exact ⟨fun hp => B10 hp, fun _ _ _ => B11⟩

end Zlib.Proof
