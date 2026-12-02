import Zlib.Proof.Deflate.Stored.IterB

/-!
# `deflate_stored`: `StoredLoopState` across statement 17 (`Zlib.Proof.DeflateStoredIterC`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- Canonical effect from a loop state's own footprint clause. -/
theorem ds_canon_of_loop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {mE m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hL : StoredLoopState prog gEnv m0 os0 mE m os stBid flush) :
    ∃ (dw : DeflateWitness) (sb : BlockId) (soff : Int64) (nOE : Val), stBid = dw.stBid ∧
      readField? prog.tags mE (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      readField? prog.tags mE (.ptr sb soff) "z_stream_s" "next_out" = some nOE ∧
      DsCanon mE m os sb soff (fun b => b ∈ dw.ownedList ∨ PtrBlock nOE = some b) := by
  obtain ⟨_, dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, _, hstrmE, _, _, rnoE, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hporE,
    _, _, _, _, _, _, ⟨mr, mb, hle, hsub⟩, _⟩ := hL
  exact ⟨dw, sb, soff, nOE, hstd, hstrmE, rnoE, ds_canon_of_sub hle (fun b h => (hsub b h).elim Or.inl
    (fun h' => Or.inr (h'.elim Or.inl (fun hp => Or.inr hp.2)))) hporE⟩

/-- Statement 17 keeps the loop state (relative to the loop-entry memory `mE`). -/
theorem ds_loop_s5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {mE : Mem} {s4 s5 : SymState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hpf : DsPostFlush prog gEnv m0 os0 s4)
    (hL : StoredLoopState prog gEnv m0 os0 mE s4.mem s4.os stBid flush)
    (hs4 : s4.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hlt : ∀ sb soff a a', readField? prog.tags mE (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags mE (.ptr sb soff) "z_stream_s" "avail_out" = some a' →
      readNatField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" "avail_out" = some a → a < a')
    (hcw : DsCopyWin prog s4 s5) :
    StoredLoopState prog gEnv m0 os0 mE s5.mem s5.os stBid flush ∧
    (∀ sb soff a a', readField? prog.tags mE (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags mE (.ptr sb soff) "z_stream_s" "avail_out" = some a' →
      readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "avail_out" = some a → a < a') := by
  have hp17 := ds_post17_inv h hpf hcw
  obtain ⟨lft0, hleft0, hcase⟩ := hcw
  rcases hcase with ⟨_, rfl⟩ | ⟨hnz0, lft, lenC, m_mc, ob, winBid, sb', stBid', ooff, soff', bks', aO', to', cvA,
      cvT, cvB, hlenC, hsr', hstrm', _, hno', hbks', hao', hmin, hregs5, _, hos5, _, hmm, hrdm, ⟨wT, hT⟩, sh,
      ⟨m3, h3, hmut⟩, hA, hB⟩
  · exact ⟨hL, hlt⟩
  obtain ⟨dw, sb, soff, lftP, len, hv, ss, bks, nO, aO, hsr, hleft, hlen, _, hLft, hlenle, haO, hstrm, hinv, hlib,
    hsbo, hss, hbks, hno, hao, hwr, hdis, hbks0, _, _, _, _, hlvl4, _⟩ := hpf
  obtain ⟨dw', sb'', soff'', _, _, hs4', hstrm4', hinv4', hstrm5, hinv5, _⟩ := hp17
  have edw := ds_dw_unique hinv4'.1 hinv.1 (by
    have := hs4'.symm.trans hsr
    simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
    exact this)
  subst dw'
  have esb := Option.some.inj (hstrm4'.symm.trans hstrm)
  simp only [Val.ptr.injEq] at esb
  obtain ⟨es1, es2⟩ := esb
  subst sb'' soff''
  have est : dw.stBid = stBid := by
    have := hsr.symm.trans hs4
    simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
    exact this
  have e1 : stBid' = dw.stBid := by
    have := hsr'.symm.trans hsr
    simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
    exact this
  subst e1
  have e2 := Option.some.inj (hstrm'.symm.trans hstrm)
  simp only [Val.ptr.injEq] at e2
  obtain ⟨e2a, e2b⟩ := e2
  subst sb' soff'
  have e3 := Option.some.inj (hno.symm.trans hno')
  subst e3
  have e4 := Option.some.inj (hao'.symm.trans hao)
  subst aO'
  have e5 := Option.some.inj (hbks'.symm.trans hbks)
  subst bks'
  have e6 := hlenC.symm.trans hlen
  simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at e6
  subst e6
  have e7 := hleft0.symm.trans hleft
  simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at e7
  subst e7
  obtain ⟨hlibL, dwL, sbL, soffL, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htcL, hinvL, hxL, hpoL, hpdL, htiL, htoL, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol,
    hwrL, hfz, hbsE, hemit, haccL, hmsgE, hporE, hfrE, _, _, hsboL, hdisjO, hinE, hleE, hErrE⟩ := hL
  have edL := ds_dw_unique hinvL.1 hinv.1 (hstd.symm.trans est.symm)
  subst dwL
  have esL := Option.some.inj (hinvL.1.2.2.2.2.2.2.2.1.symm.trans hstrm)
  simp only [Val.ptr.injEq] at esL
  obtain ⟨esL1, esL2⟩ := esL
  subst sbL soffL
  have eo := Option.some.inj (rno.symm.trans hno)
  subst eo
  have eao := Option.some.inj (rao.symm.trans hao)
  subst aOut
  have hltA : aO < aOE := hlt sb soff aO aOE (est ▸ hstrmE) raoE rao
  rw [hos5]
  have hokz := zStreamLayoutOK_of_init h
  have hok := internalStateLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hao32, _⟩ := ds_rf_u32 hokz rfl (by deflate_schema_field_tac) rfl hao
  have hss32 := (ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss).1
  have hobN := hdis ob rfl
  have hob := hobN
  have hsb' := hsbo
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb' hob
  have hsbE : m_mc.blocks sb = s4.mem.blocks sb := hmm.2.1 sb (fun e => hob.2 e.symm)
  have hstE : m_mc.blocks dw.stBid = s4.mem.blocks dw.stBid := hmm.2.1 _ (fun e => hob.1.1 e.symm)
  have hfr : ∀ x, x ≠ dw.stBid → x ≠ sb → x ≠ ob → s5.mem.blocks x = s4.mem.blocks x :=
    fun x a b c => (hmut.2.1 x a).trans ((h3 x b).trans (hmm.2.1 x c))
  have hob5 : s5.mem.blocks ob = m_mc.blocks ob :=
    (hmut.2.1 ob (fun e => hob.1.1 e)).trans (h3 ob (fun e => hob.2 e))
  have hz : ∀ fld, fld ∈ (["next_in", "avail_in", "total_in", "adler", "data_type", "msg"] : List String) →
      readField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" fld =
        readField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" fld := by
    intro fld hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (sh.readField?_unchanged1_of_field rfl (by deflate_schema_field_tac) (by decide)).trans
        (readField?_congr_block _ hsbE)
  have hst5 : ∀ fld, fld ≠ "block_start" → readField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf =>
    (sh.readField?_unchanged2 hcs rfl (by simp [hf])).trans (readField?_congr_block _ hstE)
  have hN5 : ∀ fld, fld ≠ "block_start" → readNatField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" fld =
      readNatField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hst5 fld hf]
  have hI5 : ∀ fld, fld ≠ "block_start" → readIntField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" fld =
      readIntField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?; rw [hst5 fld hf]
  have hzN : ∀ fld, fld ∈ (["next_in", "avail_in", "total_in", "adler", "data_type", "msg"] : List String) →
      readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" fld =
        readNatField? prog.tags s4.mem (.ptr sb soff) "z_stream_s" fld := fun fld hf => by
    unfold readNatField?; rw [hz fld hf]
  have hlftle : lft.toNat ≤ aO := by omega
  have hno5 : readField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "next_out" =
      some (.ptr ob (Int64.ofInt (ooff.toInt + lft.toNat))) :=
    sh.s1.readField?_eq rfl (by deflate_schema_field_tac)
      (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac), fieldVals_set_ne_dw _ _ (by str_ne_tac)];
          exact FieldVals.set_self _ _ _)
  have hao5 : readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "avail_out" = some (aO - lft.toNat) := by
    have hrf := sh.s1.readField?_eq (fld := "avail_out") rfl (by deflate_schema_field_tac)
      (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact FieldVals.set_self _ _ _)
    unfold readNatField?; rw [hrf, hA]; exact congrArg some (ds_bv_sub_le aO lft hao32 hlftle)
  have hto5 : readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "total_out" = some wT.toNat := by
    have hrf := sh.s1.readField?_eq (fld := "total_out") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
    unfold readNatField?; rw [hrf, hT]; rfl
  have hbs5 : readIntField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" "block_start" =
      some (bks + lft.toNat) := by
    have hrf := sh.s2.readField?_eq rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
    unfold readIntField?
    rw [hrf, hB]
    simp only [bind, Option.bind]
    exact congrArg some (ds_bs_val bks lft hbks0 (by omega))
  -- `next_out` block at entry
  have hnOE : PtrBlock nOE = some ob := by
    rcases Nat.lt_or_ge aO aOE with h1 | h1
    · obtain ⟨ob2, ooff2, f1, f2, _, _⟩ := hnol h1
      simp only [Val.ptr.injEq] at f2; obtain ⟨rfl, _⟩ := f2; rw [f1]; rfl
    · rw [← hnoe (by omega)]; rfl
  have hsubO := ds_out_subrange haOle hnoe hnol
  have hsubI := ds_in_subrange haIle hnie hnil
  -- output side
  obtain ⟨_, _, blkO, hpO, hbO, hpermO, hinO⟩ := hwr
  cases hpO
  obtain ⟨hi0, hisz⟩ := inBounds_iff.mp hinO
  have hlim := blkO.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hrel4 : DsOutRel mE s4.mem nOE aOE (.ptr ob ooff) aO :=
    ⟨haOle, fun hh => by omega, hnol⟩
  have hpor45 : PreservesOutsideRange s4.mem s5.mem ob ooff aO :=
    (pres_of_memMut_dr hmm (by omega) (by omega)).trans (ds_por_of_eq hob5)
  have hblkI : ∀ b, PtrBlock nIn = some b → PtrBlock nInE = some b := by
    intro b hb
    rcases Nat.lt_or_ge aIn aInE with h1 | h1
    · obtain ⟨ib, ioff, f1, f2, _⟩ := hnil h1
      rw [f2] at hb; rw [f1]; exact hb
    · rw [← hnie (by omega)]; exact hb
  have hrd5 : Readable s5.mem (.ptr ob ooff) lft.toNat := readable_congr_block hob5 hrdm
  have hout := ds_out_write hrel4 hlftle ⟨ob, ooff, blkO, rfl, hbO, hpermO, hinO⟩ hrd5 hpor45
  obtain ⟨blk5, hb5, hmeta5, _⟩ := hmm.2.2 blkO hbO
  have hto' : (Int64.ofInt (ooff.toInt + (lft.toNat : Int))).toInt = ooff.toInt + lft.toNat :=
    int64_ofInt_toInt (by omega) (by omega)
  have hw5 : Writable s5.mem (.ptr ob (Int64.ofInt (ooff.toInt + lft.toNat))) (aO - lft.toNat) :=
    ⟨ob, _, blk5, rfl, hob5.trans hb5, hmeta5.2.2.1.trans hpermO, inBounds_iff.mpr ⟨by rw [hto']; omega, by
      rw [hto', hmeta5.1]; omega⟩⟩
  -- footprint
  have c4 : DsCanon mE s4.mem s4.os sb soff (fun b => b ∈ dw.ownedList ∨ PtrBlock nOE = some b) := by
    obtain ⟨mr, mb, hle, hsub⟩ := hleE
    exact ds_canon_of_sub hle (fun b h => (hsub b h).elim Or.inl
      (fun h' => Or.inr (h'.elim Or.inl (fun hp => Or.inr hp.2)))) hporE
  have hstS : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have cm : DsCanon s4.mem m_mc s4.os sb soff (fun b => b ∈ dw.ownedList ∨ PtrBlock nOE = some b) :=
    ds_canon_of_sub (LocalEffect.of_memMutRange hmm (by rw [hbO]; rfl))
      (fun b h => by
        rcases h with h | h
        · rw [fw_touches_single h]; exact Or.inr (Or.inr hnOE)
        · exact h.elim)
      (ds_por_of_eq hsbE)
  have c5 := ds_canon_trans (ds_canon_trans c4 cm) (ds_canon_sh2 (Or.inl hstS) sh)
  have hsoff : 0 ≤ soff.toInt := by
    obtain ⟨_, _, blkT, hpT, _, _, hinT, _⟩ := htcL
    cases hpT
    exact (inBounds_iff.mp hinT).1
  have hfoot := ds_foot (aOut := aO - lft.toNat) (aOE := aOE) c5 hinv5 hsoff hsbo
    (fun hh => (ds_or0 hdisjO (by omega)) sb hh (Or.inr rfl)) (by omega)
  -- emission measure
  have hemit5 : (deflateEmitTuple prog.tags s5.mem dw aIn flush.toInt).1 ≤
      (deflateEmitTuple prog.tags s4.mem dw aIn flush.toInt).1 := by
    simp only [deflateEmitTuple]
    rw [hN5 "lookahead" (by decide), hN5 "match_available" (by decide), hI5 "level" (by decide),
      hN5 "strstart" (by decide), hbs5, hlvl4, hss, hbks]
    have hc1 : ((0 : Int) == 0 && decide (0 ≤ bks)) = true := by simp [hbks0]
    have hc2 : ((0 : Int) == 0 && decide (0 ≤ bks + (lft.toNat : Int))) = true := by simp; omega
    simp only [Option.getD_some, hc1, hc2, ↓reduceIte]
    omega
  obtain ⟨ti, hti⟩ := htiL
  have hstrict5 : ∀ sb' soff' a a', readField? prog.tags mE (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb' soff') →
      readNatField? prog.tags mE (.ptr sb' soff') "z_stream_s" "avail_out" = some a' →
      readNatField? prog.tags s5.mem (.ptr sb' soff') "z_stream_s" "avail_out" = some a → a < a' := by
    intro sb' soff' a a' h1 h2 h3
    rw [← est] at h1
    have e := Option.some.inj (h1.symm.trans hstrmE)
    simp only [Val.ptr.injEq] at e
    obtain ⟨e1, e2⟩ := e
    subst sb' soff'
    have ea := Option.some.inj (h2.symm.trans raoE)
    have eb := Option.some.inj (h3.symm.trans hao5)
    subst ea eb
    omega
  refine ⟨⟨sh.libGlobalsOk (ds_lib_memMut hlib hmm ⟨blkO, hbO, hpermO⟩), dw, sb, soff, nInE, aInE, nOE, aOE, nIn, aIn,
    _, _, hstd, hpreE, hstrmE, rniE, raiE, rnoE, raoE, sh.s1.toTypedCell, hinv5, ?_, ?_, ?_,
    ⟨ti, by rw [hzN "total_in" (by simp)]; exact hti⟩, ⟨_, hto5⟩, (hz "next_in" (by simp)).trans rni,
    by rw [hzN "avail_in" (by simp)]; exact rai, hno5, hao5, haIle, hout.1, hnie, fun h1 => ?_, ?_,
    fun h1 => (hout.2.1 h1).1, hout.2.2, Or.inr hw5, fun fld hf => ?_, fun h1 => ?_,
    Nat.le_trans hemit5 hemit, fun hacE => ?_, (hz "msg" (by simp)).trans hmsgE,
    hfoot.1, hfoot.2.1, hfoot.2.2.1, hfoot.2.2.2.1, hsbo, hdisjO, hinE, hfoot.2.2.2.2, fun h0 => by
      have h4 := hErrE h0
      have hne_sb := ds_errno_ne_sb hlibL htcL
      have hne_st := ds_errno_ne_owned hlibL hinvL (b := dw.stBid) (by simp [DeflateWitness.ownedList])
      have hmc : ErrnoReadable m_mc s4.os := h4.step_range hmm.2.1
        (fun blk hb => let ⟨b', h1, _, h2⟩ := hmm.2.2 blk hb; ⟨b', h1, h2⟩) (fun _ => BytesConcAt.of_readable hrdm)
      exact hmc.congr ((hmut.2.1 _ (Ne.symm hne_st)).trans (h3 _ (Ne.symm hne_sb)))⟩, hstrict5⟩
  · obtain ⟨⟨lf, hlf, hne⟩, hsym, bvx, hbvx, hbvx8⟩ := hxL
    exact ⟨⟨lf, by rw [hI5 "last_flush" (by decide)]; exact hlf, hne⟩, by rw [hN5 "sym_next" (by decide)]; exact hsym,
      bvx, by rw [hN5 "bi_valid" (by decide)]; exact hbvx, hbvx8⟩
  · rw [hst5 "pending_out" (by decide)]; exact hpoL
  · rw [hN5 "pending" (by decide)]; exact hpdL
  · obtain ⟨ib, ioff, f1, f2, f3⟩ := hnil h1
    rcases hinE with hE0 | ⟨hdE, hsepE⟩
    · omega
    refine ⟨ib, ioff, f1, f2, ds_readable_of_out_write f3 (by rw [← f1]; exact hsepE) hsubO hpor45
      (fun b hb hbo _ => ?_)⟩
    simp only [PtrBlock, Option.some.injEq] at hb; subst hb
    have hnS := hdE ib (by rw [f1]; rfl)
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnS
    exact hfr ib hnS.1.1 hnS.2 hbo
  · rcases hrdi with h0 | hrd
    · exact Or.inl h0
    rcases Nat.eq_zero_or_pos aIn with h0 | hpos
    · exact Or.inl h0
    right
    rcases hinE with hE0 | ⟨hdE, hsepE⟩
    · omega
    have hsepCur : SeparatedSlices nIn aIn nOE aOE := by
      rcases hsubI with ⟨rfl, rfl⟩ | ⟨ib0, io0, io, hniE, hni, hlo, hhi⟩
      · exact hsepE
      · rw [hni]; rw [hniE] at hsepE
        cases hnOEv : nOE with
        | ptr ob0 oo0 =>
          rw [hnOEv] at hsepE
          exact separatedSlices_subranges' hsepE hlo hhi (Int.le_refl _) (Int.le_refl _)
        | _ => simp [SeparatedSlices]
    refine ds_readable_of_out_write hrd hsepCur hsubO hpor45 (fun b hb hbo _ => ?_)
    have hnS := hdE b (hblkI b hb)
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnS
    exact hfr b hnS.1.1 hnS.2 hbo
  · refine (hst5 fld (fun e => ?_)).trans (hfz fld hf)
    subst e; exact absurd hf (by decide)
  · exfalso
    have := hbsE h1 bks ss hbks hss
    have hz0 : lft0.toNat ≠ 0 := fun h0 => hnz0 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    omega
  · obtain ⟨⟨tin, h1⟩, ⟨tout, h2⟩, ⟨ad, h3'⟩, ⟨dt, h4⟩⟩ := haccL hacE
    exact ⟨⟨tin, by rw [hzN "total_in" (by simp)]; exact h1⟩, ⟨_, hto5⟩,
      ⟨ad, by rw [hzN "adler" (by simp)]; exact h3'⟩,
      ⟨dt, by unfold readIntField? at h4 ⊢; rw [hz "data_type" (by simp)]; exact h4⟩⟩

end Zlib.Proof
