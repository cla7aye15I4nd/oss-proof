import Zlib.Proof.Deflate.Stored.Body.B16

/-!
# `deflate_stored`: footprint of one whole loop iteration (`Zlib.Proof.DeflateStoredIterB`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_canon_refl (m : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (S : BlockId → Prop) :
    DsCanon m m os sb soff S :=
  ds_canon (LocalEffect.refl m os) (fun _ _ _ _ => rfl) (PreservesOutsideRange.refl m sb soff 112)

theorem ds_canon_sh2 {tags : TypeEnv} {mI m : Mem} {os : OSState} {sb stB : BlockId} {soff : Int64}
    {v1 v2 : FieldVals} {w1 w2 : List String} {S : BlockId → Prop} (hst : S stB)
    (sh : SymHeap2 tags mI os m os sb soff zStreamSchema v1 w1 stB 0 internalStateSchema v2 w2) :
    DsCanon mI m os sb soff S := by
  have hpor : PreservesOutsideRange mI m sb soff 112 := sh.preservesOutsideRange1
  refine ds_canon_of_sub sh.eff (fun b h => ?_) hpor
  rcases h with ⟨r, hr, hrb⟩ | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Or.inl hrb.symm
    · rw [← hrb]; exact Or.inr hst
  · exact h.elim

/-- Loop entry → end of the iteration, canonical footprint. -/
theorem ds_iter_canon {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {s0 s6 : SymState} {n : Nat}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {mb used : BitVec IntKind.u32.bits}
    (hr0 : s0.regs = dsRegs0 stBid flush mb used)
    (hent : DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used)
    (hmid : DsMidB5 prog gEnv m0 os0 s0 n s6) :
    ∃ (dw : DeflateWitness) (sb : BlockId) (soff : Int64) (nOE : Val), dw.stBid = stBid ∧
      readField? prog.tags s0.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      readField? prog.tags s0.mem (.ptr sb soff) "z_stream_s" "next_out" = some nOE ∧
      DsCanon s0.mem s6.mem s6.os sb soff (fun b => b ∈ dw.ownedList ∨ PtrBlock nOE = some b) := by
  obtain ⟨s5, hmid4, hregs6, _, len5, hlen5, hcase6⟩ := hmid
  obtain ⟨s4, hmid3, _, _, lft0, hleft0, hcw⟩ := hmid4
  obtain ⟨hpf, _, _, _, hs4, hE, hC, _⟩ := ds_postflush_full hr0 hmid3
  obtain ⟨dw, sb, soff, lft, len, hv, ss, bks, nO, aO, hsr, hleft, hlen, _, _, _, _, hstrm, hinv, _, hsbo, _, _, hno,
    _, hwr, hdis, _⟩ := hpf
  have est : dw.stBid = stBid := by
    have := hsr.symm.trans hs4
    simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
    exact this
  obtain ⟨_, hstrm0, _⟩ := hE dw sb soff len hsr hstrm hlen
  -- `next_out` at loop entry
  obtain ⟨⟨⟨⟨_, sPtr, fl, strmPtr, sbP, soffP, dwP, _, nOP, _, _, hargsP, hspP, hstrmP, _, _, _, hinvP, _, _, _, _, _, _, _, _, _, _, _, _, r_noP,
    _⟩, _⟩, _⟩, _⟩ := hent
  subst hstrmP hspP
  have eP : dwP.stBid = stBid := by
    have := (List.cons.inj hargsP).1
    simp only [Val.ptr.injEq, and_true] at this
    exact this.symm
  have esP := Option.some.inj (hinvP.1.2.2.2.2.2.2.2.1.symm.trans (by rw [eP, ← est]; exact hstrm0))
  simp only [Val.ptr.injEq] at esP
  obtain ⟨esP1, esP2⟩ := esP
  subst sbP soffP
  obtain ⟨c4, hblk4⟩ := hC dw sb soff nOP hsr hstrm hinv r_noP
  obtain ⟨ob, ooff, blkO, rfl, hbO, _, _⟩ := hwr
  have hobS : PtrBlock nOP = some ob := (hblk4 _ hno).symm
  have hob := hdis ob rfl
  have hsb' := hsbo
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb' hob
  have hstS : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  -- statement 17
  have h5 : DsCanon s4.mem s5.mem s4.os sb soff (fun b => b ∈ dw.ownedList ∨ PtrBlock nOP = some b) ∧
      s5.os = s4.os ∧ s5.regs.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) ∧
      readField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      ∃ ooff5, readField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "next_out" = some (.ptr ob ooff5) := by
    rcases hcw with ⟨_, rfl⟩ | ⟨_, lft', lenC, m_mc, ob', winBid, sb', stBid', ooff', soff', bks', aO', to', cvA,
        cvT, cvB, hlenC, hsr', hstrm', _, hno', _, _, _, hregs5, _, hos5, _, hmm, _, _, sh, _, _, _⟩
    · exact ⟨ds_canon_refl _ _ _ _ _, rfl, hsr, hstrm, _, hno⟩
    · have e1 : stBid' = dw.stBid := by
        have := hsr'.symm.trans hsr
        simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
        exact this
      subst e1
      have e2 := Option.some.inj (hstrm'.symm.trans hstrm)
      simp only [Val.ptr.injEq] at e2
      obtain ⟨e2a, e2b⟩ := e2
      subst sb' soff'
      have e3 := Option.some.inj (hno'.symm.trans hno)
      simp only [Val.ptr.injEq] at e3
      obtain ⟨e3a, e3b⟩ := e3
      subst ob' ooff'
      have hcs := internalStateSchemaComplete_of_init h
      have cm : DsCanon s4.mem m_mc s4.os sb soff (fun b => b ∈ dw.ownedList ∨ PtrBlock nOP = some b) :=
        ds_canon_of_sub (LocalEffect.of_memMutRange hmm (by rw [hbO]; rfl))
          (fun b h => by
            rcases h with h | h
            · rw [fw_touches_single h]; exact Or.inr (Or.inr hobS)
            · exact h.elim)
          (ds_por_of_eq (hmm.2.1 sb (fun e => hob.2 e.symm)))
      refine ⟨ds_canon_trans cm (ds_canon_sh2 (Or.inl hstS) sh), hos5, ?_, ?_, _,
        sh.s1.readField?_eq rfl (by deflate_schema_field_tac)
          (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac), fieldVals_set_ne_dw _ _ (by str_ne_tac)];
              exact FieldVals.set_self _ _ _)⟩
      · rw [hregs5, RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr
      · exact (sh.readField?_unchanged2 hcs rfl (by simp)).trans
          ((readField?_congr_block _ (hmm.2.1 _ (fun e => hob.1.1 e.symm))).trans hstrm)
  obtain ⟨c5, hos5, hsr5, hstrm5, ooff5, hno5⟩ := h5
  -- statement 18
  have h6 : DsCanon s5.mem s6.mem s4.os sb soff (fun b => b ∈ dw.ownedList ∨ PtrBlock nOP = some b) ∧
      s6.os = s4.os := by
    rcases hcase6 with ⟨_, rfl⟩ | ⟨_, stB, sb2, ob2, soff2, ooff2, aO2, to2, rv, m_rb, v1, v2, cvA, cvT, hsrB, _,
        _, hstrm5b, hno5b, _, _, hpo, sh18, _, _⟩
    · exact ⟨hos5 ▸ ds_canon_refl _ _ _ _ _, hos5⟩
    · have e1 : stB = dw.stBid := by
        have := hsrB.symm.trans hsr5
        simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
        exact this
      subst e1
      have e2 := Option.some.inj (hstrm5b.symm.trans hstrm5)
      simp only [Val.ptr.injEq] at e2
      obtain ⟨e2a, e2b⟩ := e2
      subst sb2 soff2
      have e3 := Option.some.inj (hno5b.symm.trans hno5)
      simp only [Val.ptr.injEq] at e3
      obtain ⟨e3a, e3b⟩ := e3
      subst ob2 ooff2
      have hpo' := hpo
      obtain ⟨⟨hos6, _, strmQ, bufQ, szQ, sbq, soffq, _, _, _, _, _, _, hargsq, hspq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpres, _⟩, sbR, soffR, bufR, sizeR, aIR, mrR, mbR, hargsR, _, hleR, hsubR⟩ := hpo'
      injection hargsR with eR1 tR1; injection tR1 with eR2 _
      have eR1' := eR1
      simp only [Val.ptr.injEq] at eR1'
      obtain ⟨eR1a, eR1b⟩ := eR1'
      subst sbR soffR eR2
      injection hargsq with eq1 _
      subst eq1
      simp only [Val.ptr.injEq] at hspq
      obtain ⟨hq1, hq2⟩ := hspq
      subst sbq soffq
      rw [hos6, hos5] at hleR
      have cr : DsCanon s5.mem m_rb s4.os sb soff (fun b => b ∈ dw.ownedList ∨ PtrBlock nOP = some b) :=
        ds_canon_of_sub hleR (fun b h => by
          rcases hsubR b h with h1 | ⟨_, h1⟩
          · exact Or.inl h1
          · simp only [PtrBlock, Option.some.injEq] at h1
            subst h1; exact Or.inr (Or.inr hobS)) hpres
      rw [hos6, hos5] at sh18
      exact ⟨ds_canon_trans cr (ds_canon_sh2 (Or.inl hstS) sh18), hos6.trans hos5⟩
  obtain ⟨c6, hos6⟩ := h6
  refine ⟨dw, sb, soff, nOP, est, hstrm0, r_noP, ?_⟩
  rw [hos6]
  exact ds_canon_trans (ds_canon_trans c4 c5) c6

end Zlib.Proof
