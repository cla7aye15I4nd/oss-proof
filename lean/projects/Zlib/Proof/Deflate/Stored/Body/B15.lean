import Zlib.Proof.Deflate.Stored.Body.B14

/-!
# `deflate_stored` segment 2b-xv: `StoredLastFacts` after the final iteration (`Zlib.Proof.DeflateStoredBodyB15`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- Obligation (segment 2b-xvi): loop state and strict progress after statement 18. -/
def DsIterStateVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) : Prop :=
  ∀ (s0 s6 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits) (l : BitVec IntKind.i32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsMidB5 prog gEnv m0 os0 s0 n s6 →
    s6.regs.lookup "last" = some (.int .i32 l, .int .i32) →
    StoredLoopState prog gEnv m0 os0 s0.mem s6.mem s6.os stBid flush ∧
    (l = 0 → StoredStrict prog.tags s0.mem s6.mem stBid flush)

theorem ds_last_s6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {s0 s6 : SymState} {n : Nat}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {mb used : BitVec IntKind.u32.bits}
    {l : BitVec IntKind.i32.bits}
    (hr0 : s0.regs = dsRegs0 stBid flush mb used) (hmid : DsMidB5 prog gEnv m0 os0 s0 n s6)
    (hl6 : s6.regs.lookup "last" = some (.int .i32 l, .int .i32)) (h1 : l = 1) :
    StoredLastFacts prog.tags s6.mem stBid flush := by
  obtain ⟨s5, hmid4, hregs6, _, len5, hlen5, hcase6⟩ := hmid
  obtain ⟨s4, hmid3, _, _, lft0, hleft0, hcw⟩ := hmid4
  obtain ⟨hpf, hin, _, hfl4, hs4, _⟩ := ds_postflush_full hr0 hmid3
  have hp17 := ds_post17_inv h hpf ⟨lft0, hleft0, hcw⟩
  obtain ⟨dw, sb, soff, lft, len, hv, ss, bks, nO, aO, hsr, hleft, hlen, _, hL, _, _, hstrm, hinv, _,
    hsbo, hss, hbks, hno, _, _, hdis, hbks0, _, _, _, _, _, _⟩ := hpf
  have est : dw.stBid = stBid := by
    have := hsr.symm.trans hs4
    simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
    exact this
  obtain ⟨dw', sb', soff', _, _, hs4', hstrm4', hinv4', hstrm5x, hinv5x, _⟩ := hp17
  have edw := ds_dw_unique hinv4'.1 hinv.1 (by
    have := hs4'.symm.trans hsr
    simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
    exact this)
  subst dw'
  have esb := Option.some.inj (hstrm4'.symm.trans hstrm)
  simp only [Val.ptr.injEq] at esb
  obtain ⟨es1, es2⟩ := esb
  subst sb' soff'
  obtain ⟨nIn, aIn, hni, hai, hlenIn, _, _, _, hlastC⟩ := hin dw sb soff lft len hsr hstrm hinv hleft hlen
  have el0 := hleft0.symm.trans hleft
  simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at el0
  subst el0
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  -- registers `last`, `len`/`left` aside, agree with `s4`
  have hr54 : ∀ x, x ∉ (["len", "left"] : List String) → s5.regs.lookup x = s4.regs.lookup x := by
    rcases hcw with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hregs5, _⟩
    · exact fun _ _ => rfl
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [hregs5, RegEnv.lookup_set_ne _ _ _ (Ne.symm hx.1), RegEnv.lookup_set_ne _ _ _ (Ne.symm hx.2)]
  have hl4 : s4.regs.lookup "last" = some (.int .i32 l, .int .i32) := by
    rw [← hr54 "last" (by decide), ← hregs6]; exact hl6
  obtain ⟨hfl, hle, hda⟩ := hlastC l flush hl4 hfl4 h1
  -- facts at `s5`
  have h5 : readField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aIn ∧
      s5.regs.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) ∧ len5.toNat = aIn ∧
      (∀ bks' ss', readIntField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" "block_start" = some bks' →
        readNatField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" "strstart" = some ss' → bks' = ss') ∧
      DeflateStateInv prog.tags gEnv s5.mem (.ptr sb soff) dw := by
    rcases hcw with ⟨hz, rfl⟩ | ⟨hnz0, lft', lenC, m_mc, ob, winBid, sb', stBid', ooff, soff', bks', aO', to', cvA,
        cvT, cvB, hlenC, hsr', hstrm', _, hno', hbks', _, hmin, hregs5, _, _, _, hmm, _, _, sh, _, _, hB⟩
    · subst hz
      have e := hlen5.symm.trans hlen
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at e
      subst e
      have h0 : (0 : BitVec IntKind.u32.bits).toNat = 0 := rfl
      refine ⟨hstrm, hai, hsr, by omega, fun bks' ss' hb hs => ?_, hinv5x⟩
      have e1 := Option.some.inj (hb.symm.trans hbks)
      have e2 := Option.some.inj (hs.symm.trans hss)
      subst e1 e2
      omega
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
      subst e3
      have e4 := Option.some.inj (hbks'.symm.trans hbks)
      subst bks'
      have e5 := hlenC.symm.trans hlen
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at e5
      subst e5
      have hob := hdis ob rfl
      simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob
      have hsbE : m_mc.blocks sb = s4.mem.blocks sb := hmm.2.1 sb (fun e => hob.2 e.symm)
      have hstE : m_mc.blocks dw.stBid = s4.mem.blocks dw.stBid := hmm.2.1 _ (fun e => hob.1.1 e.symm)
      have hlft : lft'.toNat = lft0.toNat := by omega
      have hlen5' : s5.regs.lookup "len" = some (.int .u32 (lenC - lft'), .int .u32) := by
        rw [hregs5]; exact RegEnv.lookup_set_eq _ (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlen)
      have e6 := hlen5.symm.trans hlen5'
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at e6
      subst e6
      have hsub : (lenC - lft').toNat = lenC.toNat - lft'.toNat :=
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
      have hss32 := (ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss).1
      have hbs5 : readIntField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" "block_start" =
          some (bks + lft'.toNat) := by
        have hrf := sh.s2.readField?_eq rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
        unfold readIntField?
        rw [hrf, hB]
        simp only [bind, Option.bind]
        exact congrArg some (ds_bs_val bks lft' hbks0 (by omega))
      have hss5 : readNatField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" "strstart" = some ss := by
        unfold readNatField?
        rw [sh.readField?_unchanged2 hcs rfl (by simp), readField?_congr_block _ hstE]; exact hss
      have hstrm5 : readField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) :=
        (sh.readField?_unchanged2 hcs rfl (by simp)).trans ((readField?_congr_block _ hstE).trans hstrm)
      have hai5 : readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aIn := by
        unfold readNatField?
        rw [sh.readField?_unchanged1_of_field rfl (by deflate_schema_field_tac) (by decide),
          readField?_congr_block _ hsbE]
        exact hai
      exact ⟨hstrm5, hai5, by rw [hregs5, RegEnv.lookup_set_ne _ _ _ (by decide),
        RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr, by omega,
        fun bks' ss' hb hs => by
          have e1 := Option.some.inj (hb.symm.trans hbs5)
          have e2 := Option.some.inj (hs.symm.trans hss5)
          subst e1 e2; omega, hinv5x⟩
  obtain ⟨hstrm5, hai5, hsr5, hlenai, hbs5, hinv5'⟩ := h5
  subst est
  rcases hcase6 with ⟨hz6, rfl⟩ | ⟨_, stB, sb2, ob, soff2, ooff, aO2, to2, rv, m_rb, v1, v2, cvA, cvT, hsrB, _,
      hstrm6, hstrm5b, _, _, _, hpo, sh18, _, _⟩
  · have h0 : aIn = 0 := by rw [← hlenai, hz6]; rfl
    subst h0
    exact ⟨hfl, sb, soff, hstrm5, hai5, hbs5⟩
  · have e1 : stB = dw.stBid := by
      have := hsrB.symm.trans hsr5
      simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
      exact this
    subst e1
    have e2 := Option.some.inj (hstrm5b.symm.trans hstrm5)
    simp only [Val.ptr.injEq] at e2
    obtain ⟨e2a, e2b⟩ := e2
    subst sb2 soff2
    obtain ⟨⟨_, _, strmP, bufP, sz, sbq, soffq, dwq, nI, nI', aI, aI', rr, hargs, hsp, hdwq, _, _, _, _, hstf, _,
      haiq, _, haiq', _, hrmin, hav', _⟩, _⟩ := hpo
    injection hargs with e1 t1; injection t1 with e2 t2; injection t2 with e3 _
    subst e1 e2
    have e3'' := eq_of_heq (Val.int.inj e3).2
    subst e3''
    have eai := Option.some.inj (haiq.symm.trans hai5)
    subst aI
    have hrr : rr.toNat = aIn := by rw [hrmin]; omega
    have hav0 : aI' = 0 := by omega
    subst hav0
    simp only [Val.ptr.injEq] at hsp
    obtain ⟨hsp1, hsp2⟩ := hsp
    subst sbq soffq
    have edq : dwq.stBid = dw.stBid := by
      have := hdwq.1.2.2.1.symm.trans hinv5'.1.2.2.1
      simp only [Option.some.injEq, Val.ptr.injEq, and_true] at this
      exact this
    rw [edq] at hstf
    have hcs := internalStateSchemaComplete_of_init h
    have hst6 : ∀ fld, readField? prog.tags s6.mem (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld =>
      (sh18.readField?_unchanged2 hcs rfl (by simp)).trans (hstf fld)
    have hai6 : readNatField? prog.tags s6.mem (.ptr sb soff) "z_stream_s" "avail_in" = some 0 := by
      unfold readNatField?
      rw [sh18.readField?_unchanged1_of_field rfl (by deflate_schema_field_tac) (by decide)]
      exact haiq'
    refine ⟨hfl, sb, soff, hstrm6, hai6, fun bks' ss' hb hs => hbs5 bks' ss' ?_ ?_⟩
    · unfold readIntField? at hb ⊢; rw [← hst6]; exact hb
    · unfold readNatField? at hs ⊢; rw [← hst6]; exact hs

theorem dsIterMemVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} (hS : DsIterStateVC h) : DsIterMemVC h := by
  intro s0 s6 n stBid flush mb used l hr0 hs0 hent hmid hl
  obtain ⟨hst, hstr⟩ := hS s0 s6 n stBid flush mb used l hr0 hs0 hent hmid hl
  exact ⟨hst, hstr, fun h1 => ds_last_s6 h hr0 hmid hl h1⟩

end Zlib.Proof
