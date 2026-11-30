import Zlib.Proof.Deflate.Stored.Body.B15

/-!
# `deflate_stored` segment 2b-xvi: strict progress of a continuing iteration (`Zlib.Proof.DeflateStoredBodyB16`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_mb_arith (mb pbs ws lb wb : Nat) (hmb : mb = min (pbs - 5) ws) (k1 : 128 ≤ lb)
    (k3 : pbs = 4 * lb) (hpow : ws = 2 ^ wb) (h : 2 ^ 9 ≤ 2 ^ wb) : 0 < mb := by
  subst hmb k3 hpow; omega

/-- `min_block = min(pending_buf_size - 5, w_size) > 0`. -/
theorem ds_mb_pos {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {mb used : BitVec IntKind.u32.bits}
    (hent : DsEntryFacts prog gEnv m0 os0 m os stBid flush mb used) : 0 < mb.toNat := by
  obtain ⟨⟨⟨⟨_, sPtr, fl, strmPtr, sb, soff, dw, _, _, _, _, hargs, hsp, _, _, _, _, hinv, _⟩, _⟩, _⟩, sbE, soffE, pbs, ws, aI,
    _, hpbs, hws, _, hmb, _⟩ := hent
  subst hsp
  have est : dw.stBid = stBid := by
    have := (List.cons.inj hargs).1
    simp only [Val.ptr.injEq, and_true] at this
    exact this.symm
  subst est
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨wb, ws', _, _, _, rws, _, _, h9, _, hpow, _⟩
  rcases hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨lb, pbs', _, _, _, _, _, _, _, _, _, _, _, _, rpbs, _, _, _, _, _, _, _, _, _, _, _, _, k1, _, k3, _⟩
  have e1 := Option.some.inj (hws.symm.trans rws)
  have e2 := Option.some.inj (hpbs.symm.trans rpbs)
  subst e1 e2
  have : 2 ^ 9 ≤ 2 ^ wb := Nat.pow_le_pow_right (by decide) h9
  exact ds_mb_arith _ _ _ _ _ hmb k1 k3 hpow this

/-- A continuing iteration (`last = 0`) strictly decreases the emission measure. -/
theorem ds_strict_s6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {s0 s6 : SymState} {n : Nat}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {mb used : BitVec IntKind.u32.bits}
    {l : BitVec IntKind.i32.bits}
    (hr0 : s0.regs = dsRegs0 stBid flush mb used)
    (hent : DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used)
    (hmid : DsMidB5 prog gEnv m0 os0 s0 n s6)
    (hl6 : s6.regs.lookup "last" = some (.int .i32 l, .int .i32)) (hl0 : l = 0) :
    StoredStrict prog.tags s0.mem s6.mem stBid flush := by
  intro dwS sbS soffS aInE aOE aIn6 aOut6 hdS hstrmS haiE _ hai6 _ _
  have hmbp := ds_mb_pos hent
  obtain ⟨s5, hmid4, hregs6, _, len5, hlen5, hcase6⟩ := hmid
  obtain ⟨s4, hmid3, _, _, lft0, hleft0, hcw⟩ := hmid4
  obtain ⟨hpf, hin, _, _, hs4, hE, _⟩ := ds_postflush_full hr0 hmid3
  have hp17 := ds_post17_inv h hpf ⟨lft0, hleft0, hcw⟩
  obtain ⟨dw, sb, soff, lft, len, hv, ss, bks, nO, aO, hsr, hleft, hlen, _, hL, _, _, hstrm, hinv, _,
    hsbo, hss, hbks, hno, _, _, hdis, hbks0, _, _, _, _, hlvl4, _⟩ := hpf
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
  obtain ⟨nIn, aIn, hni, hai, hlenIn, _⟩ := hin dw sb soff lft len hsr hstrm hinv hleft hlen
  obtain ⟨hlenpos, hstrm0, aIn4, hai4, hEle⟩ := hE dw sb soff len hsr hstrm hlen
  have e4 := Option.some.inj (hai4.symm.trans hai)
  subst aIn4
  have el0 := hleft0.symm.trans hleft
  simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at el0
  subst el0
  have hok := internalStateLayoutOK_of_init h
  have hokz := zStreamLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  have hr54 : ∀ x, x ∉ (["len", "left"] : List String) → s5.regs.lookup x = s4.regs.lookup x := by
    rcases hcw with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hregs5, _⟩
    · exact fun _ _ => rfl
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [hregs5, RegEnv.lookup_set_ne _ _ _ (Ne.symm hx.1), RegEnv.lookup_set_ne _ _ _ (Ne.symm hx.2)]
  have hl4 : s4.regs.lookup "last" = some (.int .i32 l, .int .i32) := by
    rw [← hr54 "last" (by decide), ← hregs6]; exact hl6
  have hlen0 : 0 < len.toNat := by
    rcases hlenpos l hl4 hl0 with h1 | h1 <;> omega
  -- facts at `s5`
  have h5 : ∃ lft' : Nat, lft' = min lft0.toNat len.toNat ∧ len5.toNat = len.toNat - lft' ∧
      readField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aIn ∧
      readIntField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" "block_start" = some (bks + lft') ∧
      (∀ fld, fld ≠ "block_start" → readField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" fld) ∧
      s5.regs.lookup "s" = some (.ptr dw.stBid 0, dsSPtrTy) := by
    rcases hcw with ⟨hz, rfl⟩ | ⟨hnz0, lft', lenC, m_mc, ob, winBid, sb', stBid', ooff, soff', bks', aO', to', cvA,
        cvT, cvB, hlenC, hsr', hstrm', _, hno', hbks', _, hmin, hregs5, _, _, _, hmm, _, _, sh, _, _, hB⟩
    · subst hz
      have e := hlen5.symm.trans hlen
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at e
      subst e
      have h0 : (0 : BitVec IntKind.u32.bits).toNat = 0 := rfl
      exact ⟨0, by rw [h0]; omega, by omega, hstrm, hai, by rw [show bks + ((0 : Nat) : Int) = bks by omega]; exact hbks, fun _ _ => rfl, hsr⟩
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
      have e4' := Option.some.inj (hbks'.symm.trans hbks)
      subst bks'
      have e5 := hlenC.symm.trans hlen
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at e5
      subst e5
      have hob := hdis ob rfl
      simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob
      have hsbE : m_mc.blocks sb = s4.mem.blocks sb := hmm.2.1 sb (fun e => hob.2 e.symm)
      have hstE : m_mc.blocks dw.stBid = s4.mem.blocks dw.stBid := hmm.2.1 _ (fun e => hob.1.1 e.symm)
      have hlen5' : s5.regs.lookup "len" = some (.int .u32 (lenC - lft'), .int .u32) := by
        rw [hregs5]; exact RegEnv.lookup_set_eq _ (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlen)
      have e6 := hlen5.symm.trans hlen5'
      simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at e6
      subst e6
      have hsub : (lenC - lft').toNat = lenC.toNat - lft'.toNat :=
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
      have hss32 := (ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss).1
      refine ⟨lft'.toNat, hmin, hsub, (sh.readField?_unchanged2 hcs rfl (by simp)).trans
        ((readField?_congr_block _ hstE).trans hstrm), ?_, ?_, fun fld hf =>
        (sh.readField?_unchanged2 hcs rfl (by simp [hf])).trans (readField?_congr_block _ hstE), by
        rw [hregs5, RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr⟩
      · unfold readNatField?
        rw [sh.readField?_unchanged1_of_field rfl (by deflate_schema_field_tac) (by decide),
          readField?_congr_block _ hsbE]
        exact hai
      · have hrf := sh.s2.readField?_eq rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
        unfold readIntField?
        rw [hrf, hB]
        simp only [bind, Option.bind]
        exact congrArg some (ds_bs_val bks lft' hbks0 (by omega))
  obtain ⟨lft', hlft', hlen5v, hstrm5, hai5, hbs5, hf5, hsr5⟩ := h5
  rw [← est] at hstrmS
  have esS := Option.some.inj (hstrmS.symm.trans hstrm0)
  simp only [Val.ptr.injEq] at esS
  obtain ⟨esS1, esS2⟩ := esS
  subst sbS soffS
  -- facts at `s6`
  have h6 : ∃ d : Nat, d ≤ aIn ∧ aIn6 = aIn - d ∧ 0 < lft' + d ∧
      (∀ fld, fld ≠ "block_start" → readField? prog.tags s6.mem (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" fld) ∧
      readIntField? prog.tags s6.mem (.ptr dw.stBid 0) "internal_state" "block_start" = some (bks + lft') := by
    rcases hcase6 with ⟨hz6, rfl⟩ | ⟨_, stB, sb2, ob, soff2, ooff, aO2, to2, rv, m_rb, v1, v2, cvA, cvT, hsrB, _,
        hstrm6, hstrm5b, _, _, _, hpo, sh18, _, _⟩
    · have e := Option.some.inj (hai6.symm.trans hai5)
      subst e
      have hl0' : len5.toNat = 0 := by rw [hz6]; rfl
      exact ⟨0, Nat.zero_le _, by omega, by omega, hf5, hbs5⟩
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
      simp only [Val.ptr.injEq] at hsp
      obtain ⟨hsp1, hsp2⟩ := hsp
      subst sbq soffq
      have edq : dwq.stBid = dw.stBid := by
        have := hdwq.1.2.2.1.symm.trans hinv5x.1.2.2.1
        simp only [Option.some.injEq, Val.ptr.injEq, and_true] at this
        exact this
      rw [edq] at hstf
      have hst6 : ∀ fld, readField? prog.tags s6.mem (.ptr dw.stBid 0) "internal_state" fld =
          readField? prog.tags s5.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld =>
        (sh18.readField?_unchanged2 hcs rfl (by simp)).trans (hstf fld)
      have hai6' : readNatField? prog.tags s6.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aI' := by
        unfold readNatField?
        rw [sh18.readField?_unchanged1_of_field rfl (by deflate_schema_field_tac) (by decide)]
        exact haiq'
      have e7 := Option.some.inj (hai6.symm.trans hai6')
      subst e7
      refine ⟨rr.toNat, by omega, by omega, by omega, fun fld hf => (hst6 fld).trans (hf5 fld hf), ?_⟩
      unfold readIntField?; rw [hst6]; exact hbs5
  obtain ⟨d, hd, haI6, hpos, hf6, hbs6⟩ := h6
  have hEle' := hEle aInE haiE
  have hdw : ∀ m a, deflateEmitTuple prog.tags m dwS a flush.toInt = deflateEmitTuple prog.tags m dw a flush.toInt :=
    fun m a => by unfold deflateEmitTuple; rw [hdS, ← est]
  rw [hdw, hdw]
  have hN : ∀ fld, fld ≠ "block_start" →
      readNatField? prog.tags s6.mem (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readNatField?; rw [hf6 fld hf]
  have hI : ∀ fld, fld ≠ "block_start" →
      readIntField? prog.tags s6.mem (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags s4.mem (.ptr dw.stBid 0) "internal_state" fld := fun fld hf => by
    unfold readIntField?; rw [hf6 fld hf]
  simp only [deflateEmitTuple] at hEle' ⊢
  rw [hN "lookahead" (by decide), hN "match_available" (by decide), hI "level" (by decide),
    hN "strstart" (by decide), hbs6, hlvl4, hss]
  rw [hlvl4, hss, hbks] at hEle'
  have hc1 : ((0 : Int) == 0 && decide (0 ≤ bks)) = true := by simp [hbks0]
  have hc2 : ((0 : Int) == 0 && decide (0 ≤ bks + (lft' : Int))) = true := by simp; omega
  simp only [Option.getD_some, hc1, hc2, ↓reduceIte] at hEle' ⊢
  omega

/-- Obligation (segment 2b-xvii): `StoredLoopState` (loop entry → end of the iteration) after statement 18. -/
def DsIterLoopVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) : Prop :=
  ∀ (s0 s6 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsMidB5 prog gEnv m0 os0 s0 n s6 →
    StoredLoopState prog gEnv m0 os0 s0.mem s6.mem s6.os stBid flush

theorem dsIterStateVC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} (hL : DsIterLoopVC h) : DsIterStateVC h := by
  intro s0 s6 n stBid flush mb used l hr0 hs0 hent hmid hl
  exact ⟨hL s0 s6 n stBid flush mb used hr0 hs0 hent hmid, fun h0 => ds_strict_s6 h hr0 hent hmid hl h0⟩

end Zlib.Proof
