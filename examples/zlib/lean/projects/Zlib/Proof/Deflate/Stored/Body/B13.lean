import Zlib.Proof.Deflate.Stored.Body.B12

/-!
# `deflate_stored` segment 2b-xiii: the loop measure drops (`Zlib.Proof.DeflateStoredBodyB13`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem ds_meas_of {tags : TypeEnv} {s : SymState} {stB sb : BlockId} {soff : Int64} {a : Nat}
    (hs : s.regs.lookup "s" = some (.ptr stB 0, dsSPtrTy))
    (hst : readField? tags s.mem (.ptr stB 0) "internal_state" "strm" = some (.ptr sb soff))
    (ha : readNatField? tags s.mem (.ptr sb soff) "z_stream_s" "avail_out" = some a) :
    storedLoopMeas tags s = a := by
  unfold storedLoopMeas; rw [hs]; dsimp only; rw [hst]; dsimp only; rw [ha]; rfl

theorem ds_bv_sub_le (a : Nat) (x : BitVec IntKind.u32.bits) (ha : a < 2 ^ 32) (hx : x.toNat ≤ a) :
    (BitVec.ofNat IntKind.u32.bits a - x).toNat = a - x.toNat := by
  have h32 : a < 2 ^ IntKind.u32.bits := ha
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]

/-- After statement 17 the measure is still below the loop-head value. -/
theorem ds_meas_s5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {s0 s5 : SymState} {n : Nat}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {mb used : BitVec IntKind.u32.bits}
    (hr0 : s0.regs = dsRegs0 stBid flush mb used) (hmid : DsMidB4 prog gEnv m0 os0 s0 n s5) :
    storedLoopMeas prog.tags s5 < n := by
  obtain ⟨s4, hmid3, _, _, hcw⟩ := hmid
  obtain ⟨hpf, _, hm4, _⟩ := ds_postflush_full hr0 hmid3
  have hpf' := hpf
  obtain ⟨dw, sb, soff, lft, len, hv, _, _, nO, aO, hsr, hleft, hlen, _, _, hlenle, haO, hstrm, hinv, _,
    _, _, _, hno, hao, _, _, _, _, _, _, _, _, _⟩ := hpf'
  have hm4' := ds_meas_of hsr hstrm hao
  rw [hm4'] at hm4
  obtain ⟨dw', sb', soff', _, _, hs4', hstrm4', hinv4', hstrm5, _, _⟩ := ds_post17_inv h hpf hcw
  have est : dw'.stBid = dw.stBid := by
    have := hs4'.symm.trans hsr
    simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
    exact this
  have edw := ds_dw_unique hinv4'.1 hinv.1 est
  subst edw
  have esb := Option.some.inj (hstrm4'.symm.trans hstrm)
  simp only [Val.ptr.injEq] at esb
  obtain ⟨es1, es2⟩ := esb
  subst sb' soff'
  obtain ⟨lft0, hleft0, hcase⟩ := hcw
  rcases hcase with ⟨_, rfl⟩ | ⟨_, lft', lenC, _, ob', _, sb', stBid', ooff', soff', _, aO', _, cvA, _, _, hlenC,
      hsr', hstrm', _, _, _, hao', hmin, hregs5, _, _, _, _, _, _, sh, _, hA, _⟩
  · rw [hm4']; exact hm4
  · have e1 : stBid' = dw'.stBid := by
      have := hsr'.symm.trans hsr
      simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
      exact this
    subst e1
    have e2 := Option.some.inj (hstrm'.symm.trans hstrm)
    simp only [Val.ptr.injEq] at e2
    obtain ⟨e2a, e2b⟩ := e2
    subst sb' soff'
    have e4 := Option.some.inj (hao'.symm.trans hao)
    subst aO'
    have el := hleft0.symm.trans hleft
    simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at el
    subst el
    have e5 := hlenC.symm.trans hlen
    simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at e5
    subst e5
    have hokz := zStreamLayoutOK_of_init h
    obtain ⟨hao32, _⟩ := ds_rf_u32 hokz rfl (by deflate_schema_field_tac) rfl hao
    have hsr5 : s5.regs.lookup "s" = some (.ptr dw'.stBid 0, dsSPtrTy) := by
      rw [hregs5, RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr
    have hrf := sh.s1.readField?_eq (fld := "avail_out") rfl (by deflate_schema_field_tac)
      (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact FieldVals.set_self _ _ _)
    have hao5 : readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "avail_out" = some (aO - lft'.toNat) := by
      unfold readNatField?; rw [hrf, hA]; exact congrArg some (ds_bv_sub_le aO lft' hao32 (by omega))
    rw [ds_meas_of hsr5 hstrm5 hao5]
    omega

/-- After statement 18 the measure is still below the loop-head value. -/
theorem ds_meas_s6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {s0 s6 : SymState} {n : Nat}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {mb used : BitVec IntKind.u32.bits}
    (hr0 : s0.regs = dsRegs0 stBid flush mb used) (hmid : DsMidB5 prog gEnv m0 os0 s0 n s6) :
    storedLoopMeas prog.tags s6 < n := by
  obtain ⟨s5, hmid4, hregs6, _, len, _, hcase⟩ := hmid
  have hm5 := ds_meas_s5 h hr0 hmid4
  rcases hcase with ⟨_, rfl⟩ | ⟨_, stB, sb, ob, soff, ooff, aO, _, _, _, v1, _, cvA, cvT, hsr, hpre, hstrm6, hstrm,
      _, hao, _, _, sh, _, hA, _⟩
  · exact hm5
  · obtain ⟨dwP, sbP, _, soffP, _, aOP, _, _, hdst, _, _, hstrmP, _, _, _, haoP, hlenO, _⟩ := hpre
    subst hdst
    have e1 := Option.some.inj (hstrmP.symm.trans hstrm)
    simp only [Val.ptr.injEq] at e1
    obtain ⟨e1a, e1b⟩ := e1
    subst sbP soffP
    have e2 := Option.some.inj (haoP.symm.trans hao)
    subst aOP
    rw [ds_meas_of hsr hstrm hao] at hm5
    have hokz := zStreamLayoutOK_of_init h
    obtain ⟨hao32, _⟩ := ds_rf_u32 hokz rfl (by deflate_schema_field_tac) rfl hao
    have hrf := sh.s1.readField?_eq (fld := "avail_out") rfl (by deflate_schema_field_tac)
      (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact FieldVals.set_self _ _ _)
    have hao6 : readNatField? prog.tags s6.mem (.ptr sb soff) "z_stream_s" "avail_out" = some (aO - len.toNat) := by
      unfold readNatField?; rw [hrf, hA]; exact congrArg some (ds_bv_sub_le aO len hao32 hlenO)
    rw [ds_meas_of (by rw [hregs6]; exact hsr) hstrm6 hao6]
    omega

end Zlib.Proof
