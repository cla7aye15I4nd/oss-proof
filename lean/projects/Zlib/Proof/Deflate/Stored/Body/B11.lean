import Zlib.Proof.Deflate.Stored.Body.B10

/-!
# `deflate_stored` segment 2b-xi: statement 18 wrapper (`Zlib.Proof.DeflateStoredBodyB11`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- Facts at the post-17 state needed for `read_buf(s->strm, s->strm->next_out, len)`. -/
def DsS18Pre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s5 : SymState) (stBid : BlockId)
    (len : BitVec IntKind.u32.bits) : Prop :=
  ∃ (dw : DeflateWitness) (sb ob : BlockId) (soff ooff : Int64) (aO to_ ai : Nat),
    dw.stBid = stBid ∧ sb ∉ dw.ownedList ∧ ¬ (ob ∈ dw.ownedList ∨ ob = sb) ∧
    readField? prog.tags s5.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    DeflateStateInv prog.tags gEnv s5.mem (.ptr sb soff) dw ∧
    TypedCell prog.tags s5.mem (.ptr sb soff) (.structTy "z_stream_s") ∧
    readField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "next_out" = some (.ptr ob ooff) ∧
    readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧ len.toNat ≤ aO ∧
    readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "total_out" = some to_ ∧
    readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "avail_in" = some ai ∧ len.toNat ≤ ai ∧
    ReadBufPre prog gEnv m0 os0 s5.mem s5.os [.ptr sb soff, .ptr ob ooff, .int .u32 len]

/-- Obligation: `ReadBufPre` (and the surrounding facts) at the post-17 state when `len ≠ 0`. -/
def DsReadPreVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) : Prop :=
  ∀ (s0 s5 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used len : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsMidB4 prog gEnv m0 os0 s0 n s5 →
    s5.regs.lookup "len" = some (.int .u32 len, .int .u32) → len ≠ 0 →
    ∃ stB, s5.regs.lookup "s" = some (.ptr stB 0, dsSPtrTy) ∧ DsS18Pre prog gEnv m0 os0 s5 stB len

/-- State after statement 18. -/
def DsMidB5 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (s6 : SymState) : Prop :=
  ∃ s5 : SymState, DsMidB4 prog gEnv m0 os0 s0 n s5 ∧ s6.regs = s5.regs ∧ s6.stack = s5.stack ∧
    ∃ len : BitVec IntKind.u32.bits, s5.regs.lookup "len" = some (.int .u32 len, .int .u32) ∧
    ((len = 0 ∧ s6 = s5) ∨
     (len ≠ 0 ∧ ∃ (stB sb ob : BlockId) (soff ooff : Int64) (aO to_ : Nat) (rv : Val) (m_rb : Mem)
        (v1 v2 : FieldVals) (cvA cvT : Val),
        s5.regs.lookup "s" = some (.ptr stB 0, dsSPtrTy) ∧ DsS18Pre prog gEnv m0 os0 s5 stB len ∧
        readField? prog.tags s6.mem (.ptr stB 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readField? prog.tags s5.mem (.ptr stB 0) "internal_state" "strm" = some (.ptr sb soff) ∧
        readField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "next_out" = some (.ptr ob ooff) ∧
        readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "avail_out" = some aO ∧
        readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "total_out" = some to_ ∧
        FrozenReadBufPost prog gEnv m0 os0 s5.mem s5.os [.ptr sb soff, .ptr ob ooff, .int .u32 len] rv m_rb s6.os ∧
        SymHeap2 prog.tags m_rb s6.os s6.mem s6.os sb soff zStreamSchema
          (((v1.set "next_out" (.ptr ob (Int64.ofInt (ooff.toInt + len.toNat)))).set "avail_out" cvA).set
            "total_out" cvT) ["total_out", "avail_out", "next_out"]
          stB 0 internalStateSchema v2 [] ∧
        (∀ x, x ≠ sb → s6.mem.blocks x = m_rb.blocks x) ∧
        cvA = .int .u32 (BitVec.ofNat IntKind.u32.bits aO - len) ∧ (∃ w, cvT = .int .u64 w)))

/-- Obligation (segment 2b-xii): `StoredIterEnd` after statement 18. -/
def DsBodyB6VC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) : Prop :=
  ∀ (s0 s6 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsMidB5 prog gEnv m0 os0 s0 n s6 → StoredIterEnd prog gEnv m0 os0 s0 n s6

theorem ds_midB4_regs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 s5 : SymState} {n : Nat}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {mb used : BitVec IntKind.u32.bits}
    (hr0 : s0.regs = dsRegs0 stBid flush mb used) (hs0 : s0.stack = [])
    (hmid : DsMidB4 prog gEnv m0 os0 s0 n s5) :
    s5.stack = [] ∧ s5.regs.lookup "read_buf" = none ∧
    ∃ len : BitVec IntKind.u32.bits, s5.regs.lookup "len" = some (.int .u32 len, .int .u32) := by
  obtain ⟨s4, hmid3, _, hst5, lft0, hleft, hcase⟩ := hmid
  have hst4 := ds_stack_nil_B3 hs0 hmid3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlen4, _⟩ := ds_postflush hr0 hmid3
  obtain ⟨s3, ⟨s2, ⟨sh, ⟨_, _, hregsA, _⟩, hr2, _⟩, hr3, _⟩, hr4, _⟩ := hmid3
  have hrb4 : s4.regs.lookup "read_buf" = none := by
    rw [hr4, hr3, hr2, hregsA _ (by decide), hr0]; rfl
  rcases hcase with ⟨_, rfl⟩ | ⟨_, lft, len, _, _, _, _, _, _, _, _, _, _, _, _, _, hlen, _, _, _, _, _, _, _,
      hregs5, _⟩
  · exact ⟨hst4, hrb4, _, hlen4⟩
  · refine ⟨hst5.trans hst4, ?_, len - lft, ?_⟩
    · rw [hregs5, RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hrb4
    · rw [hregs5]
      exact RegEnv.lookup_set_eq _ (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlen)

theorem dsBodyB5VC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hRP : DsReadPreVC h) (hB6 : DsBodyB6VC h) : DsBodyB5VC h userExt := by
  intro K s0 s5 n stBid flush mb used hr0 hs0 hent hmid hN hR
  obtain ⟨hstk5, hrb5, len, hlen⟩ := ds_midB4_regs hr0 hs0 hmid
  have hdone : ∀ s6, DsMidB5 prog gEnv m0 os0 s0 n s6 → s6.regs.length = s5.regs.length →
      s6.stack.length = s5.stack.length → K.normal s6 := fun s6 hm h1 h2 =>
    hN s6 (by simpa using h1) (by simpa using h2) (hB6 s0 s6 n stBid flush mb used hr0 hs0 hent hm)
  obtain ⟨r, stk, m, os⟩ := s5
  simp only at hstk5 hrb5 hlen
  subst hstk5
  rw [vcStmtListGen_singleton_mk, dsS18_eq, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v t s' mv' mh' ⟨hs, hmv, hmh, hv', ht⟩ => ?_)
    (dsEval_var_mk (prog := prog) (cfg := zlibPointerConfig) (contracts := (dsSpecs h userExt).toContracts)
      (baseEnv := gEnv) (stk := []) (m := m) (os := os) hlen rfl Val.noConfusion)
  subst hs hmv hmh hv' ht
  unfold vcBranch vcTruthy
  refine ⟨fun hnz => ?_, fun hz => ?_⟩
  · have hnz' : len ≠ 0 := hnz
    obtain ⟨stB, hsr, hpre⟩ := hRP s0 _ n stBid flush mb used len hr0 hs0 hent hmid hlen hnz'
    have hpre' := hpre
    obtain ⟨dw, sb, ob, soff, ooff, aO, to_, ai, hdst, hsbo, hob, hstrm, hinv, htc, hno, hao, hlenO, hto, hai,
      hlenI, hrbpre⟩ := hpre'
    subst hdst
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    refine ds_readbuf_stmt h userExt hsr hlen hrb5 rfl hstrm hno hrbpre (fun rv m_rb os' hpo => ?_)
    have hpo' := hpo
    obtain ⟨⟨hos, _, strmP, bufP, sz, sb', soff', dw', nI, nI', aI, aI', rr, hargs, hsp, _, _, _, _, hflds, _, _,
      hai', _, _, _, hrmin, _, _, hpos, hpres, _⟩, _⟩ := hpo'
    subst hos
    injection hargs with e1 t1; injection t1 with e2 t2; injection t2 with e3 _
    subst e1 e2
    have e3' := (Val.int.inj e3).2
    have e3'' := eq_of_heq e3'
    subst e3''
    have eai := Option.some.inj (hai'.symm.trans hai)
    subst eai
    simp only [Val.ptr.injEq] at hsp
    obtain ⟨esb', esoff'⟩ := hsp
    subst sb' soff'
    have hrr : rr.toNat = len.toNat := by rw [hrmin]; exact Nat.min_eq_right hlenI
    have hlpos : 0 < len.toNat := by
      rcases Nat.eq_zero_or_pos len.toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)) hnz'
      · exact h0
    obtain ⟨_, _, bb, boff, _, hbuf, _, _, hrd, _⟩ := hpos (by omega)
    simp only [Val.ptr.injEq] at hbuf
    obtain ⟨rfl, rfl⟩ := hbuf
    rw [hrr] at hrd
    have hok := internalStateLayoutOK_of_init h
    have hokz := zStreamLayoutOK_of_init h
    obtain ⟨sblk, hsblk, _⟩ := hinv.1.2.1
    have hst_rb : m_rb.blocks dw.stBid = m.blocks dw.stBid :=
      fw_readBuf_keeps hpo (by rw [hsblk]; rfl) (fun e => hsbo (by simp [← e, DeflateWitness.ownedList]))
        (fun e => hob (Or.inl (by simp [e, DeflateWitness.ownedList])))
    have hno_rb : readField? prog.tags m_rb (.ptr sb soff) "z_stream_s" "next_out" = some (.ptr ob ooff) :=
      (hflds "next_out" (by simp)).trans hno
    have hao_rb : readNatField? prog.tags m_rb (.ptr sb soff) "z_stream_s" "avail_out" = some aO := by
      unfold readNatField?; rw [hflds "avail_out" (by simp)]; exact hao
    have hto_rb : readNatField? prog.tags m_rb (.ptr sb soff) "z_stream_s" "total_out" = some to_ := by
      unfold readNatField?; rw [hflds "total_out" (by simp)]; exact hto
    obtain ⟨_, hao_rf⟩ := ds_rf_u32 hokz rfl (by deflate_schema_field_tac) rfl hao_rb
    obtain ⟨_, hto_rf⟩ := ds_rf_u64 hokz rfl (by deflate_schema_field_tac) rfl hto_rb
    have zs := (((TypedCell.to_structAt_empty hokz (fw_typedCell_meta' htc hpres)).withField (fld := "next_out")
        (by deflate_schema_field_tac) (readVal_of_readField?_schema hokz rfl (by deflate_schema_field_tac)
          hno_rb)).withField (fld := "avail_out") (by deflate_schema_field_tac)
        (readVal_of_readField?_schema hokz rfl (by deflate_schema_field_tac) hao_rf)).withField (fld := "total_out")
        (by deflate_schema_field_tac) (readVal_of_readField?_schema hokz rfl (by deflate_schema_field_tac) hto_rf)
    have ss := ((TreesCore.DeflateStateInvCore.to_structAt_empty h hinv.1).of_blocks_eq hst_rb).withField
        (fld := "strm") (by deflate_schema_field_tac) (readVal_of_readField?_schema hok rfl
          (by deflate_schema_field_tac) ((readField?_congr_block _ hst_rb).trans hstrm))
    have hsb_st : sb ≠ dw.stBid := fun e => hsbo (by simp [e, DeflateWitness.ownedList])
    have sh0 := SymHeap2.init (os := os') hsb_st zs ss
    refine ds_s18_updates h userExt hsr hlen sh0 (FieldVals.set_self _ _ _)
      (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac), fieldVals_set_ne_dw _ _ (by str_ne_tac)];
          exact FieldVals.set_self _ _ _)
      (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact FieldVals.set_self _ _ _)
      (FieldVals.set_self _ _ _) hrd (fun m' cvA cvT sh' hfr hA hT => ?_)
    dsimp only
    rw [SymState.exitBlock_self_ds _ rfl rfl]
    exact hdone _ ⟨SymState.mk r [] m os', hmid, rfl, rfl, len, hlen, Or.inr ⟨hnz', dw.stBid, sb, ob, soff, ooff,
      aO, to_, rv, m_rb, _, _, cvA, cvT, hsr, hpre,
      sh'.s2.readField?_eq rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _), hstrm, hno, hao, hto, hpo,
      sh', hfr, hA, hT⟩⟩ rfl rfl
  · have hz' : len = 0 := Classical.byContradiction hz
    exact hdone _ ⟨SymState.mk r [] m os, hmid, rfl, rfl, len, hlen, Or.inl ⟨hz', rfl⟩⟩ rfl rfl

end Zlib.Proof
