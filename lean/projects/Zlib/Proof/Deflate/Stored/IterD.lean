import Zlib.Proof.Deflate.Stored.IterC

/-!
# `deflate_stored`: `StoredLoopState` across statement 18 and for the whole iteration
(`Zlib.Proof.DeflateStoredIterD`)
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

/-- The statement-18 step recorded in `DsMidB5`. -/
def DsS18Step (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s5 s6 : SymState)
    (len : BitVec IntKind.u32.bits) : Prop :=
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

theorem ds_arith_in (i i0 : Int) (aInE aiP len aI : Nat) (h1 : i = i0 + ((aInE : Int) - (aiP : Int)))
    (h2 : aI = aiP - len) (h3 : len ≤ aiP) (_h4 : aiP ≤ aInE) :
    i + (len : Int) = i0 + ((aInE : Int) - (aI : Int)) := by
  subst h1 h2; omega

theorem ds_arith_lt (aI aiP len aInE : Nat) (h2 : aI = aiP - len) (h3 : len ≤ aiP) (h4 : aiP ≤ aInE)
    (h5 : 0 < len) : aI < aInE := by
  subst h2; omega

/-- Statement 18 keeps the loop state. -/
theorem ds_loop_s6 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {mE : Mem} {s5 s6 : SymState}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {len5 : BitVec IntKind.u32.bits}
    (hL : StoredLoopState prog gEnv m0 os0 mE s5.mem s5.os stBid flush)
    (hs5 : s5.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hlt : ∀ sb soff a a', readField? prog.tags mE (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) →
      readNatField? prog.tags mE (.ptr sb soff) "z_stream_s" "avail_out" = some a' →
      readNatField? prog.tags s5.mem (.ptr sb soff) "z_stream_s" "avail_out" = some a → a < a')
    (hbs5 : len5.toNat ≠ 0 → ∀ bks ss,
      readIntField? prog.tags s5.mem (.ptr stBid 0) "internal_state" "block_start" = some bks →
      readNatField? prog.tags s5.mem (.ptr stBid 0) "internal_state" "strstart" = some ss → bks = ss)
    (hstep : DsS18Step prog gEnv m0 os0 s5 s6 len5) :
    StoredLoopState prog gEnv m0 os0 mE s6.mem s6.os stBid flush := by
  rcases hstep with ⟨_, rfl⟩ | ⟨hnz, stB, sb, ob, soff, ooff, aO, to_, rv, m_rb, v1, v2, cvA, cvT, hsrB, hpre, hstrm6,
      hstrm5, hno5, hao5, hto5, hpo, sh18, hfr18, hA18, ⟨wT, hT⟩⟩
  · exact hL
  have e0 : stB = stBid := by
    have := hsrB.symm.trans hs5
    simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
    exact this
  subst stB
  obtain ⟨dwP, sbP, obP, soffP, ooffP, aOP, toP, aiP, hdP, hsboP, hobP, hstrmP, hinvP, htcP, hnoP, haoP, hlenO, htoP,
    haiP, hlenI, _⟩ := hpre
  subst hdP
  have e1 := Option.some.inj (hstrmP.symm.trans hstrm5)
  simp only [Val.ptr.injEq] at e1
  obtain ⟨e1a, e1b⟩ := e1
  subst sbP soffP
  have e2 := Option.some.inj (hnoP.symm.trans hno5)
  simp only [Val.ptr.injEq] at e2
  obtain ⟨e2a, e2b⟩ := e2
  subst obP ooffP
  have e3 := Option.some.inj (haoP.symm.trans hao5)
  subst aOP
  obtain ⟨hlibL, dwL, sbL, soffL, nInE, aInE, nOE, aOE, nIn, aIn, nOut, aOut, hstd, hpreE, hstrmE, rniE, raiE, rnoE,
    raoE, htcL, hinvL, hxL, hpoL, hpdL, htiL, htoL, rni, rai, rno, rao, haIle, haOle, hnie, hnil, hrdi, hnoe, hnol,
    hwrL, hfz, hbsE, hemit, haccL, hmsgE, hporE, hfrE, _, _, hsboL, hdisjO, hinE, hleE, hErrE⟩ := hL
  have edL := ds_dw_unique hinvL.1 hinvP.1 hstd.symm
  subst dwL
  have esL := Option.some.inj (hinvL.1.2.2.2.2.2.2.2.1.symm.trans hstrm5)
  simp only [Val.ptr.injEq] at esL
  obtain ⟨esL1, esL2⟩ := esL
  subst sbL soffL
  have eo := Option.some.inj (rno.symm.trans hno5)
  subst eo
  have eao := Option.some.inj (rao.symm.trans hao5)
  subst aOut
  have eai := Option.some.inj (rai.symm.trans haiP)
  subst aIn
  have hltA : aO < aOE := hlt sb soff aO aOE hstrmE raoE hao5
  have hlen0 : 0 < len5.toNat := by
    rcases Nat.eq_zero_or_pos len5.toNat with h0 | h0
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)) hnz
    · exact h0
  -- `read_buf`
  have hpo' := hpo
  obtain ⟨⟨hos6, hlibR, strmQ, bufQ, szQ, sbq, soffq, dwq, nI, nI', aI, aI', rr, hargsq, hspq, hdwq, _, hdsi, haccR,
    hfldR, hstfR, hniq, haiq, hniq', haiq', _, hrmin, hav', _, hpos, hporS, _⟩, sbR, soffR, bufR, sizeR, aIR, mrR,
    mbR, hargsR, _, hleR, hsubR⟩ := hpo'
  injection hargsq with eq1 tq1; injection tq1 with eq2 tq2; injection tq2 with eq3 _
  subst eq1 eq2
  have eq3' := eq_of_heq (Val.int.inj eq3).2
  subst eq3'
  simp only [Val.ptr.injEq] at hspq
  obtain ⟨hq1, hq2⟩ := hspq
  subst sbq soffq
  have edq := ds_dw_unique hdwq.1 hinvP.1 (by
    have := hdwq.1.2.2.1.symm.trans hinvP.1.2.2.1
    simp only [Option.some.injEq, Val.ptr.injEq, and_true] at this
    exact this)
  subst dwq
  injection hargsR with eR1 tR1; injection tR1 with eR2 _
  simp only [Val.ptr.injEq] at eR1
  obtain ⟨eR1a, eR1b⟩ := eR1
  subst sbR soffR eR2
  have eaq := Option.some.inj (haiq.symm.trans haiP)
  subst aI
  have hrr : rr.toNat = len5.toNat := by rw [hrmin]; exact Nat.min_eq_right hlenI
  obtain ⟨ib, ioff, bb, boff, hniE, hbuf, hni', hrdIn', hrdOut, hporO⟩ := hpos (by omega)
  simp only [Val.ptr.injEq] at hbuf
  obtain ⟨rfl, rfl⟩ := hbuf
  rw [hrr] at hni' hrdOut hporO hav'
  have hokz := zStreamLayoutOK_of_init h
  have hcs := internalStateSchemaComplete_of_init h
  obtain ⟨hao32, _⟩ := ds_rf_u32 hokz rfl (by deflate_schema_field_tac) rfl hao5
  have hob := hobP
  have hsb' := hsboP
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob hsb'
  have hobsb : ob ≠ sb := hob.2
  have hz6 : ∀ fld, fld ∉ (["total_out", "avail_out", "next_out"] : List String) → (∃ fd, zStreamSchema.field? fld = some fd) →
      readField? prog.tags s6.mem (.ptr sb soff) "z_stream_s" fld =
        readField? prog.tags m_rb (.ptr sb soff) "z_stream_s" fld := fun fld hnw ⟨fd, hfd⟩ =>
    sh18.readField?_unchanged1_of_field rfl hfd hnw
  have hst6 : ∀ fld, readField? prog.tags s6.mem (.ptr dwP.stBid 0) "internal_state" fld =
      readField? prog.tags s5.mem (.ptr dwP.stBid 0) "internal_state" fld := fun fld =>
    (sh18.readField?_unchanged2 hcs rfl (by simp)).trans (hstfR fld)
  have hN6 : ∀ fld, readNatField? prog.tags s6.mem (.ptr dwP.stBid 0) "internal_state" fld =
      readNatField? prog.tags s5.mem (.ptr dwP.stBid 0) "internal_state" fld := fun fld => by
    unfold readNatField?; rw [hst6]
  have hI6 : ∀ fld, readIntField? prog.tags s6.mem (.ptr dwP.stBid 0) "internal_state" fld =
      readIntField? prog.tags s5.mem (.ptr dwP.stBid 0) "internal_state" fld := fun fld => by
    unfold readIntField?; rw [hst6]
  have hinv6 : DeflateStateInv prog.tags gEnv s6.mem (.ptr sb soff) dwP :=
    DeflateStateInv.congr_blocks (fun x hx => hfr18 x (fun e => hsboP (e ▸ hx)))
      ⟨hz6 "state" (by decide) ⟨_, by deflate_schema_field_tac⟩, hz6 "zalloc" (by decide) ⟨_, by deflate_schema_field_tac⟩,
       hz6 "zfree" (by decide) ⟨_, by deflate_schema_field_tac⟩, hz6 "opaque" (by decide) ⟨_, by deflate_schema_field_tac⟩,
       hz6 "adler" (by decide) ⟨_, by deflate_schema_field_tac⟩⟩ (hdsi hinvP)
  -- entry: the input block exists
  have hpreE' := hpreE
  obtain ⟨⟨⟨_, sPE, flE, strmPE, sbE, soffE, dwE, nIE, nOE', aIE, aOE', hargsE, hspE, hstrmPE, _, _, _, hinvE, _, _, _, _, _, _, _, _, _, _,
    r_niE, r_aiE, r_noE, _, _, hwrE, _, hin_orE, _, _⟩, _⟩, stA, flA, hargsA, haccE⟩ := hpreE'
  subst hstrmPE hspE
  have eE : dwE.stBid = dwP.stBid := by
    have := (List.cons.inj hargsE).1
    simp only [Val.ptr.injEq, and_true] at this
    exact this.symm
  have esE := Option.some.inj (hinvE.1.2.2.2.2.2.2.2.1.symm.trans (by rw [eE]; exact hstrmE))
  simp only [Val.ptr.injEq] at esE
  obtain ⟨esE1, esE2⟩ := esE
  subst sbE soffE
  have ee1 := Option.some.inj (r_niE.symm.trans rniE)
  have ee2 := Option.some.inj (r_aiE.symm.trans raiE)
  subst nIE aIE
  have eA : stA = dwP.stBid := by
    have := (List.cons.inj hargsA).1
    simp only [Val.ptr.injEq, and_true] at this
    exact this.symm
  subst eA
  have hacc5 := haccL (haccE _ _ hstrmE)
  have haccR' := haccR hacc5
  rcases hin_orE with hE0 | ⟨hrdE, _⟩
  · omega
  obtain ⟨ib0, ioff0, blkE, hpE, hbE, hinEb, _⟩ := hrdE
  obtain ⟨hE0', hEsz⟩ := inBounds_iff.mp hinEb
  have hlimE := blkE.sizeLt; rw [ptrDiffLimit_val] at hlimE
  rcases hinE with hE0 | ⟨hdE, hsepE⟩
  · omega
  have hnOE : PtrBlock nOE = some ob := by
    rcases Nat.lt_or_ge aO aOE with h1 | h1
    · obtain ⟨ob2, ooff2, f1, f2, _, _⟩ := hnol h1
      simp only [Val.ptr.injEq] at f2; obtain ⟨rfl, _⟩ := f2; rw [f1]; rfl
    · omega
  have hnS0 := hdE ib0 (by rw [hpE]; rfl)
  have hnS := hnS0
  simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnS
  have hsubO := ds_out_subrange haOle hnoe hnol
  -- current input pointer relative to entry
  have ein := Option.some.inj (hniq.symm.trans rni)
  subst ein
  have hioff : ib = ib0 ∧ ioff.toInt = ioff0.toInt + (aInE - aiP) := by
    rcases Nat.lt_or_ge aiP aInE with h1 | h1
    · obtain ⟨ib1, ioff1, f1, f2, _⟩ := hnil h1
      rw [hpE] at f1; simp only [Val.ptr.injEq] at f1; obtain ⟨rfl, rfl⟩ := f1
      rw [hniE] at f2; simp only [Val.ptr.injEq] at f2; obtain ⟨rfl, rfl⟩ := f2
      have hlo : -(2 ^ 63 : Int) ≤ ioff0.toInt + ((aInE : Int) - (aiP : Int)) :=
        Int.le_trans (by decide) (Int.add_nonneg hE0' (Int.sub_nonneg.mpr (Int.ofNat_le.mpr (Nat.le_of_lt h1))))
      have hhi : ioff0.toInt + ((aInE : Int) - (aiP : Int)) < 2 ^ 63 := by
        have h1' : ioff0.toInt + ((aInE : Int) - (aiP : Int)) ≤ ioff0.toInt + (aInE : Int) :=
          Int.add_le_add_left (Int.sub_le_self _ (Int.natCast_nonneg _)) _
        have h2' : (blkE.size : Int) < 2 ^ 63 := Int.ofNat_lt.mpr hlimE
        have hEsz' : ioff0.toInt + (aInE : Int) ≤ (blkE.size : Int) := by
          rw [← Int.toNat_of_nonneg hE0']; exact Int.ofNat_le.mpr hEsz
        exact Int.lt_of_le_of_lt (Int.le_trans h1' hEsz') h2'
      exact ⟨rfl, int64_ofInt_toInt hlo hhi⟩
    · have f := hnie (by omega)
      rw [hniE, hpE] at f; simp only [Val.ptr.injEq] at f; obtain ⟨rfl, rfl⟩ := f
      exact ⟨rfl, by omega⟩
  obtain ⟨rfl, hioffv⟩ := hioff
  have hrd5_full : Readable s5.mem (.ptr ib ioff0) aInE := by
    rcases Nat.lt_or_ge aiP aInE with h1 | h1
    · obtain ⟨ib1, ioff1, f1, _, f3⟩ := hnil h1
      rw [hpE] at f1; simp only [Val.ptr.injEq] at f1; obtain ⟨rfl, rfl⟩ := f1
      exact f3
    · have hrc := hrdi.resolve_left (by omega)
      have f := hnie (by omega)
      rw [f, hpE] at hrc
      rwa [show aiP = aInE by omega] at hrc
  -- output side
  have hwr5 : Writable s5.mem (.ptr ob ooff) aO := by
    rcases hwrL with h0 | hw
    · omega
    · exact hw
  have hw5' := hwr5
  obtain ⟨_, _, blkO, hpO, hbO, hpermO, hinO⟩ := hw5'
  cases hpO
  obtain ⟨hi0, hisz⟩ := inBounds_iff.mp hinO
  have hlim := blkO.sizeLt; rw [ptrDiffLimit_val] at hlim
  have hob6 : s6.mem.blocks ob = m_rb.blocks ob := hfr18 ob hobsb
  have hrel5 : DsOutRel mE s5.mem nOE aOE (.ptr ob ooff) aO := ⟨haOle, fun hh => absurd hh (by omega), hnol⟩
  have hpor56 : PreservesOutsideRange s5.mem s6.mem ob ooff aO :=
    (ds_pres_widen hporO (by omega) (by omega)).trans (ds_por_of_eq hob6)
  have hrd6_full : Readable s6.mem (.ptr ib ioff0) aInE :=
    ds_readable_of_out_write hrd5_full (by rw [← hpE]; exact hsepE) hsubO hpor56 (fun b hb hbo hsome => by
      simp only [PtrBlock, Option.some.injEq] at hb; subst hb
      exact (hfr18 ib hnS.2).trans (fw_readBuf_keeps hpo hsome hnS.2 hbo))
  have hout := ds_out_write hrel5 hlenO hwr5 (readable_congr_block hob6 hrdOut) hpor56
  obtain ⟨blk6, hb6, e61, _, e63, _, _⟩ := hpor56.1 blkO hbO
  have hto' : (Int64.ofInt (ooff.toInt + (len5.toNat : Int))).toInt = ooff.toInt + len5.toNat :=
    int64_ofInt_toInt (by omega) (by omega)
  have hw6 : Writable s6.mem (.ptr ob (Int64.ofInt (ooff.toInt + len5.toNat))) (aO - len5.toNat) :=
    ⟨ob, _, blk6, rfl, hb6, e63.trans hpermO, inBounds_iff.mpr ⟨by rw [hto']; omega, by rw [hto', e61]; omega⟩⟩
  have hno6 : readField? prog.tags s6.mem (.ptr sb soff) "z_stream_s" "next_out" =
      some (.ptr ob (Int64.ofInt (ooff.toInt + len5.toNat))) :=
    sh18.s1.readField?_eq rfl (by deflate_schema_field_tac)
      (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac), fieldVals_set_ne_dw _ _ (by str_ne_tac)];
          exact FieldVals.set_self _ _ _)
  have hao6 : readNatField? prog.tags s6.mem (.ptr sb soff) "z_stream_s" "avail_out" = some (aO - len5.toNat) := by
    have hrf := sh18.s1.readField?_eq (fld := "avail_out") rfl (by deflate_schema_field_tac)
      (by rw [fieldVals_set_ne_dw _ _ (by str_ne_tac)]; exact FieldVals.set_self _ _ _)
    unfold readNatField?; rw [hrf, hA18]; exact congrArg some (ds_bv_sub_le aO len5 hao32 hlenO)
  have hto6 : readNatField? prog.tags s6.mem (.ptr sb soff) "z_stream_s" "total_out" = some wT.toNat := by
    have hrf := sh18.s1.readField?_eq (fld := "total_out") rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
    unfold readNatField?; rw [hrf, hT]; rfl
  have hni6 : readField? prog.tags s6.mem (.ptr sb soff) "z_stream_s" "next_in" = some nI' :=
    (hz6 "next_in" (by decide) ⟨_, by deflate_schema_field_tac⟩).trans hniq'
  have hai6 : readNatField? prog.tags s6.mem (.ptr sb soff) "z_stream_s" "avail_in" = some aI' := by
    unfold readNatField?; rw [hz6 "avail_in" (by decide) ⟨_, by deflate_schema_field_tac⟩]; exact haiq'
  -- footprint
  have c5 : DsCanon mE s5.mem s5.os sb soff (fun b => b ∈ dwP.ownedList ∨ PtrBlock nOE = some b) := by
    obtain ⟨mr, mb, hle, hsub⟩ := hleE
    exact ds_canon_of_sub hle (fun b h => (hsub b h).elim Or.inl
      (fun h' => Or.inr (h'.elim Or.inl (fun hp => Or.inr hp.2)))) hporE
  rw [hos6] at hleR
  have cr : DsCanon s5.mem m_rb s5.os sb soff (fun b => b ∈ dwP.ownedList ∨ PtrBlock nOE = some b) :=
    ds_canon_of_sub hleR (fun b h => by
      rcases hsubR b h with h1 | ⟨_, h1⟩
      · exact Or.inl h1
      · simp only [PtrBlock, Option.some.injEq] at h1
        subst h1; exact Or.inr (Or.inr hnOE)) hporS
  have hstS : dwP.stBid ∈ dwP.ownedList := by simp [DeflateWitness.ownedList]
  rw [hos6] at sh18
  have c6 := ds_canon_trans (ds_canon_trans c5 cr) (ds_canon_sh2 (Or.inl hstS) sh18)
  have hsoff : 0 ≤ soff.toInt := by
    obtain ⟨_, _, blkT, hpT, _, _, hinT, _⟩ := htcL
    cases hpT
    exact (inBounds_iff.mp hinT).1
  have hfoot := ds_foot (aOut := aO - len5.toNat) (aOE := aOE) c6 hinv6 hsoff hsboP
    (fun hh => (ds_or0 hdisjO (by omega)) sb hh (Or.inr rfl)) (by omega)
  -- emission measure
  have key : ∀ (m : Mem) (a : Nat), (deflateEmitTuple prog.tags m dwP a flush.toInt).1 =
      a + (deflateEmitTuple prog.tags m dwP 0 flush.toInt).1 := by
    intro m a; simp only [deflateEmitTuple]; omega
  have hE65 : (deflateEmitTuple prog.tags s6.mem dwP 0 flush.toInt).1 =
      (deflateEmitTuple prog.tags s5.mem dwP 0 flush.toInt).1 := by
    simp only [deflateEmitTuple, hN6, hI6]
  rw [hos6]
  rw [hos6] at hlibR
  have hlt6 := ds_arith_lt aI' aiP len5.toNat aInE hav' hlenI haIle hlen0
  obtain ⟨⟨tin, htin⟩, _, ⟨ad, had⟩, ⟨dt, hdt⟩⟩ := haccR'
  refine ⟨sh18.libGlobalsOk hlibR, dwP, sb, soff, nInE, aInE, nOE, aOE, nI', aI', _, _, hstd, hpreE, hstrmE, rniE,
    raiE, rnoE, raoE, sh18.s1.toTypedCell, hinv6, ?_, ?_, ?_, ⟨tin, ?_⟩, ⟨_, hto6⟩, hni6, hai6, hno6, hao6,
    Nat.le_of_lt hlt6, hout.1, fun hh => absurd hh (Nat.ne_of_lt hlt6), fun _ => ⟨ib, ioff0, hpE, ?_, hrd6_full⟩, ?_,
    fun h1 => (hout.2.1 h1).1, hout.2.2, Or.inr hw6, fun fld hf => (hst6 fld).trans (hfz fld hf),
    fun _ bks ss hb hs => ?_, ?_, fun _ => ?_, ?_,
    hfoot.1, hfoot.2.1, hfoot.2.2.1, hfoot.2.2.2.1, hsboP, hdisjO, Or.inr ⟨hdE, hsepE⟩, hfoot.2.2.2.2, fun h0 => by
      have h5 := hErrE h0
      have hne_sb := ds_errno_ne_sb hlibL htcL
      have hrb := ErrnoReadable.of_readBufPost hpo.1 (fun sb' soff' hh => by
        simp only [List.head?_cons, Option.some.injEq, Val.ptr.injEq] at hh
        rw [← hh.1]; exact hne_sb) h5
      rw [hos6] at hrb
      exact hrb.congr (hfr18 _ (Ne.symm hne_sb))⟩
  · obtain ⟨⟨lf, hlf, hne⟩, hsym, bvx, hbvx, hbvx8⟩ := hxL
    exact ⟨⟨lf, by rw [hI6]; exact hlf, hne⟩, by rw [hN6]; exact hsym, bvx, by rw [hN6]; exact hbvx, hbvx8⟩
  · rw [hst6]; exact hpoL
  · rw [hN6]; exact hpdL
  · unfold readNatField? at htin ⊢; rw [hz6 "total_in" (by decide) ⟨_, by deflate_schema_field_tac⟩]; exact htin
  · rw [hni']; congr 1
    exact congrArg Int64.ofInt (ds_arith_in _ _ _ _ _ _ hioffv hav' hlenI haIle)
  · rcases hrdIn' with h0 | hr
    · exact Or.inl h0
    · right; rw [hni'] at hr ⊢; exact readable_congr_block (hfr18 ib hnS.2) hr
  · exact hbs5 (by omega) bks ss (by rw [← hI6]; exact hb) (by rw [← hN6]; exact hs)
  · have k6 := key s6.mem aI'
    have k5 := key s5.mem aiP
    have hfin : aI' + (deflateEmitTuple prog.tags s6.mem dwP 0 flush.toInt).1 ≤
        (deflateEmitTuple prog.tags s5.mem dwP aiP flush.toInt).1 := by
      rw [hE65, k5]; exact Nat.add_le_add_right (by rw [hav']; exact Nat.sub_le _ _) _
    exact Nat.le_trans (Nat.le_of_eq k6) (Nat.le_trans hfin hemit)
  · exact ⟨⟨tin, by unfold readNatField? at htin ⊢; rw [hz6 "total_in" (by decide) ⟨_, by deflate_schema_field_tac⟩]; exact htin⟩,
      ⟨_, hto6⟩, ⟨ad, by unfold readNatField? at had ⊢; rw [hz6 "adler" (by decide) ⟨_, by deflate_schema_field_tac⟩]; exact had⟩,
      ⟨dt, by unfold readIntField? at hdt ⊢; rw [hz6 "data_type" (by decide) ⟨_, by deflate_schema_field_tac⟩]; exact hdt⟩⟩
  · rw [hz6 "msg" (by decide) ⟨_, by deflate_schema_field_tac⟩, hfldR "msg" (by simp)]; exact hmsgE

/-- After statement 17: if `len` is still nonzero then the window was fully flushed (`block_start = strstart`). -/
theorem ds_bs_s5 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {s4 s5 : SymState} {stBid : BlockId}
    {len5 : BitVec IntKind.u32.bits}
    (hpf : DsPostFlush prog gEnv m0 os0 s4) (hs4 : s4.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy))
    (hcw : DsCopyWin prog s4 s5) (hlen5 : s5.regs.lookup "len" = some (.int .u32 len5, .int .u32)) :
    s5.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
    (len5.toNat ≠ 0 → ∀ bks ss,
      readIntField? prog.tags s5.mem (.ptr stBid 0) "internal_state" "block_start" = some bks →
      readNatField? prog.tags s5.mem (.ptr stBid 0) "internal_state" "strstart" = some ss → bks = ss) := by
  obtain ⟨dw, sb, soff, lft, len, hv, ss, bks, nO, aO, hsr, hleft, hlen, _, hLft, _, _, hstrm, hinv, _,
    hsbo, hss, hbks, hno, _, _, hdis, hbks0, _⟩ := hpf
  have est : dw.stBid = stBid := by
    have := hsr.symm.trans hs4
    simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, and_true] at this
    exact this
  subst est
  obtain ⟨lft0, hleft0, hcase⟩ := hcw
  have el0 := hleft0.symm.trans hleft
  simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at el0
  subst el0
  rcases hcase with ⟨hz, rfl⟩ | ⟨hnz0, lft', lenC, m_mc, ob, winBid, sb', stBid', ooff, soff', bks', aO', to', cvA,
      cvT, cvB, hlenC, hsr', hstrm', _, hno', hbks', _, hmin, hregs5, _, _, _, hmm, _, _, sh, _, _, hB⟩
  · subst hz
    refine ⟨hsr, fun _ bks' ss' hb hs => ?_⟩
    have e1 := Option.some.inj (hb.symm.trans hbks)
    have e2 := Option.some.inj (hs.symm.trans hss)
    subst e1 e2
    have h0 : (0 : BitVec IntKind.u32.bits).toNat = 0 := rfl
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
    have e4' := Option.some.inj (hbks'.symm.trans hbks)
    subst bks'
    have e5 := hlenC.symm.trans hlen
    simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at e5
    subst e5
    have hob := hdis ob rfl
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hob
    have hstE : m_mc.blocks dw.stBid = s4.mem.blocks dw.stBid := hmm.2.1 _ (fun e => hob.1.1 e.symm)
    have hcs := internalStateSchemaComplete_of_init h
    have hok := internalStateLayoutOK_of_init h
    have hlen5' : s5.regs.lookup "len" = some (.int .u32 (lenC - lft'), .int .u32) := by
      rw [hregs5]; exact RegEnv.lookup_set_eq _ (by rw [RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hlen)
    have e6 := hlen5.symm.trans hlen5'
    simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at e6
    subst e6
    have hss32 := (ds_rf_u32 hok rfl (by deflate_schema_field_tac) rfl hss).1
    refine ⟨by rw [hregs5, RegEnv.lookup_set_ne _ _ _ (by decide), RegEnv.lookup_set_ne _ _ _ (by decide)]; exact hsr,
      fun hnz bks' ss' hb hs => ?_⟩
    have hsub : (lenC - lft').toNat = lenC.toNat - lft'.toNat :=
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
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
    have f1 := Option.some.inj (hb.symm.trans hbs5)
    have f2 := Option.some.inj (hs.symm.trans hss5)
    subst f1 f2
    omega

/-- `DsIterLoopVC` holds: the loop state at the end of an iteration, composed step by step. -/
theorem dsIterLoopVC_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DsIterLoopVC h := by
  intro s0 s6 n stBid flush mb used hr0 _ _ hmid
  obtain ⟨s5, hmid4, _, _, len5, hlen5, hcase6⟩ := hmid
  obtain ⟨s4, hmid3, _, _, hcw⟩ := hmid4
  obtain ⟨hpf, _, _, _, hs4, _, _, hL4, hlt4⟩ := ds_postflush_full hr0 hmid3
  obtain ⟨hL5, hlt5⟩ := ds_loop_s5 h hpf hL4 hs4 hlt4 hcw
  obtain ⟨hs5, hbs5⟩ := ds_bs_s5 h hpf hs4 hcw hlen5
  exact ds_loop_s6 h hL5 hs5 hlt5 hbs5 hcase6

end Zlib.Proof
