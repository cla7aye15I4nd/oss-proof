import Zlib.Proof.Deflate.Main.Init.B

/-!
# `deflate()` — INIT_STATE fall-through when the leading block flushed (`Zlib.Proof.DeflateMainInitBF`)

`dmInitFallB_of`: `DMInitExitsB.fallB`, from the composed step `dmIStepB10` and the field chain `m3 → m10`.
`dmInitExitsB_proved`: both INIT_STATE exits of case b.
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate Zlib.Proof.DeflateMainTrl Zlib.Proof.DeflateMainGz

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem dmInitFallB_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0) :
    ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st →
    FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os →
    readNatField? prog.tags m10 (.ptr st 0) "internal_state" "pending" = some 0 →
    (∃ p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p ∧ p ≠ 0 ∧
      FrozenFlushPendingPost prog gEnv m0 os0 m3 os [.ptr sb soff] .void m4 os ∧
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0) →
    DMGzPre prog gEnv m0 os0 m3 m10 os sb soff flush dw lf ∧ DeflateStateInv prog.tags gEnv m10 (.ptr sb soff) dw := by
  intro m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 E C hfp hpd10 h4b
  have S := dmIStepB10 h E C hfp h4b
  have hinv9 := dmI_inv9 h E C
  obtain ⟨F1, _, F3, _, _⟩ := dmI_frame h E C
  obtain ⟨_, _, hne, _⟩ := dmI_inv8 E C.1 C.2.1 C.2.2.1 C.2.2.2.1
  have Sc := S
  obtain ⟨_, hinv10, _, _, _, haiE, _, _, _, nOa, nO10, aOa, aO10, s_noa, s_aoa, s_no10, s_ao10, _, hnoEq, hnoLt, _,
    _, hle310, hsl10, _⟩ := Sc
  obtain ⟨hpre, hx, f0, f5, hmu, hlibc, _, _, hao, _, hmut, hrd, hdw, hinv, hinv3, _, _, h6, _, hs42, _⟩ := E
  obtain ⟨_, _, _, _, _, hst9⟩ := C
  obtain ⟨p3, hp3, hp30, hfp1, _⟩ := h4b
  subst hdw
  have e54 : m5 = m4 := by
    rcases h6 with e | ⟨_, _, _, hs113⟩
    · exact e
    · rw [hs113] at hs42; cases hs42
  subst e54
  have hpre0 := hpre
  obtain ⟨hlib, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hdd, hpt, htc, hinv0, _, _, _, _, _, _, hsbo,
    hfr, _, _, hni, hai, hno0, hao0, hrdi, hwro, hpb⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst dw0
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hHO : dw.headBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, _, _⟩ := hinv.owned_heap dw.stBid hstO
  have hstc : mc.blocks dw.stBid = some stblk := (hmu.2 _).trans hstb
  have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hob : ∀ x, x ≠ dw.stBid → m3.blocks x = m.blocks x := fun x hxn => (hmut.2.1 x hxn).trans (hmu.2 x)
  have hS3 := hob sb hsbne
  have hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os := dm_lib_mut hlibc hmut (by simp [hstc]) (hfr _ hstO).1
  have hT3 : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => (dm_lf_rf h hmut hstc hne fld hf).trans (readField?_congr_block _ (hmu.2 _))
  have hsl3 : DeflateRestSlack prog.tags m3 dw :=
    dm_slack_lf hinv hT3 (dm_lf_new hrd f0 f5) (dm_pre_slack hpre0 hinv)
  have hpre3 := dm_pre_congr hpre0 hinv hinv3
    (fun x hx => hob x (fun e => hx (by rw [e]; exact hstO))) hlib3 (hT3 _ (by decide))
    (by unfold readIntField?; rw [hT3 _ (by decide)]) (by unfold readNatField?; rw [hT3 _ (by decide)]) hsl3
  have hpoR : FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 (-2)) m3 os :=
    (frozenDeflatePost_noop' hpre3 (by decide) (MemBlocksUnchanged.refl m3) hlib3).toC
  have hno3 : readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_out" = some nO :=
    (readField?_congr_block _ hS3).trans hno0
  have hao3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_out" = some aO :=
    (readNatField?_congr_block _ hS3).trans hao0
  have hni3 : readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_in" = some nI :=
    (readField?_congr_block _ hS3).trans hni
  have hai3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI :=
    (readNatField?_congr_block _ hS3).trans hai
  have hai10 : readNatField? prog.tags m10 (.ptr sb soff) "z_stream_s" "avail_in" = some aI := by
    unfold readNatField? at hai3 ⊢; rw [haiE]; exact hai3
  have eNa : nOa = nO := by rw [hno3] at s_noa; exact (Option.some.inj s_noa).symm
  have eAa : aOa = aO := by rw [hao3] at s_aoa; exact (Option.some.inj s_aoa).symm
  subst eNa eAa
  have hAO : aOa ≠ 0 := fun h0 => hao (by rw [hao0, h0])
  obtain ⟨hwr3, hdj⟩ : Writable m3 nOa aOa ∧ DisjointFrom nOa (fun b => b ∈ dw.ownedList ∨ b = sb) := by
    rcases hwro with h0 | ⟨⟨b, o, blk, rfl, hb, hp, hin⟩, hdj⟩
    · exact absurd h0 hAO
    · have hbne : b ≠ dw.stBid := fun e => hdj b rfl (Or.inl (by rw [e]; exact hstO))
      exact ⟨⟨b, o, blk, rfl, (hob b hbne).trans hb, hp, hin⟩, hdj⟩
  have hsame : ∀ b, PtrBlock nO10 = some b → PtrBlock nOa = some b := by
    intro b hb
    by_cases h10 : aO10 = aOa
    · rw [hnoEq h10] at hb; exact hb
    · obtain ⟨ob, ooff, g1, g2, _⟩ := hnoLt (by omega)
      rw [g2] at hb; rw [g1]; exact hb
  -- the two `flush_pending` posts
  obtain ⟨⟨_, _, _, sp4, sb4, soff4, dw4, nO3', nO4', aO3', aO4', _, _, _, _, hargs4, hpt4, hinvA, _, _, _, hstf1, hno3',
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr1, _, _⟩, _⟩ := hfp1
  injection hargs4 with e3 _; subst e3; injection hpt4 with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv3 hinvA; subst e5
  obtain ⟨⟨_, _, _, sp9, sb9, soff9, dw9, nO9', nO10', aO9', aO10', _, _, _, _, hargs9, hpt9, hinvA9, _, _, _, hstf2,
    _, _, hno10', _, _, _, _, _, _, _, _, _, _, _, hlenP2, _, hfr2, _, _⟩, _⟩ := hfp
  injection hargs9 with e3 _; subst e3; injection hpt9 with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv9 hinvA9; subst e5
  -- the field chain `m3 → m10`
  have hT10 : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) → fld ≠ "status" →
      readField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" fld =
        readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld := fun fld g1 g2 =>
    (hstf2 fld g1).trans ((F3 fld (fun e => g1 (by simp [e])) g2).trans (hstf1 fld g1))
  have hTN : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) → fld ≠ "status" →
      readNatField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld := fun fld g1 g2 => by
    unfold readNatField?; rw [hT10 fld g1 g2]
  have hTI : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) → fld ≠ "status" →
      readIntField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld := fun fld g1 g2 => by
    unfold readIntField?; rw [hT10 fld g1 g2]
  have hst10 : readIntField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" "status" = some 113 := by
    have := hst9; unfold readIntField? at this ⊢; rw [hstf2 _ (by decide)]; exact this
  have hs3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "status" = some 42 := by
    have := hs42; unfold readIntField? at this ⊢; rw [← hstf1 _ (by decide)]; exact this
  have hLt : ∀ a, Tuple5Lt (deflateEmitTuple prog.tags m10 dw a flush.toInt)
      (deflateEmitTuple prog.tags m3 dw a flush.toInt) ∧
      Tuple5Lt (deflateFlushMeasure prog.tags m10 dw a flush.toInt)
        (deflateFlushMeasure prog.tags m3 dw a flush.toInt) ∧
      dmLex3Le (deflateEmitTuple prog.tags m10 dw a flush.toInt) (deflateEmitTuple prog.tags m3 dw a flush.toInt) := by
    intro a
    refine ⟨dm_t5_lt3 _ _ ?_ ?_ ?_, dm_t5_lt3 _ _ ?_ ?_ ?_, ?_⟩ <;> (try unfold deflateFlushMeasure) <;>
      (try unfold dmLex3Le) <;> unfold deflateEmitTuple <;>
      simp only [hTN "lookahead" (by decide) (by decide),
        hTN "match_available" (by decide) (by decide),
        hTI "level" (by decide) (by decide),
        hTN "strstart" (by decide) (by decide),
        hTI "block_start" (by decide) (by decide),
        hTN "sym_next" (by decide) (by decide),
        hTI "wrap" (by decide) (by decide), hst10, hs3, Option.getD_some] <;>
      simp [deflatePhaseRank]
  have hlf10 : readIntField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField?; rw [hT10 _ (by decide) (by decide), hrd]; rfl
  -- the post `m3 → m10`
  have hC : FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 (-2)) m10 os := by
    refine dmt_compose (-2) hpoR hinv3 (fun nO' aO' h1 h2 => ?_) (fun nI' aI' nO' aO' h1 h2 h3 h4 => ?_) S ?_
    · rw [hno3] at h1; injection h1 with h1; subst h1
      rw [hao3] at h2; injection h2 with h2; subst h2
      exact ⟨hAO, hwr3, hdj⟩
    · rw [hni3] at h1; injection h1 with h1; subst h1
      rw [hai3] at h2; injection h2 with h2; subst h2
      rw [hno3] at h3; injection h3 with h3; subst h3
      rw [hao3] at h4; injection h4 with h4; subst h4
      rcases hrdi with h0 | ⟨hr, hdjI⟩
      · exact Or.inl h0
      · exact Or.inr ⟨readable_congr_dr (fun b hb => hob b (fun e => hdjI b hb (Or.inl (by rw [e]; exact hstO)))) hr,
          hdjI, hpb.1⟩
    · intro aI0 aI' aO0 aO' _ _ s_ai _ t_ai _ _ _
      rw [hai10] at t_ai; injection t_ai with t_ai; subst t_ai
      rw [hai3] at s_ai; injection s_ai with s_ai; subst s_ai
      exact ⟨fun _ => ⟨by decide, by decide⟩, fun _ _ _ _ _ hr => absurd hr (by decide),
        fun _ _ _ _ => ⟨fun _ => Or.inr (hLt _).1, fun _ _ => (hLt _).1⟩, fun _ _ _ _ hr => absurd rfl hr⟩
  have hprog : DeflateProgressG prog gEnv m3 [.ptr sb soff, .int .i32 flush] m10 := by
    intro sb' soff' dw' fl aI0 aI' aO0 aO' ha hi _ _ _ h1 h2 _ _ _ _
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    rw [hai3] at h1; injection h1 with h1; subst h1
    rw [hai10] at h2; injection h2 with h2; subst h2
    exact (hLt _).2.1
  -- the head block
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, _, n3, _⟩, ⟨_, _, n5⟩, _⟩ := hnd
  obtain ⟨hdblk3, hhdb3, _⟩ := hinv3.owned_heap dw.headBid hHO
  have hns : dw.headBid ≠ sb := fun e => hsbo (by rw [← e]; exact hHO)
  have hhp : dw.headBid ≠ dw.pbufBid := by
    intro e; have := hinv.1.1; simp [DeflateWitness.ownedList, e] at this
  have hHn : ∀ q, PtrBlock q = PtrBlock nOa → PtrBlock q ≠ some dw.headBid := by
    intro q hq e; rw [hq] at e; exact hdj _ e (Or.inl hHO)
  have hH4 : m5.blocks dw.headBid = m3.blocks dw.headBid := by
    refine hfr1.1 _ (by simp [hhdb3]) ?_
    rintro (e | e | ⟨_, e⟩ | ⟨_, e⟩)
    · exact hns e
    · exact n3 e.symm
    · exact hhp e
    · rw [hno3] at hno3'; injection hno3' with hno3'; subst hno3'
      exact hHn _ rfl e
  have hH10 : m10.blocks dw.headBid = m.blocks dw.headBid := by
    have e9 := F1 dw.headBid (by rw [hH4]; simp [hhdb3]) (Ne.symm n3) hhp hns
    rw [hfr2.1 _ (by rw [e9, hH4]; simp [hhdb3]) ?_, e9, hH4, hob _ (Ne.symm n3)]
    rintro (e | e | ⟨_, e⟩ | ⟨hl, e⟩)
    · exact hns e
    · exact n3 e.symm
    · exact hhp e
    · rw [s_no10] at hno10'; injection hno10' with hno10'; subst hno10'
      obtain ⟨ob, ooff, g1, g2, _⟩ := hlenP2 hl
      refine hHn nO9' ?_ e
      have := hsame ob (by rw [g2]; rfl)
      rw [g1, this]; rfl
  have hTNm : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) → fld ≠ "status" →
      fld ≠ "last_flush" → readNatField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld g1 g2 g3 => by
    unfold readNatField?; rw [hT10 fld g1 g2, hT3 fld g3]
  have hTIm : ∀ fld, fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) → fld ≠ "status" →
      fld ≠ "last_flush" → readIntField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld := fun fld g1 g2 g3 => by
    unfold readIntField?; rw [hT10 fld g1 g2, hT3 fld g3]
  have hextra : DMExtra prog gEnv m0 m10 [.ptr sb soff, .int .i32 flush] := by
    refine ⟨hx.zerr, fun sb' soff' fl' dw' ha hi sn se ss bs lvl bv r1 r2 r3 r4 r5 r6 => ?_,
      fun sb' soff' fl' dw' ha hi lf' hlf' => ?_, fun sb' soff' fl' dw' ha hi hp => ?_,
      fun sb' soff' fl' dw' ha hi lvl mt hl hm hc => ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv10 hi; subst e
      exact dm_slack_st6 hi hsl10 sn se ss bs lvl bv r1 r2 r3 r4 r5 r6
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv10 hi; subst e
      rw [hlf10] at hlf'; injection hlf' with e; subst e; omega
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv10 hi; subst e
      obtain ⟨lb, pbs, pOut, pd, _, _, _, _, _, _, _, _, _, r1, r2, _, r4, r5, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
        _, _, _, _, k9, _⟩ := hinv10.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have epd : pd = 0 := by rw [hp] at r5; exact (Option.some.inj r5).symm
      have epo : pOut = 0 := k9 epd
      subst epo; simpa using r4
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv10 hi; subst e
      have hm11 := hx.m11 _ _ _ dw rfl hinv lvl mt
        ((hTIm _ (by decide) (by decide) (by decide)).symm.trans hl)
        ((hTNm _ (by decide) (by decide) (by decide)).symm.trans hm) hc
      intro ss look hs q1 q2 q3 i hi'
      obtain ⟨hv, e, hb⟩ := hm11 ss look hs ((hTNm _ (by decide) (by decide) (by decide)).symm.trans q1)
        ((hTNm _ (by decide) (by decide) (by decide)).symm.trans q2)
        ((hTNm _ (by decide) (by decide) (by decide)).symm.trans q3) i hi'
      exact ⟨hv, by rw [readVal_eq_of_blocks_eq _ hH10]; exact e, hb⟩
  have hhdr : dmHdr prog m10 sb soff dw := by
    refine dm_hdr_transport (dm_hdr_of_pre hpre0 hinv)
      ((hT10 _ (by decide) (by decide)).trans (hT3 _ (by decide)))
      (by unfold readNatField?; rw [hT10 _ (by decide) (by decide), hT3 _ (by decide)])
      (fun s hs => Or.inr (by rw [hst10] at hs; injection hs with hs; exact hs.symm))
      (fun nO' hn => ⟨nO10, s_no10, by
        rw [hno0] at hn; injection hn with hn; subst hn
        cases hq : PtrBlock nO10 with
        | none =>
          by_cases h10 : aO10 = aOa
          · rw [hnoEq h10] at hq; exact hq.symm
          · obtain ⟨ob, ooff, g1, g2, _⟩ := hnoLt (by omega); rw [g2] at hq; cases hq
        | some b => exact (hsame b hq).symm⟩)
      (fun a ha => ⟨aO10, s_ao10, Or.inr (by rw [hao0] at ha; injection ha with ha; subst ha; exact hAO)⟩)
      (fun x hxs hx hxsb hxo => ?_)
    have hxst : x ≠ dw.stBid := fun e => hx (by rw [e]; exact hstO)
    have e5 := hob x hxst
    rw [hle310.2.2.1 x (by rw [e5]; exact hxs) (touchesBlock_nil _) ?_ id, e5]
    rintro (e | e | ⟨_, e⟩)
    · exact hxsb e
    · exact hx e
    · exact hxo aOa nOa hao0 hno0 hAO e
  have hkeep : DeflateMain.DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] m3 →
      DeflateMain.DeflateSymRestAt prog gEnv m3 [.ptr sb soff, .int .i32 flush] m10 := by
    intro hs sb' soff' fl' dw' sn ha hi g1 g2
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    have eN : ∀ f, f ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) → f ≠ "status" →
        readNatField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" f =
          readNatField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" f :=
      fun f g1 g2 => by unfold readNatField?; rw [hT10 f g1 g2]
    have eB : readIntField? prog.tags m10 (.ptr dw.stBid 0) "internal_state" "block_start" =
        readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "block_start" := by
      unfold readIntField?; rw [hT10 _ (by decide) (by decide)]
    rw [eN _ (by decide) (by decide)] at g1
    obtain ⟨bs, ss, b1, b2, b3⟩ := hs sb soff flush dw sn rfl hinv3 g1 g2
    exact ⟨bs, ss, eB.trans b1, (eN _ (by decide) (by decide)).trans b2, b3⟩
  have hlex : dmLex prog m3 m10 sb soff flush dw := by
    intro _ aI0 aI' aO0 h1 h2 _ _
    rw [hai3] at h1; injection h1 with h1; subst h1
    rw [hai10] at h2; injection h2 with h2; subst h2
    exact (hLt _).2.2
  refine ⟨⟨⟨hC, hprog, hinv10, hextra, hlf10, fun _ _ _ hpd => ?_,
    fun h6' => (by rw [hst10] at h6'; cases h6'), fun h6' => (by rw [hs3] at h6'; cases h6'), hkeep, S.errno⟩,
    by rw [hst10]; decide, hpd10, hhdr, hlex,
    ⟨fun _ hs5 hlt5 => by rw [hst10] at hs5; injection hs5 with hs5; omega,
     fun aI3 aIm _ _ _ r1 r2 _ _ _ _ => Or.inr (by
      rw [hai3] at r1; injection r1 with r1; subst r1
      rw [hai10] at r2; injection r2 with r2; subst r2
      apply dm_t5_lt3 <;> simp only <;> unfold deflateEmitTuple <;>
      simp only [hTN "lookahead" (by decide) (by decide),
        hTN "match_available" (by decide) (by decide),
        hTI "level" (by decide) (by decide),
        hTN "strstart" (by decide) (by decide),
        hTI "block_start" (by decide) (by decide),
        hTN "sym_next" (by decide) (by decide),
        hTI "wrap" (by decide) (by decide), hst10, hs3, Option.getD_some] <;>
      simp [deflatePhaseRank]),
     fun _ _ _ hs _ _ => by
      rw [hst10] at hs; injection hs with hs; subst hs
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩⟩, hinv10⟩
  rw [hp3] at hpd; injection hpd with hpd; exact absurd hpd hp30

/-- `DMInitExitsB`, proved. -/
theorem dmInitExitsB_proved {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DMInitExitsB prog gEnv m0 os0 where
  retB := dmInitRetB_of h (dmInitRetBMeas_proved h)
  fallB := dmInitFallB_of h

end Zlib.Proof
