import Zlib.Proof.Deflate.Main.Mid5

/-!
# `deflate()` — `DMMidOf5Fl` (`Zlib.Proof.DeflateMainMid5Fl`): the gzip-states entry predicate when the leading
`flush_pending` produced output and the INIT_STATE block is skipped (`FrozenFlushPendingPost m3 m4`, then the
optional `status = BUSY_STATE` write `m4 → m5`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

theorem dm_t5_lt34 (a b : Nat × Nat × Nat × Nat × Nat) (e1 : a.1 = b.1) (e2 : a.2.1 = b.2.1)
    (h3 : a.2.2.1 ≤ b.2.2.1) (h4 : a.2.2.2.1 < b.2.2.2.1) : Tuple5Lt a b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  simp only at e1 e2 h3 h4
  simp only [Tuple5Lt]
  omega

theorem dmMidOf5Fl_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) : DMMidOf5Fl prog gEnv m0 os0 := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 p hp
    hp0' hfp hao4 hfc m5 h6 hinv5 hne42
  have hpp : ∃ p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p ∧ p ≠ 0 := ⟨p, hp, hp0'⟩
  have hob : ∀ x, x ≠ st → m3.blocks x = m.blocks x := fun x hxn => (hmut.2.1 x hxn).trans (hmu.2 x)
  subst hdw
  have hok_d := internalStateLayoutOK_of_init h
  have hpre0 := hpre
  obtain ⟨hlib, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd, hpt, htc, hinv0, _, _, _, hown, hgz, _, _,
    hsbo, hfr, _, _, hni, hai, hno, hao0, _, hwro, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
  have hstO : dw0.stBid ∈ dw0.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, _, _⟩ := hinv.owned_heap dw0.stBid hstO
  have hstc : mc.blocks dw0.stBid = some stblk := (hmu.2 _).trans hstb
  have hne : dw0.stBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfr dw0.stBid hstO).2
  have hsbne : sb ≠ dw0.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hS3 : m3.blocks sb = m.blocks sb := hob sb hsbne
  -- `bi_valid < 8` at `m3` (correction 10)
  have hbv8 : ∀ bv, readNatField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "bi_valid" = some bv →
      bv < 8 := by
    intro bv hbv
    obtain ⟨_, _, _, _, _, _, _, _, _, r4, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩ := hpos
    obtain ⟨_, _, _, _, sn, se, _, _, _, _, bvI, _, _, _, _, _, _, _, _, r7, r8, _, _, _, _, r13, _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hlt := hx.biValid rfl hinv r7 r8 q5 q1 r4 r13
    have heq : readField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "bi_valid" =
        readField? prog.tags m (.ptr dw0.stBid 0) "internal_state" "bi_valid" :=
      (dm_lf_rf h hmut hstc hne _ (by decide)).trans (readField?_congr_block _ (hmu.2 _))
    have hrf := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl r13
    have hnat : readNatField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "bi_valid" = some bvI.toNat := by
      unfold readNatField?; rw [heq, hrf]
      obtain ⟨k, rfl⟩ : ∃ k : Nat, bvI = k := ⟨bvI.toNat, by omega⟩
      simp [IntKind.signed, dm_toInt_small' k (by omega)]
    rw [hnat] at hbv; injection hbv with hbv; omega
  -- `flush_pending` post
  obtain ⟨⟨_, _, hlib4, sp4, sb4, soff4, dw4, nO3, nO4, aO3, aO4, pend, pend', bv, bv', hargs4, hpt4, hinvA, hinv4,
    hacc4, hsf, hstf, hno3, hao3, hno4, hao4', hpd3, hpd4, hbv3, hbv4, hbvE, _, hlenA, hlenB, _, _, hlenP, hpor4, hfp4,
    hspp4, hnhl4⟩, sbF, soffF, dwF, nOF, aOF, pendF, bvF, mrF, mbF, hargsF, hinvF, hnoF, haoF, hpdF, hbvF, hleF,
    hfootF, hfpE⟩ := hfp
  injection hargs4 with e3 _; subst e3; injection hpt4 with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv3 hinvA; subst e5
  injection hargsF with e6 _; injection e6 with e6 e7; subst e6 e7
  have e8 := deflateStateInv_unique_de hinv3 hinvF; subst e8
  -- unify the reads
  have eN3 : nO3 = nO := by
    have := (readField?_congr_block _ hS3).symm.trans hno3; rw [hno] at this; exact (Option.some.inj this).symm
  have eA3 : aO3 = aO := by
    have := (readNatField?_congr_block _ hS3).symm.trans hao3; rw [hao0] at this; exact (Option.some.inj this).symm
  have eNF : nOF = nO := by
    have := (readField?_congr_block _ hS3).symm.trans hnoF; rw [hno] at this; exact (Option.some.inj this).symm
  have eAF : aOF = aO := by
    have := (readNatField?_congr_block _ hS3).symm.trans haoF; rw [hao0] at this; exact (Option.some.inj this).symm
  have ePF : pendF = pend := by rw [hpd3] at hpdF; exact (Option.some.inj hpdF).symm
  have eBF : bvF = bv := by rw [hbv3] at hbvF; exact (Option.some.inj hbvF).symm
  subst eN3 eA3 eNF eAF ePF eBF
  have hbvlt := hbv8 _ hbv3
  have hAO : aOF ≠ 0 := fun h0 => hao (by rw [hao0, h0])
  obtain ⟨p0, hp0, hp0ne⟩ := hpp
  have ep : p0 = pendF := by rw [hpd3] at hp0; exact (Option.some.inj hp0).symm
  subst ep
  have h16 : ¬ bvF = 16 := by omega
  have h8 : ¬ 8 ≤ bvF := by omega
  simp only [h16, h8, ↓reduceIte, Nat.add_zero] at hlenA hlenB hlenP hfootF hfp4 hspp4
  have hA4ne : aO4 ≠ 0 := fun h0 => hao4 (by rw [hao4', h0])
  have hlenp : min p0 aOF = p0 := by omega
  have hpend0 : pend' = 0 := by omega
  rw [hlenp] at hlenB hlenP hfootF hfp4 hspp4
  obtain ⟨ob, ooff, hnOb, hnO4, hrd4, hpor4o, hwr4⟩ := hlenP (by omega)
  have hA4lt : aO4 < aOF := by omega
  obtain ⟨st4blk, hst4, hst4k, _⟩ := hinv4.owned_heap dw0.stBid hstO
  obtain ⟨st3blk, hst3, _, hst3p⟩ := hinv3.owned_heap dw0.stBid hstO
  have key6 : MemMutRange m4 m5 dw0.stBid 8 12 ∧
      (readIntField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" "status" =
        readIntField? prog.tags m4 (.ptr dw0.stBid 0) "internal_state" "status" ∨
       (readIntField? prog.tags m4 (.ptr dw0.stBid 0) "internal_state" "status" = some 42 ∧
        readIntField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" "status" = some 113)) := by
    rcases h6 with e54 | ⟨hs42, _, hm, hs113⟩
    · subst e54; exact ⟨⟨Nat.le_refl _, fun _ _ => rfl, fun blk hb => ⟨blk, hb, BlockMetaEq.refl _, fun _ _ => rfl⟩⟩,
        Or.inl rfl⟩
    · exact ⟨hm, Or.inr ⟨hs42, hs113⟩⟩
  obtain ⟨hm5, hstat5⟩ := key6
  have hob5 : ∀ x, x ≠ dw0.stBid → m5.blocks x = m4.blocks x := hm5.2.1
  have hS5 : m5.blocks sb = m4.blocks sb := hob5 sb hsbne
  have hobne : ob ≠ dw0.stBid := by
    rcases hwro with h0 | ⟨_, hdj⟩
    · exact absurd h0 hAO
    · exact fun e => hdj ob (by rw [hnOb]; rfl) (Or.inl (by rw [e]; exact hstO))
  have hT45 := dm_st_rf h hm5 hst4 hne
  have hT5 : ∀ fld, fld ≠ "status" → fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld =
        readField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld h1 h2 => (hT45 fld h1).trans (hstf fld h2)
  have hT5N : ∀ fld, fld ≠ "status" → fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readNatField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld =
        readNatField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld h1 h2 => by unfold readNatField?; rw [hT5 fld h1 h2]
  have hT5I : ∀ fld, fld ≠ "status" → fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readIntField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld =
        readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld h1 h2 => by unfold readIntField?; rw [hT5 fld h1 h2]
  have hpd5 : readNatField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" "pending" = some 0 := by
    unfold readNatField? at hpd4 ⊢; rw [hT45 _ (by decide)]; rw [← hpend0]; exact hpd4
  have hT3 : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld hf => (dm_lf_rf h hmut hstc hne fld hf).trans (readField?_congr_block _ (hmu.2 _))
  have hsl3 : DeflateRestSlack prog.tags m3 dw0 :=
    dm_slack_lf hinv hT3 (dm_lf_new hrd f1 f2) (dm_pre_slack hpre0 hinv)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r13bv, _⟩ :=
    hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb48 : bv' < 8 := by simp only [h16, h8, ↓reduceIte] at hbvE; omega
  have hsl4 : DeflateRestSlack prog.tags m4 dw0 :=
    dm_slack_ffp hsl3 (fun fld h1 h2 => hstf fld (by
      simp only [restSlackFields, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl h2)) ⟨_, r13bv⟩ hbv4 hb48
  have hsl5 : DeflateRestSlack prog.tags m5 dw0 :=
    dm_slack_st (fun f _ h => hT45 f h) (fun v hv hlt => by
      rcases hstat5 with e | ⟨_, h113⟩
      · rw [← e]; exact hv
      · rw [h113] at hv; injection hv with hv; omega)
      (by rcases hstat5 with e | ⟨h42, _⟩
          · obtain ⟨_, _, _, _, _, _, _, _, hstx, _⟩ := hinv4.1
            obtain ⟨v, hv, _⟩ := hstx; exact ⟨v, hv⟩
          · exact ⟨_, h42⟩)
      (fun v hv _ => by
        rcases hstat5 with e | ⟨_, h113⟩
        · exact Or.inl (by rw [← e]; exact hv)
        · rw [h113] at hv; injection hv with hv; omega)
      (fun hv => by
        rcases hstat5 with e | ⟨_, h113⟩
        · exact Or.inr (by rw [← e]; exact hv)
        · rw [h113] at hv; injection hv with hv; omega) hsl4
  have hlib5 := LocalEffect.to_libGlobalsOk hlib4 (LocalEffect.of_memMutRange (os := os) hm5 (by simp [hst4]))
    (fun b hb _ => ⟨fun ht => (by
      rcases ht with ⟨r, hr, h1⟩
      simp only [List.mem_singleton] at hr; subst hr; dsimp only at h1; subst h1
      rw [Option.isNone_iff_eq_none.mp (hfr dw0.stBid hstO).1] at hb; simp at hb), id, id⟩)
  obtain ⟨wrap0, hwrap3, _⟩ := hinv3.1.2.2.2.2.2.2.2.2.2.1
  have hgz3 : readField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "gzhead" = some hd :=
    (hT3 _ (by decide)).trans hgz
  have hSF5 : ∀ fld, readField? prog.tags m5 (.ptr sb soff) "z_stream_s" fld =
      readField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld := fun _ => readField?_congr_block _ hS5
  have hSN5 : ∀ fld, readNatField? prog.tags m5 (.ptr sb soff) "z_stream_s" fld =
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld := fun _ => readNatField?_congr_block _ hS5
  have hSI5 : ∀ fld, readIntField? prog.tags m5 (.ptr sb soff) "z_stream_s" fld =
      readIntField? prog.tags m4 (.ptr sb soff) "z_stream_s" fld := fun _ => readIntField?_congr_block _ hS5
  have hni3 : readField? prog.tags m3 (.ptr sb soff) "z_stream_s" "next_in" = some nI :=
    (readField?_congr_block _ hS3).trans hni
  have hai3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some aI :=
    (readNatField?_congr_block _ hS3).trans hai
  have hni5 : readField? prog.tags m5 (.ptr sb soff) "z_stream_s" "next_in" = some nI :=
    (hSF5 _).trans ((hsf "next_in" (by simp)).trans hni3)
  have hai5 : readNatField? prog.tags m5 (.ptr sb soff) "z_stream_s" "avail_in" = some aI := by
    have := hai3; unfold readNatField? at this ⊢; rw [hSF5, hsf "avail_in" (by simp)]; exact this
  have hlf3 : readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField?; rw [hrd]; simp
  have hst43 : readIntField? prog.tags m4 (.ptr dw0.stBid 0) "internal_state" "status" =
      readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "status" := by
    unfold readIntField?; rw [hstf "status" (by decide)]
  have hrank : ∀ w : Int,
      deflatePhaseRank ((readIntField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" "status").getD 0) w ≤
      deflatePhaseRank ((readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "status").getD 0) w := by
    intro w
    rcases hstat5 with e | ⟨e1, e2⟩
    · rw [e, hst43]; exact Nat.le_refl _
    · rw [e2, ← hst43, e1]; simp [deflatePhaseRank]
  have hTup : Tuple5Lt (deflateEmitTuple prog.tags m5 dw0 aI flush.toInt)
      (deflateEmitTuple prog.tags m3 dw0 aI flush.toInt) := by
    have hr := hrank ((readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "wrap").getD 0)
    apply dm_t5_lt34 <;> unfold deflateEmitTuple <;>
      simp only [hT5N "lookahead" (by decide) (by decide), hT5N "match_available" (by decide) (by decide),
        hT5I "level" (by decide) (by decide), hT5N "strstart" (by decide) (by decide),
        hT5I "block_start" (by decide) (by decide), hT5N "sym_next" (by decide) (by decide),
        hT5I "wrap" (by decide) (by decide), hpd5, hp0, Option.getD_some] <;> omega
  have hmapS : ∀ b, (b = sb ∨ b = dw0.stBid ∨ (False ∧ b = dw0.pbufBid) ∨ (p0 > 0 ∧ PtrBlock nOF = some b)) →
      (b = sb ∨ b ∈ dw0.ownedList ∨ (aO4 < aOF ∧ PtrBlock nOF = some b)) := by
    rintro b (e | e | ⟨hf, _⟩ | ⟨_, e⟩)
    · exact Or.inl e
    · exact Or.inr (Or.inl (e ▸ hstO))
    · exact hf.elim
    · exact Or.inr (Or.inr ⟨hA4lt, e⟩)
  have hro : ∀ b blk, m3.blocks b = some blk → blk.perm = .ro →
      b ≠ dw0.stBid ∧ ¬ (b = sb ∨ b = dw0.stBid ∨ (False ∧ b = dw0.pbufBid) ∨ (p0 > 0 ∧ PtrBlock nOF = some b)) := by
    intro b blk hb hp
    have hnst : b ≠ dw0.stBid := fun e => by subst e; rw [hst3] at hb; cases hb; rw [hst3p] at hp; cases hp
    refine ⟨hnst, ?_⟩
    rintro (e | e | ⟨hf, _⟩ | ⟨_, e⟩)
    · subst e
      rcases htc with ⟨b', o', blk', hp', hb', hperm, _⟩; injection hp' with e1 _; subst e1
      rw [hS3, hb'] at hb; cases hb; rw [hperm] at hp; cases hp
    · exact hnst e
    · exact hf.elim
    · rcases hwro with h0 | ⟨⟨b', o', blk', hp', hb', hperm, _⟩, hdj⟩
      · exact hAO h0
      · subst hp'; cases e
        have hne' : b ≠ dw0.stBid := hnst
        rw [hob b hne', hb'] at hb; cases hb; rw [hperm] at hp; cases hp
  have hobB : ∀ blk, m4.blocks ob = some blk → m5.blocks ob = some blk :=
    fun blk hb => (hob5 ob hobne).trans hb
  obtain ⟨blk4o, hob4⟩ : ∃ blk, m4.blocks ob = some blk := by
    obtain ⟨b', o', blk', hp', hb', _⟩ := hrd4; rw [hnOb] at hp'; injection hp' with e1 _; subst e1; exact ⟨_, hb'⟩
  have hC : FrozenDeflatePostC prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] (.int .i32 (-2)) m5 os := by
    refine ⟨⟨rfl, hlib5, .ptr sb soff, flush, -2, rfl, rfl, Or.inr ⟨sb, soff, dw0, nI, nI, nOF, nO4, aI, aI, aOF, aO4,
      wrap0, hd, rfl, hinv3, hinv5, fun h0 => ?_, hwrap3, hgz3, (hT5 _ (by decide) (by decide)).trans hgz3,
      fun hw => ⟨wrap0, (hT5I "wrap" (by decide) (by decide)).trans hwrap3, hw⟩,
      hni3, hai3, hno3, hao3, hni5, hai5, (hSF5 _).trans hno4, (hSN5 _).trans hao4', Nat.le_refl _, by omega,
      fun _ => rfl, fun h0 => absurd h0 (Nat.lt_irrefl _), fun h0 => absurd h0 (by omega), fun _ => ?_,
      fun h0 => absurd h0 hAO, fun _ _ _ _ _ h0 => absurd h0 (by decide),
      fun _ _ _ _ => ⟨fun _ => Or.inr hTup, fun _ _ => hTup⟩,
      fun _ _ _ _ hne _ _ => absurd (by decide) hne,
      fun msg0 hm0 hok0 => ⟨msg0, (hSF5 _).trans ((hsf "msg" (by simp)).trans hm0), ?_⟩,
      hpor4.trans (PreservesOutsideRange.of_blocks_eq hS5), ?_, ?_, ?_⟩⟩,
      .ptr sb soff, mrF ++ [(dw0.stBid, 8, 12)], mbF, rfl,
      dm_le_norm (hleF.trans (LocalEffect.of_memMutRange (os := os) hm5 (by simp [hst4])))
        (fun b => by simp) (fun b => by simp) (fun b => by simp),
      ⟨fun h0 => Val.noConfusion h0, fun sb2 soff2 dw2 nextOut availOut availOut' hp2 hi2 hno2 hao2 hao2' b hb => ?_⟩⟩
    · rcases hacc4 h0 with ⟨⟨a, ha⟩, ⟨b', hb'⟩, ⟨c, hc⟩, ⟨d, hd'⟩⟩
      exact ⟨⟨a, (hSN5 _).trans ha⟩, ⟨b', (hSN5 _).trans hb'⟩, ⟨c, (hSN5 _).trans hc⟩, ⟨d, (hSI5 _).trans hd'⟩⟩
    · have hlen' : aOF - aO4 = p0 := by omega
      have hlenI : ((aOF : Int) - (aO4 : Int)) = ((p0 : Nat) : Int) := by omega
      refine ⟨ob, ooff, hnOb, by rw [hlenI]; exact hnO4, ?_, ?_, ?_⟩
      · rw [hlen']
        rcases hrd4 with ⟨b', o', blk', hp', hb', rest⟩
        rw [hnOb] at hp'; injection hp' with e1 e2; subst e1 e2
        exact ⟨_, _, blk', by rw [hnOb], hobB _ hb', rest⟩
      · exact hpor4o.trans (PreservesOutsideRange.of_blocks_eq ((hobB _ hob4).trans hob4.symm))
      · rcases hwr4 with h0 | ⟨b', o', blk', hp', hb', rest⟩
        · exact Or.inl h0
        · rw [hnO4] at hp'; injection hp' with e1 e2; subst e1
          exact Or.inr ⟨_, _, blk', by rw [hnO4, e2], hobB _ hb', rest⟩
    · rcases hok0 with h0 | ⟨mb0, mblk0, rfl, hmb0, hk0, hp0', hcs⟩
      · exact Or.inl h0
      obtain ⟨hnst, hnS⟩ := hro mb0 mblk0 hmb0 hp0'
      have h4 : m4.blocks mb0 = m3.blocks mb0 := hfp4.1 mb0 (by simp [hmb0]) hnS
      have h5 : m5.blocks mb0 = m3.blocks mb0 := (hob5 _ hnst).trans h4
      refine Or.inr ⟨mb0, mblk0, rfl, h5.trans hmb0, hk0, hp0', ?_⟩
      obtain ⟨b2, off2, len2, e7, hs⟩ := hcs
      injection e7 with e7 e8; subst e7 e8
      exact ⟨_, _, len2, rfl, by unfold Mem.strlenAt at hs ⊢; rw [h5]; exact hs⟩
    · refine ⟨fun b hs hnS => ?_, fun b blk hb1 hb2 hnS => ?_⟩
      · have hbne : b ≠ dw0.stBid := fun e => hnS (Or.inr (Or.inl (e ▸ hstO)))
        rw [hob5 b hbne]; exact hfp4.1 b hs (fun hh => hnS (hmapS b hh))
      · have hbne : b ≠ dw0.stBid := fun e => hnS (Or.inr (Or.inl (e ▸ hstO)))
        exact hfp4.2 b blk hb1 ((hob5 b hbne).symm.trans hb2) (fun hh => hnS (hmapS b hh))
    · refine ⟨Nat.le_trans hspp4.1 hm5.1, fun b blk hb hk => ?_⟩
      obtain ⟨h1, blk', h2, h3⟩ := hspp4.2 b blk hb hk
      have hbne : b ≠ dw0.stBid := fun e => by subst e; rw [hst4] at h2; cases h2; rw [hst4k] at h3; cases h3
      exact ⟨fun hn => (hob5 b hbne).trans (h1 (fun hh => hn (hh.imp id fun ⟨_, e⟩ => ⟨hA4lt, e⟩))), blk',
        (hob5 b hbne).trans h2, h3⟩
    · refine ⟨fun b blk hb hk => ?_, hsl5⟩
      by_cases hbe : b = dw0.stBid
      · exact Or.inr (hbe ▸ hstO)
      · rcases hnhl4 b blk ((hob5 b hbe).symm.trans hb) hk with hs | hf
        · exact Or.inl hs
        · exact hf.elim
    · injection hp2 with e1 e2; subst e1 e2
      have e3 := deflateStateInv_unique_de hinv3 hi2; subst e3
      have eN : nextOut = nOF := by rw [hno3] at hno2; exact (Option.some.inj hno2).symm
      have eA : availOut = aOF := by rw [hao3] at hao2; exact (Option.some.inj hao2).symm
      have eA' : availOut' = aO4 := by rw [(hSN5 _).trans hao4'] at hao2'; exact (Option.some.inj hao2').symm
      subst eN eA eA'
      rcases hb with ⟨rr, hr, h1⟩ | hmb
      · rcases List.mem_append.mp hr with hr | hr
        · exact hmapS b (hfootF b (Or.inl ⟨rr, hr, h1⟩))
        · simp only [List.mem_singleton] at hr; subst hr
          exact Or.inr (Or.inl (h1 ▸ hstO))
      · exact hmapS b (hfootF b (Or.inr hmb))
  have hprog : DeflateProgressG prog gEnv m3 [.ptr sb soff, .int .i32 flush] m5 := by
    intro sb' soff' dw fl aI0 aI' aO aO' ha hi hg f0 f5 h1 h2 h3 h4 hlt _
    obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    rw [show aI0 = aI by rw [hai3] at h1; exact (Option.some.inj h1).symm,
      show aI' = aI by rw [hai5] at h2; exact (Option.some.inj h2).symm]
    have hr := hrank ((readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "wrap").getD 0)
    apply dm_t5_lt34 <;> unfold deflateFlushMeasure deflateEmitTuple <;>
      simp only [hT5N "lookahead" (by decide) (by decide), hT5N "match_available" (by decide) (by decide),
        hT5I "level" (by decide) (by decide), hT5N "strstart" (by decide) (by decide),
        hT5I "block_start" (by decide) (by decide), hT5N "sym_next" (by decide) (by decide),
        hT5I "wrap" (by decide) (by decide), hT5I "last_flush" (by decide) (by decide), hpd5, hp0, hlf3,
        Option.getD_some, true_or, ↓reduceIte, Nat.add_zero] <;> omega
  have hnd := hinv.1.1
  simp only [DeflateWitness.ownedList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, _, n3, _⟩, ⟨n5, _⟩, _⟩ := hnd
  have hH3 : m3.blocks dw0.headBid = m.blocks dw0.headBid := hob _ (Ne.symm n3)
  obtain ⟨hdblk3, hhdb3, _⟩ := hinv3.owned_heap dw0.headBid (by simp [DeflateWitness.ownedList])
  have hH4 : m4.blocks dw0.headBid = m3.blocks dw0.headBid := by
    refine hfp4.1 _ (by simp [hhdb3]) ?_
    rintro (e | e | ⟨hf, _⟩ | ⟨_, e⟩)
    · exact hsbo (e ▸ (by simp [DeflateWitness.ownedList]))
    · exact n3 e.symm
    · exact hf
    · rcases hwro with h0 | ⟨_, hdj⟩
      · exact hAO h0
      · exact hdj _ e (Or.inl (by simp [DeflateWitness.ownedList]))
  have hH5 : m5.blocks dw0.headBid = m.blocks dw0.headBid := ((hob5 _ (Ne.symm n3)).trans hH4).trans hH3
  have hTN : ∀ fld, fld ≠ "status" → fld ≠ "last_flush" →
      fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readNatField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld =
        readNatField? prog.tags m (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld h1 h2 h3 => by unfold readNatField?; rw [hT5 fld h1 h3, hT3 fld h2]
  have hTI : ∀ fld, fld ≠ "status" → fld ≠ "last_flush" →
      fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readIntField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld =
        readIntField? prog.tags m (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld h1 h2 h3 => by unfold readIntField?; rw [hT5 fld h1 h3, hT3 fld h2]
  have hlf5 : readIntField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    rw [hT5I _ (by decide) (by decide)]; exact hlf3
  have hextra : DMExtra prog gEnv m0 m5 [.ptr sb soff, .int .i32 flush] := by
    refine ⟨hx.zerr, fun sb' soff' fl' dw' ha hi sn se ss bs lvl bv r1 r2 r3 r4 r5 r6 => ?_,
      fun sb' soff' fl' dw' ha hi lf' hlf' => ?_, fun sb' soff' fl' dw' ha hi hp => ?_,
      fun sb' soff' fl' dw' ha hi lvl mt hl hm hc => ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv5 hi; subst e
      exact dm_slack_st6 hi hsl5 sn se ss bs lvl bv r1 r2 r3 r4 r5 r6
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv5 hi; subst e
      rw [hlf5] at hlf'; injection hlf' with e; subst e; omega
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv5 hi; subst e
      obtain ⟨lb, pbs, pOut, pd, _, _, _, _, _, _, _, _, _, r1, r2, _, r4, r5, _, _, _, _, _, _, _, _, _, k1, _, k3, _,
        _, _, _, _, k9, _⟩ := hinv5.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have epd : pd = 0 := by rw [hp] at r5; exact (Option.some.inj r5).symm
      have epo : pOut = 0 := k9 epd
      subst epo; simpa using r4
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv5 hi; subst e
      have hm11 := hx.m11 _ _ _ dw0 rfl hinv lvl mt ((hTI _ (by decide) (by decide) (by decide)).symm.trans hl)
        ((hTN _ (by decide) (by decide) (by decide)).symm.trans hm) hc
      intro ss look hs q1 q2 q3 i hi'
      obtain ⟨hv, e, hb⟩ := hm11 ss look hs ((hTN _ (by decide) (by decide) (by decide)).symm.trans q1)
        ((hTN _ (by decide) (by decide) (by decide)).symm.trans q2)
        ((hTN _ (by decide) (by decide) (by decide)).symm.trans q3) i hi'
      exact ⟨hv, by rw [readVal_eq_of_blocks_eq _ hH5]; exact e, hb⟩
  have hhdr2 : dmHdr prog m5 sb soff dw0 ∧ (dmGzIdx prog m dw0 → dmGzIdx prog m5 dw0) := by
    refine dm_hdr_transport2 (dm_hdr_of_pre hpre0 hinv)
      ((hT5 _ (by decide) (by decide)).trans (hT3 _ (by decide)))
      (by unfold readNatField?; rw [hT5 _ (by decide) (by decide), hT3 _ (by decide)]) (fun s hs => ?_)
      (fun nO hn => ⟨nO4, (hSF5 _).trans hno4, by
        rw [hno] at hn; injection hn with hn; subst hn; rw [hnO4, hnOb]; rfl⟩)
      (fun a ha => ⟨aO4, (hSN5 _).trans hao4', Or.inr (by
        rw [hao0] at ha; injection ha with ha; subst ha; exact hAO)⟩)
      (fun x hxs hx hxsb hxo => ?_)
    · have e3 : readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "status" =
          readIntField? prog.tags m (.ptr dw0.stBid 0) "internal_state" "status" := by
        unfold readIntField?; rw [hT3 _ (by decide)]
      rcases hstat5 with e | ⟨_, e2⟩
      · left; rw [← e3, ← hst43, ← e]; exact hs
      · right; rw [e2] at hs; injection hs with hs; exact hs.symm
    · have hxst : x ≠ dw0.stBid := fun e => hx (e ▸ hstO)
      have h3x : m3.blocks x = m.blocks x := hob x hxst
      rw [hob5 x hxst, hfp4.1 x (by rw [h3x]; exact hxs) ?_, h3x]
      rintro (e | e | ⟨hf, _⟩ | ⟨_, e⟩)
      · exact hxsb e
      · exact hxst e
      · exact hf.elim
      · exact hxo aOF nOF hao0 hno hAO e
  have hhdr := hhdr2.1
  have hgzi5 := hhdr2.2 (dm_gzidx_of_pre hpre0 hinv)
  have hlex : dmLex prog m3 m5 sb soff flush dw0 := by
    intro _ aI aI' aO h1 h2 h3 h4
    rw [hao3] at h3; rw [(hSN5 _).trans hao4'] at h4
    injection h3 with h3; injection h4 with h4; omega
  refine ⟨⟨hC, hprog, hinv5, hextra, hlf5, fun _ _ _ hp3 => ?_, fun h6' => ?_,
    dm_fc_of h (hstf "status" (by decide)) (by unfold readNatField?; rw [hsf "avail_in" (by simp)]) hfc,
    fun hs sb' soff' fl' dw' sn ha hi g1 g2 => ?_, fun he => (hfpE he).congr (hob5 _ (Ne.symm hne))⟩,
    hne42, hpd5, hhdr, hlex, fun st5 hs5 hlt5 => ?_,
    fun _ _ _ _ _ _ _ h3 h4 h5 _ => Or.inl (by
      rw [hao3] at h3; injection h3 with h3; subst h3
      rw [(hSN5 _).trans hao4'] at h4; injection h4 with h4; subst h4
      rw [hpd3] at h5; injection h5 with h5; subst h5
      omega), hgzi5⟩
  · rw [hp0] at hp3; injection hp3 with e; exact hp0ne e
  · rcases hstat5 with e | ⟨_, e2⟩
    · rw [← hst43, ← e]; exact h6'
    · rw [e2] at h6'; cases h6'
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    have eN : ∀ f, f ≠ "status" → f ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
        readNatField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" f =
          readNatField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" f :=
      fun f h1 h2 => by unfold readNatField?; rw [hT5 f h1 h2]
    have eI : ∀ f, f ≠ "status" → f ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
        readIntField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" f =
          readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" f :=
      fun f h1 h2 => by unfold readIntField?; rw [hT5 f h1 h2]
    rw [eN _ (by decide) (by decide)] at g1
    obtain ⟨bs', ss', b1, b2, b3⟩ := hs _ _ _ dw0 sn rfl hinv3 g1 g2
    exact ⟨bs', ss', (eI _ (by decide) (by decide)).trans b1, (eN _ (by decide) (by decide)).trans b2, b3⟩
  · obtain ⟨sn0, _, _, _, _, _, _, _, _, st0, _, rsn, _, _, rst, _, _, i7, _⟩ := dm_slack_full hinv5 hsl5
    rw [rst] at hs5; injection hs5 with hs5; subst hs5
    rw [rsn, i7 hlt5]

end Zlib.Proof
