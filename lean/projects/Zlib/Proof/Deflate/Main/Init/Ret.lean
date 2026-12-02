import Zlib.Proof.Deflate.Main.Init.Fall

/-!
# `deflate()` — INIT_STATE tail, the `pending != 0` return (`Zlib.Proof.DeflateMainInitRet`)

`dmIRet_a`: `s->last_flush = -1; return Z_OK;` after the second `flush_pending` left bytes pending, in the case that
the leading block did not flush (`m4 = m3`, `pending = 0` at entry).
-/

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem dmIRet_a {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m mc m3 : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId}
    {lf : Int} {dw : DeflateWitness} {m4 m5 : Mem} {hv : BitVec IntKind.u32.bits} {m6 m7 m7' m8 m9 m10 m11 : Mem} {p : Nat}
    (E : DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6)
    (C : DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st)
    (hfp : FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os)
    (hpd10 : readNatField? prog.tags m10 (.ptr st 0) "internal_state" "pending" = some p) (hpne : p ≠ 0)
    (hm11 : MemMutRange m10 m11 st 76 80)
    (hrd11 : readField? prog.tags m11 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)))
    (h4a : m4 = m3 ∧ readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some 0 ∧
      (readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some 0 → lf = flush.toInt →
        flush.toInt ≠ 4 → False)) :
    (dmIK prog gEnv m0 os0 m3 os sb soff flush st lf dw).onReturn (.int .i32 0) m11 os := by
  have hok_d := internalStateLayoutOK_of_init h
  have hok_s := zStreamLayoutOK_of_init h
  obtain ⟨F1, F2, F3, ⟨mrA, mbA, LA, hfA⟩, hinv9⟩ := dmI_frame h E C
  have P9 := dmI_por9 h E C
  have hst9 : readIntField? prog.tags m9 (.ptr st 0) "internal_state" "status" = some 113 := C.2.2.2.2.2
  obtain ⟨_, hsbo', hne', _⟩ := dmI_inv8 E C.1 C.2.1 C.2.2.1 C.2.2.2.1
  obtain ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3, h4, hfc, h6, hinv5, hs42,
    hpo⟩ := E
  obtain ⟨e43, hp0, hidle⟩ := h4a
  subst hdw
  subst e43
  -- `m5 = m4`: the BUSY write did not happen (status is 42 at `m5`)
  have e54 : m5 = m4 := by
    rcases h6 with e | ⟨_, _, _, hs113⟩
    · exact e
    · rw [hs113] at hs42; cases hs42
  subst e54
  obtain ⟨p9, hp9, hp9pos⟩ := dmI_pend9 h ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, rfl, hinv,
    hinv3, h4, hfc, h6, hinv5, hs42, hpo⟩ C hp0
  have hpre0 := hpre
  obtain ⟨hlib, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd, hpt, htc, hinv0, ⟨ti, hti⟩, ⟨to_, hto⟩,
    ⟨dt, hdt⟩, hown, hgz, hphase, hsbo, hfr, hm0, hsbe0, hni, hai, hno0, hao0, _, hwro, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
  have hstO : dw0.stBid ∈ dw0.ownedList := by simp [DeflateWitness.ownedList]
  have hpbO : dw0.pbufBid ∈ dw0.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, _, _⟩ := hinv.owned_heap dw0.stBid hstO
  have hstc : mc.blocks dw0.stBid = some stblk := (hmu.2 _).trans hstb
  have hne : dw0.stBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfr dw0.stBid hstO).2
  have hsbne : sb ≠ dw0.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hob : ∀ x, x ≠ dw0.stBid → m5.blocks x = m.blocks x := fun x hxn => (hmut.2.1 x hxn).trans (hmu.2 x)
  have hS3 : m5.blocks sb = m.blocks sb := hob sb hsbne
  have hAO : aO ≠ 0 := fun h0 => hao (by rw [hao0, h0])
  have hT3 : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld hf => (dm_lf_rf h hmut hstc hne fld hf).trans (readField?_congr_block _ (hmu.2 _))
  -- reads at `m5 (= m5)`
  have hni3 : readField? prog.tags m5 (.ptr sb soff) "z_stream_s" "next_in" = some nI :=
    (readField?_congr_block _ hS3).trans hni
  have hai3 : readNatField? prog.tags m5 (.ptr sb soff) "z_stream_s" "avail_in" = some aI :=
    (readNatField?_congr_block _ hS3).trans hai
  have hno3 : readField? prog.tags m5 (.ptr sb soff) "z_stream_s" "next_out" = some nO :=
    (readField?_congr_block _ hS3).trans hno0
  have hao3 : readNatField? prog.tags m5 (.ptr sb soff) "z_stream_s" "avail_out" = some aO :=
    (readNatField?_congr_block _ hS3).trans hao0
  -- `bi_valid < 8` at `m5`
  have hbv8 : ∀ bv, readNatField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" "bi_valid" = some bv →
      bv < 8 := by
    intro bv hbv
    obtain ⟨_, _, _, _, _, _, _, _, _, r4, _⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _⟩ := hpos
    obtain ⟨_, _, _, _, sn, se, _, _, _, _, bvI, _, _, _, _, _, _, _, _, r7, r8, _, _, _, _, r13, _⟩ :=
      hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hlt := hx.biValid rfl hinv r7 r8 q5 q1 r4 r13
    have hrf := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl r13
    have hnat : readNatField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" "bi_valid" = some bvI.toNat := by
      unfold readNatField?; rw [hT3 _ (by decide), hrf]
      obtain ⟨k, rfl⟩ : ∃ k : Nat, bvI = k := ⟨bvI.toNat, by omega⟩
      simp [IntKind.signed, dm_toInt_small' k (by omega)]
    rw [hnat] at hbv; injection hbv with hbv; omega
  -- reads at `m9`
  have hni9 := F2 "next_in" nI (by simp [dmSVF]) hni3
  have hno9 := F2 "next_out" nO (by simp [dmSVF]) hno3
  have hao9 : readNatField? prog.tags m9 (.ptr sb soff) "z_stream_s" "avail_out" = some aO := by
    obtain ⟨v, hv'⟩ := dm_rf_some_nat hao3
    have := F2 _ v (by simp [dmSVF]) hv'
    unfold readNatField? at hao3 ⊢; rw [this]; rw [hv'] at hao3; exact hao3
  have hai9 : readNatField? prog.tags m9 (.ptr sb soff) "z_stream_s" "avail_in" = some aI := by
    obtain ⟨v, hv'⟩ := dm_rf_some_nat hai3
    have := F2 _ v (by simp [dmSVF]) hv'
    unfold readNatField? at hai3 ⊢; rw [this]; rw [hv'] at hai3; exact hai3
  have hT9N : ∀ fld, fld ≠ "pending" → fld ≠ "status" →
      readNatField? prog.tags m9 (.ptr dw0.stBid 0) "internal_state" fld =
        readNatField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld h1 h2 => by unfold readNatField?; rw [F3 fld h1 h2]
  have hslack0 := dm_pre_slack hpre0 hinv
  clear hpre0 hphase
  -- `flush_pending` post
  obtain ⟨⟨_, _, hlib10, sp4, sb4, soff4, dw4, nO9', nO10, aO9', aO10, pend, pend', bv, bv', hargs4, hpt4, hinvA,
    hinv10, hacc10, hsf, hstf, hno9', hao9', hno10, hao10, hpd9, hpd10', hbv9, hbv10, hbvE, _, hlenA, hlenB, _, _,
    hlenP, hpor10, hfp10, hspp10, hnhl10⟩, sbF, soffF, dwF, nOF, aOF, pendF, bvF, mrF, mbF, hargsF, hinvF, hnoF, haoF,
    hpdF, hbvF, hleF, hfootF, hfpE⟩ := hfp
  injection hargs4 with e3 _; subst e3; injection hpt4 with e3 e4; subst e3 e4
  have e5 := deflateStateInv_unique_de hinv9 hinvA; subst e5
  injection hargsF with e6 _; injection e6 with e6 e7; subst e6 e7
  have e8 := deflateStateInv_unique_de hinv9 hinvF; subst e8
  have eN9 : nO9' = nO := by rw [hno9] at hno9'; exact (Option.some.inj hno9').symm
  have eA9 : aO9' = aO := by rw [hao9] at hao9'; exact (Option.some.inj hao9').symm
  have eNF : nOF = nO := by rw [hno9] at hnoF; exact (Option.some.inj hnoF).symm
  have eAF : aOF = aO := by rw [hao9] at haoF; exact (Option.some.inj haoF).symm
  have eP9 : pend = p9 := by rw [hp9] at hpd9; exact (Option.some.inj hpd9).symm
  have ePF : pendF = p9 := by rw [hp9] at hpdF; exact (Option.some.inj hpdF).symm
  have eBF : bvF = bv := by rw [hbv9] at hbvF; exact (Option.some.inj hbvF).symm
  subst eN9 eA9 eNF eAF eP9 ePF eBF
  have hbv93 : readNatField? prog.tags m9 (.ptr dw0.stBid 0) "internal_state" "bi_valid" =
      readNatField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" "bi_valid" := hT9N _ (by decide) (by decide)
  have hbvlt : bvF < 8 := hbv8 _ (hbv93 ▸ hbv9)
  have h16 : ¬ bvF = 16 := by omega
  have h8 : ¬ 8 ≤ bvF := by omega
  simp only [h16, h8, ↓reduceIte, Nat.add_zero] at hlenA hlenB hlenP hfootF hfp10 hspp10 hbvE
  have hpendp : pend' = p := by
    rw [hpd10] at hpd10'; exact (Option.some.inj hpd10').symm
  have hlenp : min pendF aOF = aOF := by omega
  rw [hlenp] at hlenA hlenB hlenP hfootF hfp10 hspp10
  obtain ⟨ob, ooff, hnOb, hnO10, hrd10, hpor10o, hwr10⟩ := hlenP (by omega)
  have hA10 : aO10 = 0 := by omega
  have hA10lt : aO10 < aOF := by omega
  -- field transport to `m10`
  have hT10 : ∀ fld, fld ≠ "pending" → fld ≠ "status" →
      fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags m10 (.ptr dw0.stBid 0) "internal_state" fld =
        readField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld h1 h2 h3 => (hstf fld h3).trans (F3 fld h1 h2)
  have hT10N : ∀ fld, fld ≠ "pending" → fld ≠ "status" →
      fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readNatField? prog.tags m10 (.ptr dw0.stBid 0) "internal_state" fld =
        readNatField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld h1 h2 h3 => by unfold readNatField?; rw [hT10 fld h1 h2 h3]
  have hT10I : ∀ fld, fld ≠ "pending" → fld ≠ "status" →
      fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readIntField? prog.tags m10 (.ptr dw0.stBid 0) "internal_state" fld =
        readIntField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld h1 h2 h3 => by unfold readIntField?; rw [hT10 fld h1 h2 h3]
  have hst10 : readIntField? prog.tags m10 (.ptr dw0.stBid 0) "internal_state" "status" = some 113 := by
    unfold readIntField? at hst9 ⊢; rw [hstf _ (by decide)]; exact hst9
  have hS10 : ∀ fld v, fld ∈ (["next_in", "avail_in", "total_in", "data_type", "msg"] : List String) →
      readField? prog.tags m5 (.ptr sb soff) "z_stream_s" fld = some v →
      readField? prog.tags m10 (.ptr sb soff) "z_stream_s" fld = some v := by
    intro fld v hf hv
    rw [hsf fld hf]
    refine F2 fld v ?_ hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [dmSVF]
  have hni10 := hS10 "next_in" nI (by simp) hni3
  have hai10 : readNatField? prog.tags m10 (.ptr sb soff) "z_stream_s" "avail_in" = some aI := by
    obtain ⟨v, hv'⟩ := dm_rf_some_nat hai3
    have := hS10 _ v (by simp) hv'
    unfold readNatField? at hai3 ⊢; rw [this]; rw [hv'] at hai3; exact hai3
  have hlf3 : readIntField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField?; rw [hrd]; simp
  have hlf10 : readIntField? prog.tags m10 (.ptr dw0.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    rw [hT10I _ (by decide) (by decide) (by decide)]; exact hlf3
  have hgz3 : readField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" "gzhead" = some hd :=
    (hT3 _ (by decide)).trans hgz
  have hgz10 := (hT10 "gzhead" (by decide) (by decide) (by decide)).trans hgz3
  obtain ⟨wrap0, hwrap3, _⟩ := hinv3.1.2.2.2.2.2.2.2.2.2.1
  have hTup : Tuple5Lt (deflateEmitTuple prog.tags m10 dw0 aI flush.toInt)
      (deflateEmitTuple prog.tags m5 dw0 aI flush.toInt) := by
    apply dm_t5_lt3 <;> unfold deflateEmitTuple <;>
      simp only [hT10N "lookahead" (by decide) (by decide) (by decide),
        hT10N "match_available" (by decide) (by decide) (by decide),
        hT10I "level" (by decide) (by decide) (by decide), hT10N "strstart" (by decide) (by decide) (by decide),
        hT10I "block_start" (by decide) (by decide) (by decide), hT10N "sym_next" (by decide) (by decide) (by decide),
        hT10I "wrap" (by decide) (by decide) (by decide), hst10, hs42, Option.getD_some] <;>
      simp [deflatePhaseRank]
  -- the combined local effect
  have LC := dm_le_trans0 LA hleF
  have hfC : ∀ b, (TouchesBlock (mrA ++ mrF) b ∨ (mbA b ∨ mbF b)) →
      b = sb ∨ b ∈ dw0.ownedList ∨ (aO10 < aOF ∧ PtrBlock nOF = some b) := by
    have hA : ∀ b, (b = sb ∨ b = dw0.stBid ∨ b = dw0.pbufBid) →
        b = sb ∨ b ∈ dw0.ownedList ∨ (aO10 < aOF ∧ PtrBlock nOF = some b) := by
      rintro b (e | e | e)
      · exact Or.inl e
      · exact Or.inr (Or.inl (e ▸ hstO))
      · exact Or.inr (Or.inl (e ▸ hpbO))
    have hF : ∀ b, (b = sb ∨ b = dw0.stBid ∨ False ∧ b = dw0.pbufBid ∨ aOF > 0 ∧ PtrBlock nOF = some b) →
        b = sb ∨ b ∈ dw0.ownedList ∨ (aO10 < aOF ∧ PtrBlock nOF = some b) := by
      rintro b (e | e | ⟨hf, _⟩ | ⟨_, e⟩)
      · exact Or.inl e
      · exact Or.inr (Or.inl (e ▸ hstO))
      · exact hf.elim
      · exact Or.inr (Or.inr ⟨hA10lt, e⟩)
    rintro b (⟨r, hr, e⟩ | hb | hb)
    · rcases List.mem_append.mp hr with hr | hr
      · exact hA b (hfA b (Or.inl ⟨r, hr, e⟩))
      · exact hF b (hfootF b (Or.inl ⟨r, hr, e⟩))
    · exact hA b (hfA b (Or.inr hb))
    · exact hF b (hfootF b (Or.inr hb))
  -- slack
  have hsl3 : DeflateRestSlack prog.tags m5 dw0 :=
    dm_slack_lf hinv hT3 (dm_lf_new hrd f1 f2) hslack0
  have hsl9 : DeflateRestSlack prog.tags m9 dw0 :=
    dm_slack_st (fun fld hf h2 => F3 fld (fun e => by subst e; simp [restSlackFields] at hf) h2)
      (fun v hv hlt => by rw [hst9] at hv; injection hv with hv; omega) ⟨_, hs42⟩
      (fun v hv _ => by rw [hst9] at hv; injection hv with hv; omega)
      (fun hv => by rw [hst9] at hv; injection hv with hv; omega) hsl3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r13bv, _⟩ :=
    hinv9.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl10 : DeflateRestSlack prog.tags m10 dw0 :=
    dm_slack_ffp hsl9 (fun fld h1 h2 => hstf fld (by
      simp only [restSlackFields, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact absurd rfl h2)) ⟨_, r13bv⟩ hbv10
      (by omega)
  -- the output block and read-only blocks
  have hobO : ob ∉ dw0.ownedList ∧ ob ≠ sb := by
    rcases hwro with h0 | ⟨_, hdj⟩
    · exact absurd h0 hAO
    · exact ⟨fun hm => hdj ob (by rw [hnOb]; rfl) (Or.inl hm), fun e => hdj ob (by rw [hnOb]; rfl) (Or.inr e)⟩
  have hob5m : ∀ x, x ≠ dw0.stBid → m5.blocks x = m.blocks x := hob
  have hkeep : ∀ x, (m5.blocks x).isSome = true → x ∉ dw0.ownedList → x ≠ sb →
      (PtrBlock nOF ≠ some x) → m10.blocks x = m5.blocks x := by
    intro x hs hx hxs hxo
    have hxst : x ≠ dw0.stBid := fun e => hx (e ▸ hstO)
    have hxpb : x ≠ dw0.pbufBid := fun e => hx (e ▸ hpbO)
    have e9 := F1 x hs hxst hxpb hxs
    rw [hfp10.1 x (by rw [e9]; exact hs) ?_, e9]
    rintro (e | e | ⟨hf, _⟩ | ⟨_, e⟩)
    · exact hxs e
    · exact hxst e
    · exact hf.elim
    · exact hxo e
  -- the `last_flush = -1` write `m10 → m11`
  obtain ⟨st10b, hst10b, _⟩ := hinv10.owned_heap dw0.stBid hstO
  have hT1110 := dm_lf_rf h hm11 hst10b hne
  have hrd11I : readIntField? prog.tags m11 (.ptr dw0.stBid 0) "internal_state" "last_flush" = some (-1) := by
    unfold readIntField?; rw [hrd11]; decide
  have hinv11 := dm_inv_after_lastFlush h hinv10 hsbo hne hm11 hrd11I (by decide)
  have hlib11 := LocalEffect.to_libGlobalsOk hlib10 (LocalEffect.of_memMutRange (os := os) hm11 (by simp [hst10b]))
    (fun b hb _ => ⟨fun ht => (by
      rcases ht with ⟨r, hr, h1⟩
      simp only [List.mem_singleton] at hr; subst hr; dsimp only at h1; subst h1
      rw [Option.isNone_iff_eq_none.mp (hfr dw0.stBid hstO).1] at hb; simp at hb), id, id⟩)
  have hS11 : m11.blocks sb = m10.blocks sb := hm11.2.1 sb hsbne
  have hT11 : ∀ fld, fld ≠ "pending" → fld ≠ "status" → fld ≠ "last_flush" →
      fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readField? prog.tags m11 (.ptr dw0.stBid 0) "internal_state" fld =
        readField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld h1 h2 h3 h4 => (hT1110 fld h3).trans (hT10 fld h1 h2 h4)
  have hT11N : ∀ fld, fld ≠ "pending" → fld ≠ "status" → fld ≠ "last_flush" →
      fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readNatField? prog.tags m11 (.ptr dw0.stBid 0) "internal_state" fld =
        readNatField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld h1 h2 h3 h4 => by unfold readNatField?; rw [hT11 fld h1 h2 h3 h4]
  have hT11I : ∀ fld, fld ≠ "pending" → fld ≠ "status" → fld ≠ "last_flush" →
      fld ∉ (["pending", "pending_out", "bi_buf", "bi_valid"] : List String) →
      readIntField? prog.tags m11 (.ptr dw0.stBid 0) "internal_state" fld =
        readIntField? prog.tags m5 (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld h1 h2 h3 h4 => by unfold readIntField?; rw [hT11 fld h1 h2 h3 h4]
  have hst11 : readIntField? prog.tags m11 (.ptr dw0.stBid 0) "internal_state" "status" = some 113 := by
    unfold readIntField? at hst10 ⊢; rw [hT1110 _ (by decide)]; exact hst10
  have hni11 : readField? prog.tags m11 (.ptr sb soff) "z_stream_s" "next_in" = some nI :=
    (readField?_congr_block _ hS11).trans hni10
  have hai11 : readNatField? prog.tags m11 (.ptr sb soff) "z_stream_s" "avail_in" = some aI :=
    (readNatField?_congr_block _ hS11).trans hai10
  have hno11 : readField? prog.tags m11 (.ptr sb soff) "z_stream_s" "next_out" = some nO10 :=
    (readField?_congr_block _ hS11).trans hno10
  have hao11 : readNatField? prog.tags m11 (.ptr sb soff) "z_stream_s" "avail_out" = some 0 := by
    rw [readNatField?_congr_block _ hS11, hao10, hA10]
  have hgz11 := (hT1110 "gzhead" (by decide)).trans hgz10
  have hTup11 : Tuple5Lt (deflateEmitTuple prog.tags m11 dw0 aI flush.toInt)
      (deflateEmitTuple prog.tags m5 dw0 aI flush.toInt) := by
    apply dm_t5_lt3 <;> unfold deflateEmitTuple <;>
      simp only [hT11N "lookahead" (by decide) (by decide) (by decide) (by decide),
        hT11N "match_available" (by decide) (by decide) (by decide) (by decide),
        hT11I "level" (by decide) (by decide) (by decide) (by decide),
        hT11N "strstart" (by decide) (by decide) (by decide) (by decide),
        hT11I "block_start" (by decide) (by decide) (by decide) (by decide),
        hT11N "sym_next" (by decide) (by decide) (by decide) (by decide),
        hT11I "wrap" (by decide) (by decide) (by decide) (by decide), hst11, hs42, Option.getD_some] <;>
      simp [deflatePhaseRank]
  have LC11 := dm_le_trans0 LC (LocalEffect.of_memMutRange (os := os) hm11 (by simp [hst10b]))
  have hfC11 : ∀ b, (TouchesBlock ((mrA ++ mrF) ++ [(dw0.stBid, 76, 80)]) b ∨ ((mbA b ∨ mbF b) ∨ False)) →
      b = sb ∨ b ∈ dw0.ownedList ∨ (0 < aOF ∧ PtrBlock nOF = some b) := by
    rintro b (⟨r, hr, e⟩ | hb | hb)
    · rcases List.mem_append.mp hr with hr | hr
      · rcases hfC b (Or.inl ⟨r, hr, e⟩) with h1 | h1 | ⟨_, h1⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨by omega, h1⟩)
      · simp only [List.mem_singleton] at hr; subst hr; exact Or.inr (Or.inl (e ▸ hstO))
    · rcases hfC b (Or.inr hb) with h1 | h1 | ⟨_, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨by omega, h1⟩)
    · exact hb.elim
  have hsl11 : DeflateRestSlack prog.tags m11 dw0 :=
    dm_slack_lf hinv10 hT1110 (dm_lf_new1 hrd11) hsl10
  have hkeep11 : ∀ x, (m5.blocks x).isSome = true → x ∉ dw0.ownedList → x ≠ sb →
      (PtrBlock nOF ≠ some x) → m11.blocks x = m5.blocks x := fun x hs hx hxs hxo =>
    (hm11.2.1 x (fun e => hx (by rw [e]; exact hstO))).trans (hkeep x hs hx hxs hxo)
  have hC : FrozenDeflatePostC prog gEnv m0 os0 m5 os [.ptr sb soff, .int .i32 flush] (.int .i32 0) m11 os := by
    refine ⟨⟨rfl, hlib11, .ptr sb soff, flush, 0, rfl, rfl, Or.inr ⟨sb, soff, dw0, nI, nI, nOF, nO10, aI, aI, aOF,
      0, wrap0, hd, rfl, hinv3, hinv11, fun h0 => ?_, hwrap3, hgz3, hgz11,
      fun hw => ⟨wrap0, (hT11I "wrap" (by decide) (by decide) (by decide) (by decide)).trans hwrap3, hw⟩,
      hni3, hai3, hno3, hao3, hni11, hai11, hno11, hao11, Nat.le_refl _, Nat.zero_le _,
      fun _ => rfl, fun h0 => absurd h0 (Nat.lt_irrefl _), fun h0 => absurd h0.symm hAO, fun _ => ?_,
      fun h0 => absurd h0 hAO, fun _ _ _ _ _ _ => Or.inr (by omega),
      fun _ _ _ _ => ⟨fun h0 => absurd h0 (Nat.lt_irrefl 0), fun _ _ => hTup11⟩,
      fun _ _ _ _ _ h0 _ => absurd h0.symm hAO,
      fun msg0 hm0 hok0 => ⟨msg0, (readField?_congr_block _ hS11).trans (hS10 "msg" msg0 (by simp) hm0), ?_⟩,
      P9.trans (hpor10.trans (PreservesOutsideRange.of_blocks_eq hS11)), ?_, ?_,
      LocalEffect.to_noHeapLeak LC11 (fun _ h => h.elim), hsl11⟩⟩,
      .ptr sb soff, (mrA ++ mrF) ++ [(dw0.stBid, 76, 80)], (fun b => (mbA b ∨ mbF b) ∨ False), rfl, LC11,
      ⟨fun h0 => Val.noConfusion h0, fun sb2 soff2 dw2 nextOut availOut availOut' hp2 hi2 hno2 hao2 hao2' b hb => ?_⟩⟩
    · obtain ⟨⟨a, ha⟩, ⟨b', hb'⟩, _, ⟨d, hd'⟩⟩ := h0
      have hacc := hacc10 ⟨⟨a, ?_⟩, ⟨b', ?_⟩, hinv9.1.2.2.2.2.2.2.1, ⟨d, ?_⟩⟩
      · obtain ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩, ⟨c2, hc2⟩, ⟨d2, hd2⟩⟩ := hacc
        exact ⟨⟨a2, (readNatField?_congr_block _ hS11).trans ha2⟩, ⟨b2, (readNatField?_congr_block _ hS11).trans hb2⟩,
          ⟨c2, (readNatField?_congr_block _ hS11).trans hc2⟩, ⟨d2, (readIntField?_congr_block _ hS11).trans hd2⟩⟩
      · obtain ⟨v, hv'⟩ := dm_rf_some_nat ha
        have := F2 _ v (by simp [dmSVF]) hv'
        unfold readNatField? at ha ⊢; rw [this]; rw [hv'] at ha; exact ha
      · obtain ⟨v, hv'⟩ := dm_rf_some_nat hb'
        have := F2 _ v (by simp [dmSVF]) hv'
        unfold readNatField? at hb' ⊢; rw [this]; rw [hv'] at hb'; exact hb'
      · unfold readIntField? at hd' ⊢
        cases hv' : readField? prog.tags m5 (.ptr sb soff) "z_stream_s" "data_type" with
        | none => rw [hv'] at hd'; simp [bind, Option.bind] at hd'
        | some v => rw [F2 _ v (by simp [dmSVF]) hv']; rw [hv'] at hd'; exact hd'
    · have hobS : (m5.blocks ob).isSome = true := by
        rcases hwro with h0 | ⟨⟨b', o', blk', hp', hb', _⟩, _⟩
        · exact absurd h0 hAO
        · rw [hnOb] at hp'; injection hp' with e1 _; subst e1
          rw [hob5m _ (fun e => hobO.1 (by rw [e]; exact hstO)), hb']; rfl
      have e9 := F1 ob hobS (fun e => hobO.1 (by rw [e]; exact hstO)) (fun e => hobO.1 (by rw [e]; exact hpbO))
        hobO.2
      have e11 : m11.blocks ob = m10.blocks ob := hm11.2.1 ob (fun e => hobO.1 (by rw [e]; exact hstO))
      refine ⟨ob, ooff, hnOb, by simpa using hnO10, ?_,
        ((PreservesOutsideRange.of_blocks_eq e9).trans hpor10o).trans (PreservesOutsideRange.of_blocks_eq e11),
        Or.inl rfl⟩
      rw [Nat.sub_zero]
      exact dm_rd_blk (fun x hx _ => by rw [hnOb] at hx; cases hx; exact e11) hrd10
    · rcases hok0 with h0 | ⟨mb0, mblk0, rfl, hmb0, hk0, hp0', hcs⟩
      · exact Or.inl h0
      have hnO : mb0 ∉ dw0.ownedList := fun hm => by
        obtain ⟨blk', hb', hk', _⟩ := hinv3.owned_heap mb0 hm
        rw [hmb0] at hb'; cases hb'; rw [hk0] at hk'; cases hk'
      have hns : mb0 ≠ sb := fun e => by
        subst e
        rcases htc with ⟨b', o', blk', hp', hb', hperm, _⟩; injection hp' with e1 _; subst e1
        rw [hS3, hb'] at hmb0; cases hmb0; rw [hperm] at hp0'; cases hp0'
      have hno' : PtrBlock nOF ≠ some mb0 := fun e => by
        rcases hwro with h0 | ⟨⟨b', o', blk', hp', hb', hperm, _⟩, _⟩
        · exact hAO h0
        · subst hp'; cases e
          rw [hob5m _ (fun e => hnO (by rw [e]; exact hstO)), hb'] at hmb0; cases hmb0; rw [hperm] at hp0'; cases hp0'
      have h11 : m11.blocks mb0 = m5.blocks mb0 := hkeep11 mb0 (by simp [hmb0]) hnO hns hno'
      refine Or.inr ⟨mb0, mblk0, rfl, h11.trans hmb0, hk0, hp0', ?_⟩
      obtain ⟨b2, off2, len2, e7, hs⟩ := hcs
      injection e7 with e7 e8; subst e7 e8
      exact ⟨_, _, len2, rfl, by unfold Mem.strlenAt at hs ⊢; rw [h11]; exact hs⟩
    · exact LocalEffect.to_framePreserved LC11 (fun b _ hna => ⟨fun ht => hna (hfC11 b (Or.inl ht)),
        fun hm => hna (hfC11 b (Or.inr hm)), id⟩) (fun _ _ _ h => h.elim)
    · have hspp := LocalEffect.to_stackPostPreserved
        (mutSet := fun b => b = sb ∨ b ∈ dw0.ownedList ∨ (0 < aOF ∧ PtrBlock nOF = some b)) LC11 hfC11
      refine ⟨hspp.1, fun b blk hb hk => ?_⟩
      obtain ⟨h1, h2⟩ := hspp.2 b blk hb hk
      refine ⟨fun hn => h1 (fun hh => ?_), h2⟩
      rcases hh with e | hm | ho
      · exact hn (Or.inl e)
      · obtain ⟨blk', hb', hk', _⟩ := hinv3.owned_heap b hm
        rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
      · exact hn (Or.inr ho)
    · injection hp2 with e1 e2; subst e1 e2
      have e3 := deflateStateInv_unique_de hinv3 hi2; subst e3
      have eN : nextOut = nOF := by rw [hno3] at hno2; exact (Option.some.inj hno2).symm
      have eA : availOut = aOF := by rw [hao3] at hao2; exact (Option.some.inj hao2).symm
      have eA' : availOut' = 0 := by rw [hao11] at hao2'; exact (Option.some.inj hao2').symm
      subst eN eA eA'
      exact hfC11 b hb
  have hX : DeflateXCL0 prog gEnv m5 [.ptr sb soff, .int .i32 flush] (.int .i32 0) m11 lf := by
    refine ⟨fun sb' soff' fl r aI' aO' ha hr hf hr2 hst h1 h2 h3 => ?_,
      fun sb' soff' dw fl aI0 aI' aO aO' ha hi hg f0 f5 h1 h2 h3 h4 hlt _ => ?_,
      fun sb' soff' fl dw aO ha hi f0 f5 f4 hlf' hai' hpd hao' hpos => ?_,
      fun sb' soff' fl r dw aO' p' ha hr hr2 hi h1 h2 h3 => ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      rw [hao11] at h2; injection h2 with e; exact absurd e.symm h3
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv3 hi; subst e
      rw [show aI0 = aI by rw [hai3] at h1; exact (Option.some.inj h1).symm,
        show aI' = aI by rw [hai11] at h2; exact (Option.some.inj h2).symm]
      apply dm_t5_lt3 <;> unfold deflateFlushMeasure deflateEmitTuple <;>
        simp only [hT11N "lookahead" (by decide) (by decide) (by decide) (by decide),
          hT11N "match_available" (by decide) (by decide) (by decide) (by decide),
          hT11I "level" (by decide) (by decide) (by decide) (by decide),
          hT11N "strstart" (by decide) (by decide) (by decide) (by decide),
          hT11I "block_start" (by decide) (by decide) (by decide) (by decide),
          hT11N "sym_next" (by decide) (by decide) (by decide) (by decide),
          hT11I "wrap" (by decide) (by decide) (by decide) (by decide), hst11, hs42, Option.getD_some] <;>
        simp [deflatePhaseRank]
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      exact absurd (hidle hai' hlf' f4) id
    · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      rw [hao11] at h1; injection h1 with e; exact absurd e.symm h2
  refine ⟨⟨hC, DeflateXCL0.toL f1 (fun dw' hi => by
    have e := deflateStateInv_unique_de hinv3 hi; subst e; exact hlf3) hX⟩, ?_,
    fun he => (hfpE (he.congr (F1 _
      (by obtain ⟨b, hb, _⟩ := he; simp [hb]) (Ne.symm hne)
      (by rw [hlib.2.2.errnoBlkEq]; exact Ne.symm (hfr dw0.pbufBid hpbO).2)
      (by rw [hlib.2.2.errnoBlkEq]; exact Ne.symm hsbe0)))).congr (hm11.2.1 _ (Ne.symm hne))⟩
  refine ⟨fun _ _ _ r dw' aO' ha _ _ _ h1 h2 => ?_, fun _ _ _ _ r dw' ha _ _ _ hi => ?_,
    fun hs r _ _ sb' soff' fl' dw' sn ha hi g1 g2 => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    rw [hao11] at h1; injection h1 with e; exact absurd e.symm h2
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    rw [hst11]; decide
  · obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
    have e := deflateStateInv_unique_de hinv3 hi; subst e
    rw [hT11N _ (by decide) (by decide) (by decide) (by decide)] at g1
    obtain ⟨bs', ss', b1, b2, b3⟩ := hs _ _ _ dw0 sn rfl hinv3 g1 g2
    exact ⟨bs', ss', (hT11I _ (by decide) (by decide) (by decide) (by decide)).trans b1,
      (hT11N _ (by decide) (by decide) (by decide) (by decide)).trans b2, b3⟩

/-- The INIT_STATE exits when the leading block flushed (the other case is proved). -/
structure DMInitExitsB (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop where
  retB : ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 m11 p,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st →
    FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os →
    readNatField? prog.tags m10 (.ptr st 0) "internal_state" "pending" = some p → p ≠ 0 →
    MemMutRange m10 m11 st 76 80 →
    readField? prog.tags m11 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
    (∃ p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p ∧ p ≠ 0 ∧
      FrozenFlushPendingPost prog gEnv m0 os0 m3 os [.ptr sb soff] .void m4 os ∧
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0) →
    (dmIK prog gEnv m0 os0 m3 os sb soff flush st lf dw).onReturn (.int .i32 0) m11 os
  fallB : ∀ m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10,
    DMIEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw m4 m5 hv m6 →
    DMIChain prog gEnv m0 os0 m6 m7 m7' m8 m9 os sb soff st →
    FrozenFlushPendingPost prog gEnv m0 os0 m9 os [.ptr sb soff] .void m10 os →
    readNatField? prog.tags m10 (.ptr st 0) "internal_state" "pending" = some 0 →
    (∃ p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p ∧ p ≠ 0 ∧
      FrozenFlushPendingPost prog gEnv m0 os0 m3 os [.ptr sb soff] .void m4 os ∧
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0) →
    DMGzPre prog gEnv m0 os0 m3 m10 os sb soff flush dw lf ∧ DeflateStateInv prog.tags gEnv m10 (.ptr sb soff) dw

theorem dmInitExits2_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (x : DMInitExitsB prog gEnv m0 os0) : DMInitExits2 prog gEnv m0 os0 where
  ret := fun m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 m11 p E C hfp hpd hp0 hm11 hrd11 => by
    rcases E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ha | hb
    · exact dmIRet_a h E C hfp hpd hp0 hm11 hrd11 ha
    · exact x.retB m mc m3 os sb soff flush st lf dw m4 m5 hv m6 m7 m7' m8 m9 m10 m11 p E C hfp hpd hp0 hm11 hrd11 hb
  fallB := x.fallB

end Zlib.Proof
