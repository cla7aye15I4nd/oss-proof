import Zlib.Proof.Gzread.Dc.Out

/-! # `gz_decomp` (2): the `GZ_READ` step post of an `inflate` call (`Zlib.Proof.GzreadDcInflStep3`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_osEff_alloc_mono {m m' : Mem} {os os' : OSState} {mr : List (BlockId × Nat × Nat)}
    {mb a a' f : BlockId → Prop} (ha : ∀ b, a b → a' b) (h : OSLocalEffect m m' os os' mr mb a f) :
    OSLocalEffect m m' os os' mr mb a' f := by
  obtain ⟨hn, he, hbud, hstr, hp, hm, hew, hfr, hdr, hal⟩ := h
  refine ⟨hn, he, hbud, hstr, hp, hm, hew, hfr, hdr, fun b blk h0 h1 => ?_⟩
  obtain ⟨x1, x2, x3⟩ := hal b blk h0 h1
  refine ⟨x1, x2, ?_⟩
  rcases x3 with x | ⟨y1, y2⟩
  · exact Or.inl x
  · exact Or.inr ⟨ha b y1, y2⟩

theorem gzd_owned_sub_win {gw : GzWitness} {iw iw' : InflateWitness} (hst : gw.stream? = some (.inl iw))
    (hstid : iw'.stBid = iw.stBid)
    (hwin : iw'.win? = iw.win? ∨ (iw.win? = none ∧ ∃ wb, iw'.win? = some wb ∧ (∃ x : Prop, x)))
    {b : BlockId} (hb : b ∈ gw.ownedList) : b ∈ ({ gw with stream? := some (.inl iw') } : GzWitness).ownedList := by
  rw [gzr_ownedList_split] at hb ⊢
  rcases List.mem_append.mp hb with h | h
  · exact List.mem_append_left _ h
  · refine List.mem_append_right _ ?_
    rw [hst] at h
    simp only [GzWitness.streamOwnedList, InflateWitness.ownedList, List.mem_cons, Option.mem_toList] at h ⊢
    rcases h with h | h
    · exact Or.inl (h.trans hstid.symm)
    · right; rcases hwin with hw | ⟨hw0, _⟩
      · rw [hw]; exact h
      · rw [hw0] at h; cases h


/-- The `GZ_READ` step post of `inflate(strm, Z_NO_FLUSH)` (extra modified block: the output block). -/
theorem gzd_stepPost_after_inflate {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {sz : Nat} {ob : BlockId} {o : Int64} {r : BitVec 32}
    {m' : Mem} {os' : OSState}
    (hstep : GzReadStepPre prog gEnv m0 os0 m1 os1 gw1)
    (hsz : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    (hX0 : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some 0)
    (hno : readField? prog.tags m1 (.ptr gw1.gzBid 136) "z_stream_s" "next_out" = some (.ptr ob o))
    (hdj : ¬ (ob = gw1.gzBid ∨ ob = gw1.pathBid ∨ gw1.msg? = some ob ∨ ob = os1.errnoBlk ∨
      os1.strerrorBlk = some ob ∨ gw1.in? = some ob ∨ ob ∈ GzWitness.streamOwnedList gw1.stream?))
    (hL : GzrInflatePostL prog gEnv m0 os0 m1 os1 [.ptr gw1.gzBid 136, .int .i32 (BitVec.ofInt 32 0)]
      (.int .i32 r) m' os') :
    os' = os1 ∧ ∃ iw iw', GzdNewWit m1 m0 os0 gw1 iw iw' ∧
      InflateStateInv prog.tags gEnv m' (.ptr gw1.gzBid 136) iw' ∧
      FrozenGzReadStepPost prog gEnv m0 os0 m1 os1 gw1 (fun b => PtrBlock (.ptr ob o) = some b) m' os1
        { gw1 with stream? := some (.inl iw') } := by
  obtain ⟨hos, iw, iwX, ⟨hstr, hstid, hwin⟩, hisiX, _, _, hpre'⟩ := gzd_stepPre_after_inflate h hstep hsz hpos hX0 hno hdj hL
  refine ⟨hos, iw, iwX, ⟨hstr, hstid, hwin⟩, hisiX, ?_⟩
  obtain ⟨⟨⟨hpost, hfz⟩, _⟩, _⟩ := hL
  obtain ⟨_, _, sP, fl, r', hargs, _, hcase⟩ := hpost
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨hsP, _⟩ := hargs
  subst hsP
  rcases hcase with ⟨hnull, _⟩ | ⟨sb, soff, iwA, iw', nI, nI', nO, nO', aI, aI', aO, aO', hsp, hisiA, hisi', _, _,
    _, _, _, _, _, _, hno0, hao0, _, _, _, hao', _, _, _, _, _, _, _, _, _, _, _, hfp, hspp, hnhl⟩
  · cases hnull
  simp only [Val.ptr.injEq] at hsp
  obtain ⟨rfl, rfl⟩ := hsp
  have eX : iw' = iwX := InflateStateInv.gzr_witness_unique hisi' hisiX
  subst eX
  have hinv1 := hstep.2.1
  have hiwA : iwA = iw := by
    obtain ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, _, _,
      r1, _, r3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c14, _⟩ := hinv1
    rw [hstep.2.2.1] at r1; cases r1
    rw [hsz] at r3; cases r3
    obtain ⟨_, _, _, iw0, _, _, _, _, hst0, _, _, _, _, _, _, _, _, _, _, _, _, hiw0, _⟩ := c14 ⟨hpos, rfl⟩
    rw [hstr] at hst0; cases hst0
    exact InflateStateInv.gzr_witness_unique hisiA hiw0
  subst hiwA
  have hhd0 := gzd_iw_head hinv1 hstep.2.2.1 hsz hpos hisiA
  have hnO : nO = .ptr ob o := by rw [hno] at hno0; cases hno0; rfl
  subst hnO
  have hsubW := fun b (hb : b ∈ gw1.ownedList) => gzd_owned_sub_win hstr hstid
    (by rcases hwin with hw | ⟨hw0, wb, hw1, _⟩
        · exact Or.inl hw
        · exact Or.inr ⟨hw0, wb, hw1, ⟨True, trivial⟩⟩) hb
  have hgzown : gw1.gzBid ∈ gw1.ownedList := by simp [GzWitness.ownedList]
  have hiwsub : ∀ b ∈ iwA.ownedList, b ∈ ({ gw1 with stream? := some (.inl iwA) } : GzWitness).ownedList ∨ True :=
    fun _ _ => Or.inr trivial
  have hiw'sub : ∀ b ∈ iw'.ownedList, b ∈ ({ gw1 with stream? := some (.inl iw') } : GzWitness).ownedList :=
    fun b hb => by simp [GzWitness.ownedList, GzWitness.streamOwnedList, hb]
  have hnewF : ∀ b ∈ ({ gw1 with stream? := some (.inl iw') } : GzWitness).ownedList, b ∉ gw1.ownedList →
      (m1.blocks b).isNone = true := by
    intro b hb hn
    rcases gzd_owned_win_sub hstr hstid hb with h1 | h1
    · exact absurd h1 hn
    · rcases hwin with hw | ⟨_, wb, hw1, hwn, _⟩
      · exact absurd (gzL_stream_mem_owned hstr b (by rw [hw] at h1; simp [InflateWitness.ownedList, h1])) hn
      · rw [hw1] at h1; cases h1; exact hwn
  obtain ⟨gzb, hgzb, hgzk, _⟩ := hinv1.2.1
  have W : ∀ b, (b = gw1.gzBid ∨ b ∈ iw'.ownedList ∨ (aO' < aO ∧ PtrBlock (Val.ptr ob o) = some b) ∨
      (∃ hh, readField? prog.tags m1 (.ptr iwA.stBid 0) "inflate_state" "head" = some hh ∧
        IfHeadBlk prog.tags m1 hh b)) →
      (b ∈ gw1.ownedList ∨ b ∈ ({ gw1 with stream? := some (.inl iw') } : GzWitness).ownedList ∨
        PtrBlock (Val.ptr ob o) = some b ∨ b = os1.errnoBlk ∨ os1.strerrorBlk = some b ∨ os1.strerrorBlk = some b) := by
    rintro b (h1 | h1 | ⟨_, h1⟩ | h1)
    · exact Or.inl (h1 ▸ hgzown)
    · exact Or.inr (Or.inl (hiw'sub b h1))
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact absurd h1 (gzd_ifhead_none hhd0 b)
  obtain ⟨L2, inv2, mo2, hf2, sv2, ms2⟩ := hpre'
  refine ⟨⟨L2, rfl, rfl, rfl, inv2, mo2, hf2, hnewF, sv2, fun b hb => Or.inl hb,
    ⟨fun b hs hna => hfp.1 b hs (fun hx => hna (W b hx)), fun b blk hn hs hna => hfp.2 b blk hn hs (fun hx => hna (W b hx))⟩,
    ⟨hspp.1, fun b blk hb hk => ⟨fun hn => (hspp.2 b blk hb hk).1 (fun hx => by
      rcases hx with hx | ⟨_, hx⟩ | hx
      · subst hx; rw [hgzb] at hb; cases hb; rw [hgzk] at hk; cases hk
      · exact hn hx
      · exact absurd hx (gzd_ifhead_none hhd0 b)), (hspp.2 b blk hb hk).2⟩⟩,
    fun b blk hb hk => (hnhl.1 b blk hb hk).imp id (hiw'sub b), ms2⟩, ?_⟩
  obtain ⟨sP2, mr, mb, alloced, hhd, hle, _, hcl, _⟩ := hfz
  simp only [List.head?, Option.some.injEq] at hhd
  subst hhd
  obtain ⟨hmod, hall⟩ := hcl gw1.gzBid 136 iwA (.ptr ob o) aO aO' rfl hisiA hno0 hao0 hao'
  refine ⟨mr, mb, ?_, fun b hb => ?_⟩
  · have E := hos ▸ (LocalEffect.to_osLocalEffect hle)
    refine gzAv_osEff_congr (fun _ => Iff.rfl) (fun b => ⟨fun hf => hf.elim, fun ⟨h1, h2⟩ => h2 (hsubW b h1)⟩)
      (gzd_osEff_alloc_mono (fun b ha => ?_) E)
    obtain ⟨hn1, _, _, _, _, iw2, hisi2, hw2⟩ := hall b ha
    have e2 : iw2 = iw' := InflateStateInv.gzr_witness_unique hisi2 hisiX
    subst e2
    refine ⟨hiw'sub b (by simp [InflateWitness.ownedList, hw2]), fun hm => ?_⟩
    obtain ⟨blk, hb1, _⟩ := hinv1.owned_heap b hm
    rw [hb1] at hn1; cases hn1
  · rcases hmod b hb with h1 | h1 | ⟨_, h1⟩ | h1
    · exact Or.inl (h1 ▸ hgzown)
    · exact Or.inl (gzL_stream_mem_owned hstr b h1)
    · exact Or.inr (Or.inr h1)
    · exact absurd h1 (gzd_ifhead_none hhd0 b)

end Zlib.Proof.GzreadDc
