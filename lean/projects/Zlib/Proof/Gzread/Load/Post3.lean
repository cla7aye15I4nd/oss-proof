import Zlib.Proof.Gzread.Load.Post2

/-! # `gz_load` exit posts: frame facts (`Zlib.Proof.GzreadLoadPost3`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

namespace GzLoadFin
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState} {gw : GzWitness}
  {bb : BlockId} {bo : Nat} {len : BitVec 32} {hb : BlockId} {hoff : Int64} {mf : Mem} {osf : OSState}
  {hv : BitVec 32} {again' eof' : Int}

/-- The stores without the (empty, when `len = 0`) buffer range. -/
def mrE (gz bb : BlockId) (bo : Nat) (len : BitVec 32) (hb : BlockId) (hoff : Int64) : List (BlockId × Nat × Nat) :=
  if len.toNat = 0 then [(gz, 76, 80), (gz, 88, 92), (hb, hoff.toInt.toNat, hoff.toInt.toNat + 4)]
  else gzLoadMrF gz bb bo len hb hoff

theorem effE (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') :
    OSLocalEffect m mf os osf (mrE gw.gzBid bb bo len hb hoff) (fun _ => False) (fun _ => False) (fun _ => False) := by
  unfold mrE
  split
  · rename_i h0
    have e := F.eff
    simp only [gzLoadMrF, h0, Nat.add_zero] at e
    exact OSLocalEffect.drop_empty (mr := [(gw.gzBid, 76, 80), (gw.gzBid, 88, 92), (hb, hoff.toInt.toNat, hoff.toInt.toNat + 4)]) e
      (fun h => F.disj bb (by simp [PtrBlock]) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact F.eff

theorem mrE_touch (_F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') {x : BlockId}
    (ht : TouchesBlock (mrE gw.gzBid bb bo len hb hoff) x) : x = gw.gzBid ∨ x = hb ∨ (0 < len.toNat ∧ x = bb) := by
  obtain ⟨r, hr, hrx⟩ := ht
  unfold mrE at hr
  split at hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp_all
  · rename_i hn
    simp only [gzLoadMrF, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp_all
    omega

theorem hb_cases (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') :
    hb = gw.gzBid ∨ (hb ∉ gw.ownedList ∧ ∀ blk, m.blocks hb = some blk → blk.perm = .rw) := by
  by_cases hg : hb = gw.gzBid
  · exact Or.inl hg
  · refine Or.inr ⟨fun hmem => ?_, fun blk hblk => ?_⟩
    · simp only [GzWitness.ownedList, List.mem_cons, List.mem_append, or_assoc] at hmem
      rcases hmem with h1 | h1 | h1 | h1 | h1 | h1
      · exact hg h1
      · exact F.hpath h1
      · cases hmg : gw.msg? with
        | none => simp [hmg] at h1
        | some mb => simp [hmg] at h1; exact F.hmsg mb hmg h1
      · cases hmg : gw.in? with
        | none => simp [hmg] at h1
        | some mb => simp [hmg] at h1; exact F.hin mb hmg h1
      · cases hmg : gw.out? with
        | none => simp [hmg] at h1
        | some mb => simp [hmg] at h1; exact F.hout mb hmg h1
      · exact F.hstrm hb h1 rfl
    · obtain ⟨b1, o1, blk1, hp, hb1, hrw, _⟩ := F.cell
      cases hp; rw [hb1] at hblk; cases hblk; exact hrw

/-- The `GzReadStepPost` frame set. -/
abbrev allowedF (gw : GzWitness) (bb : BlockId) (bo : Nat) (len : BitVec 32) (hb : BlockId) (os osf : OSState) :
    BlockSet := fun b =>
  b ∈ gw.ownedList ∨ b ∈ gw.ownedList ∨
    ((hb ≠ gw.gzBid ∧ b = hb) ∨ (len.toNat > 0 ∧ PtrBlock (.ptr bb (Int64.ofNat bo)) = some b)) ∨
    b = os.errnoBlk ∨ os.strerrorBlk = some b ∨ osf.strerrorBlk = some b

theorem framePres (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') :
    FramePreserved m mf (allowedF gw bb bo len hb os osf) := by
  refine OSLocalEffect.to_framePreserved F.effE (fun b _ hna => ⟨fun ht => ?_, id, id, fun he => hna (Or.inr (Or.inr (Or.inr (Or.inl he)))),
    fun hs => absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hs))))) hna⟩) (fun _ _ _ h => h)
  rcases mrE_touch F ht with rfl | rfl | ⟨hl, rfl⟩
  · exact hna (Or.inl F.gz_mem)
  · by_cases hg : b = gw.gzBid
    · subst hg; exact hna (Or.inl F.gz_mem)
    · exact hna (Or.inr (Or.inr (Or.inl (Or.inl ⟨hg, rfl⟩))))
  · exact hna (Or.inr (Or.inr (Or.inl (Or.inr ⟨hl, rfl⟩))))

theorem libOk (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') :
    LibGlobalsOk prog gEnv m0 os0 mf osf := by
  have hlib := F.step.1
  obtain ⟨eblk, heb, hes, hea, hep, hek⟩ := hlib.2.2.errnoValid
  obtain ⟨eblk', heb', hm, _⟩ := F.eff.2.2.2.2.2.2.1 eblk heb id (fun hs => absurd hs (fun hs' => (F.step.2.2.2.2.1 _ hs').2.2.1 rfl))
  refine LibGlobalsOk.of_framePreserved hlib F.framePres (fun b hm0 hne hmod => ?_) F.eff.2.1
    ⟨eblk', by rw [F.eff.2.1]; exact heb', by rw [hm.1, hes], by rw [hm.2.1, hea], by rw [hm.2.2.1, hep], by rw [hm.2.2.2.1, hek]⟩
  have hro : ∀ blk, m.blocks b = some blk → blk.perm = .ro := fun blk hb' => by
    obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp hm0
    have hro0 := (hlib.2.1.1 b b0 hb0 hne).1
    have := hlib.2.2.roGlobals b hm0 hne
    rw [this, hb0] at hb'; cases hb'; exact hro0
  have hfresh := F.step.2.2.2.1
  rcases hmod with hown | hown | (⟨_, rfl⟩ | ⟨_, hpb⟩) | he | hs | hs
  · have := (hfresh b hown).1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hm0; cases hm0
  · have := (hfresh b hown).1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hm0; cases hm0
  · obtain ⟨b1, o1, blk1, hp, hb1, hrw, _⟩ := F.cell
    cases hp; rw [hro _ hb1] at hrw; cases hrw
  · cases hpb
    obtain ⟨b1, o1, blk1, hp, hb1, hrw, _⟩ := F.wr
    cases hp; rw [hro _ hb1] at hrw; cases hrw
  · exact hne (he.trans hlib.2.2.errnoBlkEq)
  · have := (F.step.2.2.2.2.1 b hs).2.1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hm0; cases hm0
  · rw [F.str] at hs
    have := (F.step.2.2.2.2.1 b hs).2.1; rw [Option.isNone_iff_eq_none] at this; rw [this] at hm0; cases hm0

end GzLoadFin

end Zlib.Proof
