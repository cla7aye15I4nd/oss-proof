import Zlib.Proof.Gzread.Rd.Loop.Loop55

/-! # `gz_read` loop, `GZIP` arm: the step constructor of `GzreadRdLoop42` for a pre-state with any `checkReadX`
(`Zlib.Proof.GzreadRdLoop56`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- (any `checkReadX`) A `GZ_READ` step whose ranges lie in the state block or in one writable non-library block `bb`. -/
theorem gzrd_frozenStep_of_gzBufC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState} {gw : GzWitness} {mr : List (BlockId × Nat × Nat)} {bb : BlockId}
    {cX0 : Bool} (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hinv : GzStateInvBase false cX0 true prog.tags gEnv m gw)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList) (hstr : OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList))
    (heff : OSLocalEffect m m' os os mr (fun _ => False) (fun _ => False) (fun _ => False))
    (honly : ∀ r ∈ mr, r.1 = gw.gzBid ∨ r.1 = bb)
    (hbrw : ∃ bblk, m.blocks bb = some bblk ∧ bblk.perm = .rw)
    (hbd : ¬ (bb ∈ gw.ownedList ∨ bb = os.errnoBlk ∨ os.strerrorBlk = some bb))
    (hinv' : GzStateInvCore true true prog.tags gEnv m' gw)
    (hmode' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hsafe' : GzStrmMsgSafe prog.tags m' os gw.gzBid) :
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun b => b = bb) m' os gw := by
  obtain ⟨gblk, hgb, hgk, _⟩ := hinv.owned_heap gw.gzBid (by simp [GzWitness.ownedList])
  have hgz_mem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hnt : ∀ b, b ≠ gw.gzBid → b ≠ bb → ¬ TouchesBlock mr b := fun b hne hne2 ⟨r, hr, hrb⟩ =>
    (honly r hr).elim (fun h => hne (hrb.symm.trans h)) (fun h => hne2 (hrb.symm.trans h))
  have hfp_gen : ∀ A : BlockSet, (∀ b, ¬ A b → b ≠ gw.gzBid ∧ b ≠ bb ∧ b ≠ os.errnoBlk) → FramePreserved m m' A :=
    fun A hA => OSLocalEffect.to_framePreserved heff
      (fun b _ hna => let ⟨h1, h1', h2⟩ := hA b hna; ⟨hnt b h1 h1', id, id, h2, fun _ => rfl⟩) (fun _ _ _ hf => hf)
  obtain ⟨bblk, hbb, hbrw'⟩ := hbrw
  obtain ⟨eblk, heblk, hesz, heal, heperm, hekind⟩ := hlib.2.2.errnoValid
  obtain ⟨eblk', heblk', hmeta, _⟩ := heff.2.2.2.2.2.2.1 eblk heblk id (fun _ => rfl)
  have hlib' : LibGlobalsOk prog gEnv m0 os0 m' os :=
    LibGlobalsOk.of_framePreserved hlib (hfp_gen (fun b => b = gw.gzBid ∨ b = bb ∨ b = os.errnoBlk)
        (fun b hb => let ⟨h1, h2⟩ := not_or.mp hb; ⟨h1, (not_or.mp h2).1, (not_or.mp h2).2⟩))
      (fun b hm0 hne hc => by
        rcases hc with heq | heq | heq
        · subst heq
          have h1 := (hfresh gw.gzBid hgz_mem).1
          rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0
        · subst heq
          obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp hm0
          have hsame := hlib.2.2.roGlobals b (by rw [hb0]; rfl) hne
          rw [hb0] at hsame
          have hro := (hlib.2.1.1 b b0 hb0 hne).1
          rw [hbb] at hsame; cases hsame; rw [hbrw'] at hro; cases hro
        · exact hne (heq.trans hlib.2.2.errnoBlkEq))
      rfl ⟨eblk', heblk', by have := hmeta.1; omega, by have := hmeta.2.1; omega,
        hmeta.2.2.1.trans heperm, hmeta.2.2.2.1.trans hekind⟩
  have hstr' : OsStrerrorValid m0 m' os (fun b => b ∈ gw.ownedList) := fun b hb => by
    obtain ⟨h1, h2, h3, blk, hblk, hk, hp⟩ := hstr b hb
    have hne : b ≠ gw.gzBid := fun heq => h1 (by rw [heq]; exact hgz_mem)
    have hne2 : b ≠ bb := fun heq => hbd (Or.inr (Or.inr (by rw [← heq]; exact hb)))
    exact ⟨h1, h2, h3, blk, (heff.2.2.2.2.1 b (by simp [hblk]) (hnt b hne hne2) id id h3 (fun _ => rfl)).trans hblk,
      hk, hp⟩
  have hspp : StackPostPreserved m m' (fun b => b = bb) := by
    refine ⟨heff.1, fun b blk hb hk => ?_⟩
    have hgzne : b ≠ gw.gzBid := fun heq => by subst heq; rw [hgb] at hb; cases hb; rw [hgk] at hk; cases hk
    have hne : b ≠ os.errnoBlk := fun heq => by
      subst heq; obtain ⟨_, heb, _, _, _, hek⟩ := hlib.2.2.errnoValid; rw [heb] at hb; cases hb; rw [hek] at hk; cases hk
    have hns : os.strerrorBlk ≠ some b := fun hs => by
      obtain ⟨_, _, _, sblk, h1, h2, _⟩ := hstr b hs; rw [hb] at h1; cases h1; rw [hk] at h2; cases h2
    by_cases hbe : b = bb
    · subst hbe
      by_cases ht : TouchesBlock mr b
      · obtain ⟨blk', h1, hmeta, _⟩ := heff.2.2.2.2.2.1 b blk hb hne (Or.inl ht) id (fun h => absurd h hns)
        exact ⟨fun hn => absurd rfl hn, blk', h1, hmeta.2.2.2.1.trans hk⟩
      · have he := heff.2.2.2.2.1 b (by rw [hb]; rfl) ht id id hne (fun h => absurd h hns)
        exact ⟨fun hn => absurd rfl hn, blk, he.trans hb, hk⟩
    · have he := heff.2.2.2.2.1 b (by rw [hb]; rfl) (hnt b hgzne hbe) id id hne (fun h => absurd h hns)
      exact ⟨fun _ => he.trans hb, blk, he.trans hb, hk⟩
  refine ⟨⟨hlib', rfl, rfl, rfl, hinv', hmode', hfresh, fun b hb hnb => absurd hb hnb, hstr', fun b hb => Or.inl hb,
    hfp_gen _ (fun b hb => ⟨fun heq => hb (Or.inl (by rw [heq]; exact hgz_mem)),
      fun heq => hb (Or.inr (Or.inr (Or.inl heq))),
      fun heq => hb (Or.inr (Or.inr (Or.inr (Or.inl heq))))⟩), hspp, OSLocalEffect.to_noHeapLeak heff (fun _ hf => hf.elim), hsafe'⟩,
    mr, fun _ => False,
    (heff.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ hf => hf.elim)).congr_freed
      (fun _ => ⟨False.elim, fun ⟨h1, h2⟩ => h2 h1⟩), ?_⟩
  intro b hb
  rcases hb with ⟨r, hr, hrb⟩ | hf
  · rcases honly r hr with h | h
    · exact Or.inl (by rw [← hrb, h]; exact hgz_mem)
    · exact Or.inr (Or.inr (hrb.symm.trans h))
  · exact hf.elim

end Zlib.Proof.GzreadRd
