import Zlib.Proof.Gzread.Base

/-! # A read step whose memory writes stay inside the handle's owned blocks
(`Zlib.Proof.GzreadPubStepOwned`): the generalisation of `frozenGzReadStepPost_of_gzOnly` from the
`gz_state` block to any owned block (e.g. `state->out` in `gzungetc`). -/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore

set_option maxRecDepth 200000

theorem frozenGzReadStepPost_of_ownedOnly {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os : OSState} {gw : GzWitness} {mr : List (BlockId × Nat × Nat)}
    (hpre : GzReadStepPre prog gEnv m0 os0 m os gw)
    (heff : OSLocalEffect m m' os os mr (fun _ => False) (fun _ => False) (fun _ => False))
    (honly : ∀ r ∈ mr, r.1 ∈ gw.ownedList)
    (hinv' : GzStateInvCore true true prog.tags gEnv m' gw)
    (hmode' : readIntField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (hsafe' : GzStrmMsgSafe prog.tags m' os gw.gzBid) :
    FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m' os gw := by
  obtain ⟨hlib, hinv, _, hfresh, hstr, _⟩ := hpre
  have hnt : ∀ b, b ∉ gw.ownedList → ¬ TouchesBlock mr b := fun b hne ⟨r, hr, hrb⟩ => hne (hrb ▸ honly r hr)
  have hfp_gen : ∀ A : BlockSet, (∀ b, ¬ A b → b ∉ gw.ownedList ∧ b ≠ os.errnoBlk) → FramePreserved m m' A := fun A hA =>
    OSLocalEffect.to_framePreserved heff (fun b _ hna => let ⟨h1, h2⟩ := hA b hna; ⟨hnt b h1, id, id, h2, fun _ => rfl⟩) (fun _ _ _ hf => hf)
  obtain ⟨eblk, heblk, hesz, heal, heperm, hekind⟩ := hlib.2.2.errnoValid
  obtain ⟨eblk', heblk', hmeta, _⟩ := heff.2.2.2.2.2.2.1 eblk heblk id (fun _ => rfl)
  have hlib' : LibGlobalsOk prog gEnv m0 os0 m' os :=
    LibGlobalsOk.of_framePreserved hlib (hfp_gen (fun b => b ∈ gw.ownedList ∨ b = os.errnoBlk) (fun b hb => not_or.mp hb))
      (fun b hm0 hne hc => hc.elim
        (fun hb => by
          have h1 := (hfresh b hb).1
          rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0)
        (fun heq => hne (heq.trans hlib.2.2.errnoBlkEq)))
      rfl ⟨eblk', heblk', by have := hmeta.1; omega, by have := hmeta.2.1; omega,
        hmeta.2.2.1.trans heperm, hmeta.2.2.2.1.trans hekind⟩
  have hstr' : OsStrerrorValid m0 m' os (fun b => b ∈ gw.ownedList) := fun b hb => by
    obtain ⟨h1, h2, h3, blk, hblk, hk, hp⟩ := hstr b hb
    exact ⟨h1, h2, h3, blk, (heff.2.2.2.2.1 b (by simp [hblk]) (hnt b h1) id id h3 (fun _ => rfl)).trans hblk, hk, hp⟩
  have hspp : StackPostPreserved m m' (fun _ => False) := heff.to_stackPostPreserved_lib hlib rfl
    (fun b blk hb hk => ⟨hnt b (fun hbo => by
      obtain ⟨g, hg, hgk, _⟩ := hinv.owned_heap b hbo
      rw [hg] at hb; injection hb with hb; subst hb; rw [hgk] at hk; cases hk), id⟩)
  refine ⟨⟨hlib', rfl, rfl, rfl, hinv', hmode', hfresh, fun b hb hnb => absurd hb hnb, hstr', fun b hb => Or.inl hb,
    hfp_gen _ (fun b hb => ⟨fun hm => hb (Or.inl hm),
      fun heq => hb (Or.inr (Or.inr (Or.inr (Or.inl heq))))⟩), hspp, OSLocalEffect.to_noHeapLeak heff (fun _ hf => hf.elim), hsafe'⟩,
    mr, fun _ => False,
    (heff.mono (fun _ _ h => h) (fun _ h => h) (fun _ h => h) (fun _ hf => hf.elim)).congr_freed
      (fun _ => ⟨False.elim, fun ⟨h1, h2⟩ => h2 h1⟩), ?_⟩
  intro b hb
  rcases hb with ⟨r, hr, hrb⟩ | hf
  · exact Or.inl (hrb ▸ honly r hr)
  · exact hf.elim

end Zlib.Proof
