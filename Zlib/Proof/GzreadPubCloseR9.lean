import Zlib.Proof.GzreadPubCloseR8

/-! # `gzclose_r` semantics: the accumulated effect and the final frozen post (`Zlib.Proof.GzreadPubCloseR9`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The effect accumulated so far by `gzclose_r`: only the handle's blocks are mutated or freed. -/
def GzrpEff (gw : GzWitness) (m m' : Mem) (os os' : OSState) : Prop :=
  ∃ mr mb al fr, OSLocalEffect m m' os os' mr mb al fr ∧
    (∀ b, (TouchesBlock mr b ∨ mb b) → b ∈ gw.ownedList) ∧ (∀ b, fr b → b ∈ gw.ownedList) ∧
    (∀ b, al b → False) ∧ os'.readBudget = os.readBudget ∧ os'.strerrorBlk = os.strerrorBlk

theorem GzrpEff.refl (gw : GzWitness) (m : Mem) (os : OSState) : GzrpEff gw m m os os :=
  ⟨[], fun _ => False, fun _ => False, fun _ => False, OSLocalEffect.refl m os,
    fun b h => h.elim (fun ht => absurd ht (touchesBlock_nil b)) False.elim, fun _ h => h.elim, fun _ h => h,
    rfl, rfl⟩

theorem GzrpEff.step {gw : GzWitness} {m m1 m2 : Mem} {os os1 os2 : OSState}
    {mr2 : List (BlockId × Nat × Nat)} {mb2 al2 fr2 : BlockId → Prop}
    (E : GzrpEff gw m m1 os os1) (h12 : OSLocalEffect m1 m2 os1 os2 mr2 mb2 al2 fr2)
    (hmod : ∀ b, (TouchesBlock mr2 b ∨ mb2 b) → b ∈ gw.ownedList) (hfr : ∀ b, fr2 b → b ∈ gw.ownedList)
    (hal : ∀ b, al2 b → False) (hbud : os2.readBudget = os1.readBudget) (hstr : os2.strerrorBlk = os1.strerrorBlk) :
    GzrpEff gw m m2 os os2 := by
  obtain ⟨mr, mb, al, fr, h01, hm1, hf1, ha1, hb1, hs1⟩ := E
  refine ⟨_, _, _, _, h01.trans h12, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, hbud.trans hb1, hstr.trans hs1⟩
  · rcases hb with ⟨r, hr, hrb⟩ | hb
    · rcases List.mem_append.mp hr with hr | hr
      · exact hm1 b (Or.inl ⟨r, hr, hrb⟩)
      · exact hmod b (Or.inl ⟨r, hr, hrb⟩)
    · rcases hb with hb | hb | ⟨_, hb⟩
      · exact hm1 b (Or.inr hb)
      · exact hmod b (Or.inr hb)
      · exact (ha1 b hb).elim
  · rcases hb with hb | ⟨hb, _⟩
    · exact hf1 b hb
    · exact hfr b hb
  · rcases hb with ⟨hb, _⟩ | hb
    · exact ha1 b hb
    · exact hal b hb

/-- The frozen post of `gzclose_r` from the accumulated effect, when every block of the handle is gone. -/
theorem gzrp_closeR_final {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m m' : Mem} {os os' : OSState} {gw : GzWitness} {r : BitVec 32}
    (hgw : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (E : GzrpEff gw m m' os os') (hgone : ∀ b ∈ gw.ownedList, m'.blocks b = none) :
    FrozenGzCloseRPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 r) m' os' := by
  obtain ⟨mr, mb, al, fr, heff, hmod, hfr, hal, hbud, hstr⟩ := E
  refine ⟨fun v owned file hargs hInv hrdy => ?_, fun v owned file hargs hInv hrdy => ?_⟩
  all_goals
    simp only [List.cons.injEq, and_true] at hargs
    subst hargs
  · rcases hrdy with hc | ⟨_, gb, hpb, hhas⟩
    · cases hc
    simp only [PtrBlock, Option.some.injEq] at hpb
    subst hpb
    obtain ⟨owned', hsub, hInv'⟩ := gzrp_zlibInv_remove_gz hInv hhas hgw hmode heff (fun b hb => Or.inl (hmod b hb)) hfr hstr
      (hgone _ (by simp [GzWitness.ownedList]))
    have hgo : ∀ b ∈ gw.ownedList, owned b := by
      obtain ⟨_, _, gw0, _, _, _, _, _, _, _, _, hb0, hi0, ho0, _⟩ := hInv.lookup_gz hhas
      have e : gw0 = gw := GzStateInvBase.gzr_witness_unique hi0 hgw hb0 (by rw [hb0]; exact hmode)
      subst e; exact ho0
    refine ⟨owned', v.closeGz (.ptr gw.gzBid 0) m', ?_, hInv', fun b hb => Or.inl (hsub b hb),
      OSLocalEffect.to_osStepPreserved heff, ?_, OSLocalEffect.to_noHeapLeak heff (fun b ha => (hal b ha).elim),
      hInv'.empty_owned, OSLocalEffect.to_stackPostPreserved_lib hInv.toLibGlobalsOk heff hstr
        (fun b blk hb hk => ⟨fun ht => ?_, fun hm => ?_⟩), hbud⟩
    · simp [gzclose_r_contract]
    · refine OSLocalEffect.to_framePreserved heff (fun b _ hna => ⟨fun ht => hna (Or.inl (hgo b (hmod b (Or.inl ht)))),
        fun hm => hna (Or.inl (hgo b (hmod b (Or.inr hm)))), fun hf => hna (Or.inl (hgo b (hfr b hf))),
        fun he => hna (Or.inr (Or.inr (Or.inr (Or.inl he)))), fun _ => hstr⟩)
        (fun b _ _ ha => hal b ha)
    · obtain ⟨_, hhb, hhk, _⟩ := (hInv.owned_heap_not_m0 (hgo b (hmod b (Or.inl ht)))).1
      rw [hb] at hhb; cases hhb; rw [hk] at hhk; cases hhk
    · obtain ⟨_, hhb, hhk, _⟩ := (hInv.owned_heap_not_m0 (hgo b (hmod b (Or.inr hm)))).1
      rw [hb] at hhb; cases hhb; rw [hk] at hhk; cases hhk
  · rcases hrdy with hc | ⟨_, gb, hpb, hhas⟩
    · cases hc
    simp only [PtrBlock, Option.some.injEq] at hpb
    subst hpb
    have hgo : ∀ b ∈ gw.ownedList, owned b := by
      obtain ⟨_, _, gw0, _, _, _, _, _, _, _, _, hb0, hi0, ho0, _⟩ := hInv.lookup_gz hhas
      have e : gw0 = gw := GzStateInvBase.gzr_witness_unique hi0 hgw hb0 (by rw [hb0]; exact hmode)
      subst e; exact ho0
    exact ⟨mr, mb, al, fr, heff, hbud, fun b hb => Or.inl (by
      rcases hb with hb | hb | hb
      · exact hgo b (hmod b (Or.inl hb))
      · exact hgo b (hmod b (Or.inr hb))
      · exact hgo b (hfr b hb)), hal⟩

end Zlib.Proof.GzreadPub
