import Zlib.Proof.Gzread.Load.Post5

/-! # `gz_load` exit posts: `FrozenGzLoadPost` at a non-error return (`Zlib.Proof.GzreadLoadPost6`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

namespace GzLoadFin
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState} {gw : GzWitness}
  {bb : BlockId} {bo : Nat} {len : BitVec 32} {hb : BlockId} {hoff : Int64} {mf : Mem} {osf : OSState}
  {hv : BitVec 32} {again' eof' : Int}

theorem inMut_bb (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') {i : Nat}
    (hi : InMutRanges (mrE gw.gzBid bb bo len hb hoff) bb i) : bo ≤ i ∧ i < bo + len.toNat := by
  obtain ⟨r, hr, hr1, h2, h3⟩ := hi
  have hr' := F.mrE_sub hr
  simp only [gzLoadMrF, List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl
  · exact absurd hr1.symm F.bb_ne_gz
  · exact absurd hr1.symm F.bb_ne_gz
  · exact absurd hr1 F.hb_ne_bb
  · exact ⟨h2, h3⟩

theorem strmSafe (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') :
    GzStrmMsgSafe prog.tags mf osf gw.gzBid := by
  intro size hs hpos hmd old ho mb hmb
  have hs' := readNatField?_of_field_eq
    (F.gzf (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) (by decide)).symm hs
  have hmd' := readIntField?_of_field_eq
    (F.gzf (by gz_schema_field_tac : gzStateSchema.field? "mode" = some _) (by decide)).symm hmd
  rw [F.strmf (by gz_schema_field_tac : zStreamSchema.field? "msg" = some _)] at hmb
  rw [F.str] at ho
  exact F.step.2.2.2.2.2 size hs' hpos hmd' old ho mb hmb

theorem stepPost (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') :
    GzReadStepPost prog gEnv m0 os0 m os gw
      (fun b => (hb ≠ gw.gzBid ∧ b = hb) ∨ (len.toNat > 0 ∧ PtrBlock (.ptr bb (Int64.ofNat bo)) = some b)) mf osf gw := by
  obtain ⟨gblk, hgb, hgk, _⟩ := F.step.2.1.2.1
  refine ⟨F.libOk, F.eff.2.1, rfl, rfl, F.inv, readIntField?_of_field_eq (F.gzf (by gz_schema_field_tac :
      gzStateSchema.field? "mode" = some _) (by decide)) F.step.2.2.1, F.step.2.2.2.1, fun b hb1 hnb => absurd hb1 hnb,
    fun b hbs => ?_, fun b hbs => Or.inl (F.str ▸ hbs), F.framePres, ⟨F.eff.1, fun b blk hbm hk => ?_⟩,
    OSLocalEffect.to_noHeapLeak F.effE (fun _ hf => hf.elim), F.strmSafe⟩
  · rw [F.str] at hbs
    obtain ⟨h1, h2, h3, blk, hblk, hk, hp⟩ := F.step.2.2.2.2.1 b hbs
    have hnt : ¬ TouchesBlock (mrE gw.gzBid bb bo len hb hoff) b := fun ht => by
      rcases mrE_touch F ht with rfl | rfl | ⟨_, rfl⟩
      · exact h1 F.gz_mem
      · exact F.hs b hbs rfl
      · exact F.disj b rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hbs)))))
    exact ⟨h1, h2, by rw [F.eff.2.1]; exact h3, blk,
      (F.effE.2.2.2.2.1 b (by simp [hblk]) hnt id id h3 (fun _ => F.str)).trans hblk, hk, hp⟩
  · have hne : b ≠ os.errnoBlk := fun he => by
      subst he; obtain ⟨eblk, heb, _, _, _, hek⟩ := F.step.1.2.2.errnoValid
      rw [heb] at hbm; cases hbm; rw [hek] at hk; cases hk
    have hns : os.strerrorBlk ≠ some b := fun hs => by
      obtain ⟨_, _, _, sblk, hsb, hsk, _⟩ := F.step.2.2.2.2.1 b hs
      rw [hsb] at hbm; cases hbm; rw [hsk] at hk; cases hk
    by_cases ht : TouchesBlock (mrE gw.gzBid bb bo len hb hoff) b
    · obtain ⟨blk', hb', hm, _⟩ := F.effE.2.2.2.2.2.1 b blk hbm hne (Or.inl ht) id (fun hs => absurd hs hns)
      refine ⟨fun hnot => ?_, blk', hb', hm.2.2.2.1.trans hk⟩
      exfalso
      rcases mrE_touch F ht with rfl | rfl | ⟨hl, rfl⟩
      · rw [hgb] at hbm; cases hbm; rw [hgk] at hk; cases hk
      · by_cases hg : b = gw.gzBid
        · subst hg; rw [hgb] at hbm; cases hbm; rw [hgk] at hk; cases hk
        · exact hnot (Or.inl ⟨hg, rfl⟩)
      · exact hnot (Or.inr ⟨hl, rfl⟩)
    · have := (F.effE.2.2.2.2.1 b (by simp [hbm]) ht id id hne (fun hs => absurd hs hns)).trans hbm
      exact ⟨fun _ => this, blk, this, hk⟩

end GzLoadFin

end Zlib.Proof
