import Zlib.Proof.Gzread.Load.Post4

/-! # `gz_load` exit posts: `GzStateInvCore` at the return (`Zlib.Proof.GzreadLoadPost5`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

namespace GzLoadFin
variable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState} {gw : GzWitness}
  {bb : BlockId} {bo : Nat} {len : BitVec 32} {hb : BlockId} {hoff : Int64} {mf : Mem} {osf : OSState}
  {hv : BitVec 32} {again' eof' : Int}

theorem mrE_sub (_F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof')
    {r : BlockId × Nat × Nat} (hr : r ∈ mrE gw.gzBid bb bo len hb hoff) : r ∈ gzLoadMrF gw.gzBid bb bo len hb hoff := by
  unfold mrE at hr; split at hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [gzLoadMrF, List.mem_cons, List.not_mem_nil, or_false]; rcases hr with h | h | h <;> simp [h]
  · exact hr

theorem inv (F : GzLoadFin prog gEnv m0 os0 m os gw bb bo len hb hoff mf osf hv again' eof') :
    GzStateInvBase false true true prog.tags gEnv mf gw := by
  have h := F.step.1.1
  have hlib := F.step.1
  have hmode := F.step.2.2.1
  have hfresh := F.step.2.2.2.1
  have hstrv := F.step.2.2.2.2.1
  have hge := F.gz_ne_err
  have hbbe : bb ≠ os.errnoBlk := fun he => F.disj bb rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))
  have hbbs : os.strerrorBlk ≠ some bb := fun hs => F.disj bb rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs)))))
  obtain ⟨b1, o1, bblk, hp1, hbbm, hbbrw, _⟩ := F.wr
  cases hp1
  obtain ⟨m1, hinv1, _, heff1, hlib1, hgz1, hoth1⟩ := gzLoad_split hlib F.libOk F.step.2.1 hmode hfresh hstrv F.effE F.str
    (fun r hr => by
      rcases mrE_touch F ⟨r, hr, rfl⟩ with h1 | h1 | ⟨_, h1⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1))
    F.hb_cases F.bb_ne_gz (fun he => F.disj bb rfl (Or.inr (Or.inl he)))
    (fun hm => F.disj bb rfl (Or.inr (Or.inr (Or.inl hm))))
    (fun hm => F.disj bb rfl (Or.inr (Or.inr (Or.inr (Or.inl hm)))))
    (fun blk hblk => by rw [hbbm] at hblk; cases hblk; exact hbbrw)
    (fun blk hblk => by
      obtain ⟨blk', hb', hm⟩ := OSLocalEffect.some_of_some F.effE hblk hbbe hbbs
      exact ⟨blk', hb', hm, fun i hi => F.presc blk blk' hblk hb' i hi⟩)
  rcases F.step.2.1 with ⟨hnd, hgzb, hpath, hmsg, mode, fd, size, want, direct, again, past, level, strategy, skip, err,
    xHave, xPos, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, b1', b2, b3, b4, b5, b6, b7, b8, b9, b10, hmr,
    hmw, hsz0, hread, hwrite⟩
  rw [hmode] at f1; cases f1
  obtain ⟨sz0, hsz0', hszpos⟩ := F.sz
  rw [f3] at hsz0'; cases hsz0'
  have hgzeq : ∀ st fld off, readField? prog.tags m1 (.ptr gw.gzBid off) st fld = readField? prog.tags m (.ptr gw.gzBid off) st fld :=
    fun _ _ _ => readField?_congr_block prog.tags hgz1
  have hm1N : ∀ fld n, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld = some n →
      readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = some n := fun _ _ h' => readNatField?_of_field_eq (hgzeq _ _ _) h'
  -- the `x.have` value at the return
  let xHaveN : Nat := if hb = gw.gzBid then hv.toNat else xHave
  have hxh : readNatField? prog.tags mf (.ptr gw.gzBid 0) "gzFile_s" "have" = some xHaveN := by
    by_cases hg : hb = gw.gzBid
    · simp only [xHaveN, hg, ↓reduceIte]; exact F.have_eq hg
    · simp only [xHaveN, hg, ↓reduceIte]; exact readNatField?_of_field_eq (F.have_ne hg) f12
  have hpos' : readIntField? prog.tags mf (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos :=
    readIntField?_of_field_eq (F.xf (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_pos) (by decide)
      (by rw [← sizeofTy_unqual]; change 16 + sizeofTy _ (.int .i64) ≤ 24; rw [sizeofTy_int]; decide)) f13
  have hfilter : ∀ r ∈ (mrE gw.gzBid bb bo len hb hoff).filter (fun r => r.1 = gw.gzBid),
      r.2 = (76, 80) ∨ r.2 = (88, 92) ∨ r.2 = (0, 4) := fun r hr => by
    have hr' := List.mem_filter.mp hr
    exact F.ranges r (F.mrE_sub hr'.1) (by simpa using hr'.2)
  have key := gzStateInvBase_of_gz_mut_again (tP := false) (herr_rng' := b2.2) (clearMsg := false) (wantN := want) (xHaveN := xHaveN)
    (past' := past) (skip' := skip) (err' := err) (xPos' := xPos) (again' := again')
    h hlib1 hinv1 hfresh
    (heff1.congr_freed (fun _ => ⟨False.elim, fun ⟨hc, _⟩ => by cases hc⟩)) rfl
    (fun r hr => by simpa using (List.mem_filter.mp hr).2)
    (fun r hr => by rcases hfilter r hr with h1 | h1 | h1 <;> rw [h1] <;> dsimp only <;> omega)
    (readNatField?_of_field_eq (F.gzf (by gz_schema_field_tac : gzStateSchema.field? "want" = some _) (by decide)) f4)
    (readIntField?_of_field_eq (F.gzf (by gz_schema_field_tac : gzStateSchema.field? "past" = some _) (by decide)) f7)
    (readIntField?_of_field_eq (F.gzf (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _) (by decide)) f10)
    (readIntField?_of_field_eq (F.gzf (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) (by decide)) f11)
    hxh hpos' F.again
    (fun e he hne => by
      rw [F.eof] at he; cases he
      rcases F.ageof hne with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (readNatField?_of_field_eq (F.strmf (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)) h1))
    (fun h0 => by rw [hm1N _ _ f3] at h0; cases h0; omega)
    (fun _ => ⟨eof', F.eof⟩)
    (by simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun r hr => by rcases hfilter r hr with h1 | h1 | h1 <;> rw [h1] <;> dsimp only <;> omega, b2.1⟩)
    b3 b4
    (fun s hs => by rw [hm1N _ _ f3] at hs; cases hs; exact b5)
    (by
      refine ⟨b6, b7, ?_, ?_, fun hm31 => ?_⟩
      · by_cases hg : hb = gw.gzBid
        · simp only [xHaveN, hg, ↓reduceIte]; have := (F.pos1 hg xPos f13).1; omega
        · simp only [xHaveN, hg, ↓reduceIte]; exact b8
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hg : hb = gw.gzBid
        · simp only [xHaveN, hg, ↓reduceIte]; have := (F.pos1 hg xPos f13).2; have := F.le; omega
        · simp only [xHaveN, hg, ↓reduceIte]; simpa using b9
      · rw [readIntField?_of_field_eq (hgzeq _ _ _) hmode] at hm31; cases hm31)
    (fun hs => by rw [hm1N _ _ f3] at hs; cases hs; omega)
    (fun s hs hspos hm7 => by
      rw [hm1N _ _ f3] at hs; cases hs
      refine ⟨Or.inl (fun r hr => by rcases hfilter r hr with h1 | h1 | h1 <;> rw [h1] <;> dsimp only <;> omega), ?_, ?_⟩
      · by_cases hg : hb = gw.gzBid
        · obtain ⟨sz1, ob, hsz1, _, _, hlen2, _⟩ := F.gzc hg
          rw [f3] at hsz1; cases hsz1
          simp only [xHaveN, hg, ↓reduceIte]; have := F.le; omega
        · simp only [xHaveN, hg, ↓reduceIte]
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrx⟩ := hread ⟨hszpos, rfl⟩
          exact (hrx rfl).1
      · by_cases hg : hb = gw.gzBid
        · right
          intro outBid outBlk hob' hblk1
          obtain ⟨sz1, ob, hsz1, hob, hbp, hlen2, hnext⟩ := F.gzc hg
          rw [f3] at hsz1; cases hsz1
          rw [hob] at hob'; cases hob'
          simp only [Val.ptr.injEq] at hbp
          obtain ⟨rfl, hbo0⟩ := hbp
          have hbo0' : bo = 0 := gzr_int64_ofNat_inj_lt (by have := F.bo_lt; omega) (by decide) hbo0
          subst hbo0'
          have hblkf : mf.blocks bb = some outBlk := by rw [← hoth1 bb F.bb_ne_gz]; exact hblk1
          refine ⟨0, ?_, ?_, fun j hj => ?_⟩
          · rw [F.xf (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_next) (by decide)
              (by rw [sizeofTy_ptr]; decide)]; exact hnext
          · simp only [xHaveN, hg, ↓reduceIte]; have := F.le; omega
          · simp only [xHaveN, hg, ↓reduceIte] at hj
            have := F.conc outBlk hblkf j hj; simpa using this
        · simp only [xHaveN, hg, ↓reduceIte]
          rcases hinv1 with ⟨_, _, _, _, mode1, _, size1, _, _, _, _, _, _, _, _, xHave1, _, g1, _, g3, _, _, _, _, _, _, _, _, g12, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, hread1, _⟩
          rw [readIntField?_of_field_eq (hgzeq _ _ _) hmode] at g1; cases g1
          rw [hm1N _ _ f3] at g3; cases g3
          rw [readNatField?_of_field_eq (hgzeq _ _ _) f12] at g12; cases g12
          obtain ⟨_, _, outBid1, _, _, outBlk1, _, houtw1, _, _, _, _, _, _, _, hout_m1, _, _, _, _, _, _, _, _, _, _, hrx1⟩ :=
            hread1 ⟨hszpos, rfl⟩
          rcases (hrx1 rfl).2 with h0 | ⟨xOff, hnx, hle1, hby⟩
          · exact Or.inl h0
          · right
            intro outBid outBlk hob' hblk1
            rw [houtw1] at hob'; cases hob'
            rw [hout_m1] at hblk1; cases hblk1
            refine ⟨xOff, ?_, hle1, hby⟩
            rw [F.xf (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_next) (by decide) (by rw [sizeofTy_ptr]; decide),
              ← hgzeq]; exact hnx)
    (fun s hs hspos hm31 => by rw [readIntField?_of_field_eq (hgzeq _ _ _) hmode] at hm31; cases hm31)
  simpa using key

end GzLoadFin

end Zlib.Proof
