import Zlib.Proof.Gzread.Look.Top.Top4

/-! # `gz_look`, allocation failure: `FrozenGzLookPost(-1)` after `gz_error` (`Zlib.Proof.GzreadLookOomPost`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem frozenGzLookPost_oom {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {m2 : Mem} {os2 : OSState}
    (hp : GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0])
    (hs0 : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0)
    (hAF : GzLookAfterFree m os gw.gzBid m2 os2)
    (hsz : gzLookOomStr.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m2.nextBlock ≤ sb) (base : UInt64)
    {rv : Val} {m'' : Mem} {os'' : OSState}
    (hpo : GzErrorCorePost prog gEnv m0 os0 (allocAt m2 sb hle (gzLookOomStr.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((gzLookOomStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os2
      [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] rv m'' os'') :
    GzrLookAt prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 (BitVec.ofInt 32 (-1))) m'' os'' := by
  obtain ⟨gwL, hargsL, hstepL, _, _⟩ := hp
  simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsL
  -- work with the precondition's witness `gwL`
  rw [hargsL] at hs0 hAF hpo ⊢
  clear hargsL gw
  rename GzWitness => gw
  have herr4 := gzr_err_m4 hpo
  have step2 := gzLook_stepPre_afterFree h hstepL hs0 hAF
  obtain ⟨hos2, hmut⟩ := hAF
  subst os2
  obtain ⟨hro, _⟩ := gzL_oomStr_alloc (base := base) hle hsz
  generalize allocAt m2 sb hle (gzLookOomStr.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((gzLookOomStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _) = mS at hro hpo
  have hgzmem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hnd := hstepL.2.1.1
  obtain ⟨gblk, hgb, hgk, _⟩ := hstepL.2.1.owned_heap gw.gzBid hgzmem
  have hgz0 := hstepL.2.2.2.1 gw.gzBid hgzmem
  have hne : gw.gzBid ≠ os.errnoBlk := by rw [hstepL.1.2.2.errnoBlkEq]; exact hgz0.2
  have hown2 : ∀ b ∈ gw.ownedList, ∃ blk, m2.blocks b = some blk := fun b hb =>
    let ⟨blk, hb', _⟩ := step2.2.1.owned_heap b hb; ⟨blk, hb'⟩
  have hSe : ∀ b blk, m2.blocks b = some blk → mS.blocks b = m2.blocks b :=
    fun b blk hb => hro.2.1 b (lt_nextBlock_of_some hb)
  obtain ⟨g2, hg2⟩ := hown2 _ hgzmem
  have hSg := hSe _ _ hg2
  have hinvS : GzStateInvBase false true true prog.tags gEnv mS gw :=
    GzStateInvBase.congr_blocks (fun b hb => let ⟨blk, hb'⟩ := hown2 b hb; hSe b blk hb')
      (fun b blk hb _ _ => hSe b blk hb) step2.2.1
  have hlibS := gzL_libGlobalsOk_roExt step2.1 hro
  have hmodeS : readIntField? prog.tags mS (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 := by
    rw [readIntField?_congr_block prog.tags hSg]; exact step2.2.2.1
  obtain ⟨nm, hos3, effG, hinv3, hnm, _, hpG, _, hpF⟩ :=
    gzErr_after_gzError h hlibS hinvS step2.2.2.2.1 hmodeS (by decide) hpo
  subst os''
  have hnmF : ∀ b, nm = some b → (mS.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk := by
    intro b hb; subst hb; exact hnm
  have hownS : ∀ b ∈ gw.ownedList, (mS.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, hb'⟩ := hown2 b hb; rw [hSe b blk hb', hb']; rfl
  have hnm_notown : ∀ b, nm = some b → b ∉ gw.ownedList := fun b hn hb => by
    have h1 := (hnmF b hn).1; have h2 := hownS b hb
    rw [Option.isNone_iff_eq_none] at h1; rw [h1] at h2; cases h2
  have memN : ∀ x, x ∈ ({ gw with msg? := none } : GzWitness).ownedList → x ∈ gw.ownedList :=
    fun x hx => (gw_mem_of_none (nm := gw.msg?) hx : x ∈ gw.ownedList)
  have memNm : ∀ x, nm = some x → x ∈ ({ gw with msg? := nm } : GzWitness).ownedList := fun x hn => by
    subst hn; exact (gw_perm_set_msg gw x).mem_iff.mpr (by simp)
  have E1 : OSLocalEffect m m2 os os [(gw.gzBid, 48, 64)] (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.step_range_mem ((OSLocalEffect.refl m os).mono (fun _ _ ⟨_, h, _⟩ => by cases h)
      (fun _ ⟨_, h, _⟩ => by cases h) (fun _ h => h) (fun _ h => h)) hmut (by simp [hgb]) (.head _)
      (Nat.le_refl _) (Nat.le_refl _)
  have C := (E1.step_roExt_gen hro).trans effG
  have hGS : ∀ fld, fld ≠ "in" → fld ≠ "out" →
      readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld := by
    intro fld h1 h2
    refine gzAv_readField_pres E1 hgb hne id (fun _ => rfl) rfl (gzStateSchemaComplete_of_init h)
      (gzStateLayoutOK_of_init h) (off := 0) (base := 0) rfl (by decide) (fun fd hmem hname => ?_)
    have hall : gzStateSchema.fields.all
        (fun f => f.name == "in" || f.name == "out" || decide (64 ≤ f.off ∨ f.off + f.sz ≤ 48)) = true := by decide
    have := List.all_eq_true.mp hall fd hmem
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rcases this with (h3 | h3) | h3
    · exact absurd (hname.symm.trans h3) h1
    · exact absurd (hname.symm.trans h3) h2
    · omega
  have hGF : ∀ fld, readField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" fld =
      readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" fld := by
    intro fld
    refine gzAv_readField_pres E1 hgb hne id (fun _ => rfl) rfl (h.base.prog_tags_eq ▸ gzFileSchemaComplete)
      (h.base.prog_tags_eq ▸ gzFileLayoutOK) (off := 0) (base := 0) rfl (by decide) (fun fd hmem _ => ?_)
    have hall : gzFileSchema.fields.all (fun f => decide (f.off + f.sz ≤ 48)) = true := by decide
    have := of_decide_eq_true (List.all_eq_true.mp hall fd hmem)
    exact Or.inr (by omega)
  have hpos_eq : readIntField? prog.tags m'' (.ptr gw.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" := by
    unfold readIntField?; rw [hpF "pos" (by simp), readField?_congr_block prog.tags hSg, hGF "pos"]
  have hhave_eq : readNatField? prog.tags m'' (.ptr gw.gzBid 0) "gzFile_s" "have" =
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" := by
    unfold readNatField?; rw [hpF "have" (by simp), readField?_congr_block prog.tags hSg, hGF "have"]
  have hskip_eq : readIntField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" "skip" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" := by
    unfold readIntField?
    rw [hpG "skip" _ (by gz_schema_field_tac) (by decide), readField?_congr_block prog.tags hSg,
      hGS "skip" (by decide) (by decide)]
  have hsize'' : readNatField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" "size" = some 0 := by
    refine readNatField?_of_field_eq ?_ hs0
    rw [hpG "size" _ (by gz_schema_field_tac) (by decide), readField?_congr_block prog.tags hSg,
      hGS "size" (by decide) (by decide)]
  have hmode'' : readIntField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 :=
    readIntField?_of_field_eq (hpG "mode" _ (by gz_schema_field_tac) (by decide)) hmodeS
  have hNT : ∀ b, b ≠ gw.gzBid → ¬ TouchesBlock ([(gw.gzBid, 48, 64)] ++ [(gw.gzBid, 120, 136)]) b := by
    rintro b hb ⟨r, hr, hrb⟩
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | rfl <;> exact hb hrb.symm
  have hgzm0 : ∀ b, (m0.blocks b).isSome = true → b ≠ gw.gzBid := fun b hm0 he => by
    subst he; have h1 := hgz0.1; rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0
  have hmsgm0 : ∀ b, (m0.blocks b).isSome = true → ¬ (gw.msg? = some b) := fun b hm0 hm => by
    have h1 := (hstepL.2.2.2.1 b (by simp [GzWitness.ownedList, hm])).1
    rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0
  have STEP : GzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m'' os { gw with msg? := nm } := by
    refine ⟨OSLocalEffect.to_libGlobalsOk hstepL.1 C (fun b hm0 _ => ⟨hNT b (hgzm0 b hm0), by simp,
        fun hf => by rcases hf with hf | ⟨hm, _⟩; exact hf; exact hmsgm0 b hm0 hm, fun _ => rfl⟩) (fun _ => rfl),
      rfl, rfl, rfl, hinv3, hmode'', fun b hb => ?_, fun b hb hnb => ?_, fun b hb => ?_, fun b hb => Or.inl hb,
      ?_, ?_, OSLocalEffect.to_noHeapLeak C (fun b ha => ?_), ?_⟩
    · rcases gw_mem_set_msg hb with h1 | h1
      · exact hstepL.2.2.2.1 b (memN b h1)
      · exact ⟨(hnmF b h1).2.1, (hnmF b h1).2.2⟩
    · rcases gw_mem_set_msg hb with h1 | h1
      · exact absurd (memN b h1) hnb
      · cases hmb : m.blocks b with
        | none => rfl
        | some blk =>
          exfalso
          have hbg : b ≠ gw.gzBid := fun he => hnb (he ▸ hgzmem)
          have e2 : m2.blocks b = some blk := (hmut.2.1 b hbg).trans hmb
          have := (hnmF b h1).1; rw [hSe b blk e2, e2] at this; cases this
    · obtain ⟨h1, h2, h3, blk, hblk, hk, hpm⟩ := step2.2.2.2.2.1 b hb
      have hnot : b ∉ ({ gw with msg? := nm } : GzWitness).ownedList := fun h' => by
        rcases gw_mem_set_msg h' with h4 | h4
        · exact h1 (memN b h4)
        · have := (hnmF b h4).1; rw [hSe b blk hblk, hblk] at this; cases this
      have hbg : b ≠ gw.gzBid := fun he => h1 (he ▸ hgzmem)
      have hS : mS.blocks b = some blk := (hSe b blk hblk).trans hblk
      have hkeep := effG.2.2.2.2.1 b (by simp [hS]) (fun ⟨r, hr, hrb⟩ => by
          simp only [List.mem_singleton] at hr; subst hr; exact hbg hrb.symm) id
        (fun hm => h1 (by simp [GzWitness.ownedList, hm])) h3 (fun _ => rfl)
      exact ⟨hnot, h2, h3, blk, hkeep.trans hS, hk, hpm⟩
    · refine OSLocalEffect.to_framePreserved C (fun b _ hna => ⟨fun ht => hna (Or.inl ?_), by simp,
        fun hf => hna ?_, fun he => hna (Or.inr (Or.inr (Or.inr (Or.inl he)))), fun _ => rfl⟩)
        (fun b _ hna ha => hna ?_)
      · obtain ⟨r, hr, hrb⟩ := ht
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with rfl | rfl <;> (rw [← hrb]; exact hgzmem)
      · rcases hf with hf | ⟨hm, _⟩
        · exact hf.elim
        · exact Or.inl (by simp [GzWitness.ownedList, hm])
      · rcases ha with ⟨ha, _⟩ | ha
        · exact ha.elim
        · exact Or.inr (Or.inl (memNm b ha))
    · refine OSLocalEffect.to_stackPostPreserved_lib hstepL.1 C rfl (fun b blk hb hk => ⟨fun ht => ?_, by simp⟩)
      obtain ⟨r, hr, hrb⟩ := ht
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl <;>
      · dsimp only at hrb; subst hrb; rw [hgb] at hb; cases hb; rw [hgk] at hk; cases hk
    · rcases ha with ⟨ha, _⟩ | ha
      · exact ha.elim
      · exact memNm b ha
    · intro size hs hpos
      rw [hsize''] at hs; cases hs; exact absurd hpos (Nat.lt_irrefl 0)
  refine ⟨gw, BitVec.ofInt 32 (-1), { gw with msg? := nm }, rfl, rfl, hstepL, Or.inr (by decide),
    fun hI => hI.tighten hinv3 hpos_eq hhave_eq, hpos_eq, hskip_eq, fun h0 _ => by rw [hhave_eq]; exact h0,
    fun _ hr0 => absurd hr0 (by decide), fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, ⟨STEP, _, _,
    gzAv_osEff_congr (a2 := fun b => b ∈ ({ gw with msg? := nm } : GzWitness).ownedList ∧ b ∉ gw.ownedList)
      (f2 := fun b => b ∈ gw.ownedList ∧ b ∉ ({ gw with msg? := nm } : GzWitness).ownedList)
      (fun b => ⟨fun ha => ?a1, fun hh => ?a2⟩) (fun b => ⟨fun hf => ?f1, fun hh => ?f2⟩) C, ?tch⟩,
    fun hr0 => absurd hr0 (by decide), fun _ _ => ⟨-4, herr4, by decide, by decide⟩, Or.inr hs0⟩
  case a1 =>
    rcases ha with ⟨ha, _⟩ | ha
    · exact ha.elim
    · exact ⟨memNm b ha, hnm_notown b ha⟩
  case a2 =>
    obtain ⟨h1, h2⟩ := hh
    rcases gw_mem_set_msg h1 with h3 | h3
    · exact absurd (memN b h3) h2
    · exact Or.inr h3
  case f1 =>
    rcases hf with hf | ⟨hm, _⟩
    · exact hf.elim
    · refine ⟨by simp [GzWitness.ownedList, hm], fun h' => ?_⟩
      rcases gw_mem_set_msg h' with h4 | h4
      · exact gw_msg_not_mem_none hnd hm h4
      · exact hnm_notown b h4 (by simp [GzWitness.ownedList, hm])
  case f2 =>
    obtain ⟨h1, h2⟩ := hh
    have h1' : b ∈ ({ gw with msg? := gw.msg? } : GzWitness).ownedList := h1
    rcases gw_mem_set_msg h1' with h3 | h3
    · exact absurd (gw_mem_of_none (nm := nm) h3) h2
    · obtain ⟨blk, hb', _⟩ := hstepL.2.1.owned_heap b h1
      exact Or.inr ⟨h3, by simp [hb']⟩
  case tch =>
    intro b hb
    rcases hb with ⟨r, hr, hrb⟩ | hmb
    · simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl <;> exact Or.inl (by rw [← hrb]; exact hgzmem)
    · simp at hmb

end Zlib.Proof
