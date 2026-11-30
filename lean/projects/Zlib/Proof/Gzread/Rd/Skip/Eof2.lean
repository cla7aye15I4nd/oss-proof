import Zlib.Proof.Gzread.Rd.Skip.Eof1
import Zlib.Proof.Gzread.ErrPost
import Zlib.Proof.Gzread.Look.OomPre

/-! # `gz_skip`, `eof` arm: `gz_error(state, Z_BUF_ERROR, "unexpected end of file")` as a `GZ_READ` step
(`Zlib.Proof.GzreadRdSkipEof2`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzrdEofStr : String := "unexpected end of file"

theorem gzrd_eofStr_alloc {m : Mem} {bid : BlockId} (hle : m.nextBlock ≤ bid)
    {base : UInt64} (hsz : gzrdEofStr.utf8ByteSize + 1 < ptrDiffLimit) :
    let m' := allocAt m bid hle (gzrdEofStr.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((gzrdEofStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    ROExt m m' ∧ OptCString m' (.ptr bid 0) := by
  intro m'
  let blk : Block := ⟨gzrdEofStr.utf8ByteSize + 1, 1, .ro, .global, base,
    fun i => .byte ((gzrdEofStr.toUTF8[i]?).getD 0), hsz, by decide, Nat.mod_one _⟩
  have hblk : m'.blocks bid = some blk := allocAt_blocks_eq m bid hle _ _ _ _ _ _ _ _ _
  have hro : ROExt m m' := by
    refine ⟨Nat.le_trans hle (Nat.le_succ _), ?_, ?_⟩
    · intro b hb
      exact allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hle))
    · intro b blk' hge hs
      by_cases heq : b = bid
      · subst b; rw [hblk] at hs; cases hs; exact ⟨rfl, rfl⟩
      · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ heq, m.fresh b hge] at hs; cases hs
  have hstr : m'.strlenAt bid 0 = some gzrdEofStr.utf8ByteSize := by
    let p := m.alloc (gzrdEofStr.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((gzrdEofStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)
    have hstr0 : p.2.strlenAt p.1 0 = some gzrdEofStr.utf8ByteSize :=
      strlenAt_alloc_strLit hsz rfl (by decide) (by decide)
    have hblks_eq : p.2.blocks p.1 = m'.blocks bid := by
      change p.2.blocks m.nextBlock = m'.blocks bid
      rw [alloc_blocks_eq, hblk]
    unfold Mem.strlenAt at hstr0 ⊢
    rw [← hblks_eq]
    exact hstr0
  exact ⟨hro, Or.inr ⟨bid, 0, _, rfl, hstr⟩⟩

/-- `gz_error(state, Z_BUF_ERROR, "unexpected end of file")` from a `GZ_READ` step precondition. -/
theorem gzrd_gzError_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} (hstepL : GzReadStepPre prog gEnv m0 os0 m os gw)
    (hsz : gzrdEofStr.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m.nextBlock ≤ sb) (base : UInt64)
    {rv : Val} {m'' : Mem} {os'' : OSState}
    (hpo : GzErrorCorePost prog gEnv m0 os0 (allocAt m sb hle (gzrdEofStr.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((gzrdEofStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
      [.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 (-5)), .ptr sb 0] rv m'' os'') :
    ∃ gw', os'' = os ∧ FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m'' os gw' ∧
      readIntField? prog.tags m'' (.ptr gw'.gzBid 0) "gzFile_s" "pos" =
        readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" ∧
      readNatField? prog.tags m'' (.ptr gw'.gzBid 0) "gzFile_s" "have" =
        readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" ∧
      readNatField? prog.tags m'' (.ptr gw'.gzBid 0) "gz_state" "size" =
        readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" ∧
      readIntField? prog.tags m'' (.ptr gw'.gzBid 0) "gz_state" "skip" =
        readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "skip" := by
  obtain ⟨hro, _⟩ := gzrd_eofStr_alloc (base := base) hle hsz
  generalize allocAt m sb hle (gzrdEofStr.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((gzrdEofStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _) = mS at hro hpo
  have hgzmem : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  have hnd := hstepL.2.1.1
  obtain ⟨gblk, hgb, hgk, _⟩ := hstepL.2.1.owned_heap gw.gzBid hgzmem
  have hgz0 := hstepL.2.2.2.1 gw.gzBid hgzmem
  have hne : gw.gzBid ≠ os.errnoBlk := by rw [hstepL.1.2.2.errnoBlkEq]; exact hgz0.2
  have hown2 : ∀ b ∈ gw.ownedList, ∃ blk, m.blocks b = some blk := fun b hb =>
    let ⟨blk, hb', _⟩ := hstepL.2.1.owned_heap b hb; ⟨blk, hb'⟩
  have hSe : ∀ b blk, m.blocks b = some blk → mS.blocks b = m.blocks b :=
    fun b blk hb => hro.2.1 b (lt_nextBlock_of_some hb)
  have hSg := hSe _ _ hgb
  have hinvS : GzStateInvBase false true true prog.tags gEnv mS gw :=
    GzStateInvBase.congr_blocks (fun b hb => let ⟨blk, hb'⟩ := hown2 b hb; hSe b blk hb')
      (fun b blk hb _ _ => hSe b blk hb) hstepL.2.1
  have hlibS := gzL_libGlobalsOk_roExt hstepL.1 hro
  have hmodeS : readIntField? prog.tags mS (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 := by
    rw [readIntField?_congr_block prog.tags hSg]; exact hstepL.2.2.1
  have hsafeS : GzStrmMsgSafe prog.tags mS os gw.gzBid := hstepL.2.2.2.2.2.congr_block hSg rfl
  obtain ⟨nm, hos3, effG, hinv3, hnm, _, hpG, _, hpF⟩ :=
    gzErr_after_gzError h hlibS hinvS hstepL.2.2.2.1 hmodeS (by decide) hpo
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
  have C := ((OSLocalEffect.refl m os).step_roExt_gen hro).trans effG
  have hpos_eq : readIntField? prog.tags m'' (.ptr gw.gzBid 0) "gzFile_s" "pos" =
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" := by
    unfold readIntField?; rw [hpF "pos" (by simp), readField?_congr_block prog.tags hSg]
  have hhave_eq : readNatField? prog.tags m'' (.ptr gw.gzBid 0) "gzFile_s" "have" =
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" := by
    unfold readNatField?; rw [hpF "have" (by simp), readField?_congr_block prog.tags hSg]
  have hsize_eq : readNatField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" "size" =
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" := by
    unfold readNatField?; rw [hpG "size" _ (by gz_schema_field_tac) (by decide), readField?_congr_block prog.tags hSg]
  have hmode'' : readIntField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 :=
    readIntField?_of_field_eq (hpG "mode" _ (by gz_schema_field_tac) (by decide)) hmodeS
  have hmemR : ∀ r, r ∈ ([] ++ [(gw.gzBid, 120, 136)] : List (BlockId × Nat × Nat)) → r = (gw.gzBid, 120, 136) := by
    intro r hr; simpa using hr
  have hNT : ∀ b, b ≠ gw.gzBid → ¬ TouchesBlock ([] ++ [(gw.gzBid, 120, 136)]) b := by
    rintro b hb ⟨r, hr, hrb⟩
    rw [hmemR r hr] at hrb; exact hb hrb.symm
  have hgzm0 : ∀ b, (m0.blocks b).isSome = true → b ≠ gw.gzBid := fun b hm0 he => by
    subst he; have h1 := hgz0.1; rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0
  have hmsgm0 : ∀ b, (m0.blocks b).isSome = true → ¬ (gw.msg? = some b) := fun b hm0 hm => by
    have h1 := (hstepL.2.2.2.1 b (by simp [GzWitness.ownedList, hm])).1
    rw [Option.isNone_iff_eq_none] at h1; rw [h1] at hm0; cases hm0
  have hgz_nf : ¬ gw.msg? = some gw.gzBid := fun hm => by
    simp only [GzWitness.ownedList] at hnd; rw [hm] at hnd
    simp only [Option.toList_some, List.cons_append] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp)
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
          have := (hnmF b h1).1; rw [hSe b blk hmb, hmb] at this; cases this
    · obtain ⟨h1, h2, h3, blk, hblk, hk, hpm⟩ := hstepL.2.2.2.2.1 b hb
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
        rw [hmemR r hr] at hrb; rw [← hrb]; exact hgzmem
      · rcases hf with hf | ⟨hm, _⟩
        · exact hf.elim
        · exact Or.inl (by simp [GzWitness.ownedList, hm])
      · rcases ha with ⟨ha, _⟩ | ha
        · exact ha.elim
        · exact Or.inr (Or.inl (memNm b ha))
    · refine OSLocalEffect.to_stackPostPreserved_lib hstepL.1 C rfl (fun b blk hb hk => ⟨fun ht => ?_, by simp⟩)
      obtain ⟨r, hr, hrb⟩ := ht
      rw [hmemR r hr] at hrb
      dsimp only at hrb; subst hrb; rw [hgb] at hb; cases hb; rw [hgk] at hk; cases hk
    · rcases ha with ⟨ha, _⟩ | ha
      · exact ha.elim
      · exact memNm b ha
    · exact gzStrmMsgSafe_of_osLocalEffect h effG ((hSe _ _ hgb).trans hgb) hne hgz_nf rfl
        (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega) hsafeS
  refine ⟨{ gw with msg? := nm }, rfl, ⟨STEP, _, _,
    gzAv_osEff_congr (a2 := fun b => b ∈ ({ gw with msg? := nm } : GzWitness).ownedList ∧ b ∉ gw.ownedList)
      (f2 := fun b => b ∈ gw.ownedList ∧ b ∉ ({ gw with msg? := nm } : GzWitness).ownedList)
      (fun b => ⟨fun ha => ?a1, fun hh => ?a2⟩) (fun b => ⟨fun hf => ?f1, fun hh => ?f2⟩) C, ?tch⟩,
    hpos_eq, hhave_eq, hsize_eq, by
      unfold readIntField?; rw [hpG "skip" _ (by gz_schema_field_tac) (by decide), readField?_congr_block prog.tags hSg]⟩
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
    · rw [hmemR r hr] at hrb; exact Or.inl (by rw [← hrb]; exact hgzmem)
    · simp at hmb

/-- The `gz_error` call keeps the `gz_skip` loop invariant (new witness, same handle). -/
theorem gzrd_skipInv_gzError {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness}
    (hst0 : GzReadStepPre prog gEnv m0 os0 m os gw) (I : GzrdSkipInv prog gEnv m0 os0 m os gw m1 os1 gw1)
    (hsz : gzrdEofStr.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m1.nextBlock ≤ sb) (base : UInt64)
    {rv : Val} {m'' : Mem} {os'' : OSState}
    (hpo : GzErrorCorePost prog gEnv m0 os0 (allocAt m1 sb hle (gzrdEofStr.utf8ByteSize + 1) 1 .ro .global base
      (fun i => .byte ((gzrdEofStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os1
      [.ptr gw1.gzBid 0, .int .i32 (BitVec.ofInt 32 (-5)), .ptr sb 0] rv m'' os'') :
    ∃ gw3, os'' = os1 ∧ GzrdSkipInv prog gEnv m0 os0 m os gw m'' os1 gw3 ∧ gw3.gzBid = gw1.gzBid := by
  obtain ⟨S1, F1, T1, B1, B2, SZ⟩ := I
  obtain ⟨gw3, hos, F, hp, hh, hs, -⟩ := gzrd_gzError_step h S1 hsz sb hle base hpo
  have hg3 : gw3.gzBid = gw1.gzBid := F.1.2.2.1
  rw [hg3] at hs
  exact ⟨gw3, hos, ⟨gzrd_stepPre_of_post F.1, frozenGzReadStepPost_trans (gzrd_own_isSome hst0) F1 F,
    fun hi => GzStateInvBase.tighten (T1 hi) F.1.2.2.2.2.1 hp hh, B1, B2, gzrd_skipSzOK_step SZ F1.1.2.2.1 (Or.inl hs)⟩,
    F.1.2.2.1⟩

end Zlib.Proof.GzreadRd
