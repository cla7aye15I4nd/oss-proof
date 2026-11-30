import Zlib.Proof.Gzread.Dc.Fin
import Zlib.Proof.Gzread.ErrPost
import Zlib.Proof.Gzread.ErrInv2

/-! # `gz_decomp` (4): a `gz_error` call as a `GZ_READ` step (`Zlib.Proof.GzreadDcErrStep`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

/-- `gz_error(state, ev, msg)` (`ev ≠ 0`) at a read-only extension `mS` of a `GZ_READ` step-precondition state
(copy of `gzrd_gzError_step`, generalized in the code, message and allocation). -/
theorem gzd_gzError_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} (hstepL : GzReadStepPre prog gEnv m0 os0 m os gw)
    {mS : Mem} (hro : ROExt m mS) {ev : BitVec 32} (hev : ev.toInt ≠ 0) (hevr : -5 ≤ ev.toInt ∧ ev.toInt ≤ 0) {sb : BlockId}
    {rv : Val} {m'' : Mem} {os'' : OSState}
    (hpo : GzErrorCorePost prog gEnv m0 os0 mS os [.ptr gw.gzBid 0, .int .i32 ev, .ptr sb 0] rv m'' os'') :
    ∃ gw', os'' = os ∧ FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m'' os gw' ∧
      readIntField? prog.tags m'' (.ptr gw'.gzBid 0) "gzFile_s" "pos" =
        readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" ∧
      readNatField? prog.tags m'' (.ptr gw'.gzBid 0) "gzFile_s" "have" =
        readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" ∧
      (∀ fld fd, gzStateSchema.field? fld = some fd → (136 ≤ fd.off ∨ fd.off + fd.sz ≤ 120) →
        readField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld) ∧
      (∀ fld fd, zStreamSchema.field? fld = some fd →
        readField? prog.tags m'' (.ptr gw.gzBid 136) "z_stream_s" fld = readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" fld) ∧
      (∀ fld, fld ∈ (["have", "next", "pos"] : List String) →
        readField? prog.tags m'' (.ptr gw.gzBid 0) "gzFile_s" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" fld) ∧
      (∀ b, b ≠ gw.gzBid → gw.msg? ≠ some b → b ≠ os.errnoBlk → (m.blocks b).isSome = true → m''.blocks b = m.blocks b) ∧
      gw'.gzBid = gw.gzBid ∧ gw'.pathBid = gw.pathBid ∧ gw'.in? = gw.in? ∧ gw'.out? = gw.out? ∧
      gw'.stream? = gw.stream? ∧ (∀ b, gw'.msg? = some b → (m.blocks b).isNone = true) := by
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
  obtain ⟨nm, hos3, effG, hinv3, hnm, _, hpG, hpZ, hpF⟩ :=
    gzErr_after_gzError h hlibS hinvS hstepL.2.2.2.1 hmodeS hev hpo hevr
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
    hpos_eq, hhave_eq,
    fun fld fd hf hd => (hpG fld fd hf hd).trans (readField?_congr_block prog.tags hSg),
    fun fld fd hf => (hpZ fld fd hf).trans (readField?_congr_block prog.tags hSg),
    fun fld hf => (hpF fld hf).trans (readField?_congr_block prog.tags hSg),
    fun b hb hm he hs => by
      obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hs
      have hS : mS.blocks b = some blk := (hSe b blk hblk).trans hblk
      exact (effG.2.2.2.2.1 b (by simp [hS]) (fun ⟨r, hr, hrb⟩ => by
          simp only [List.mem_singleton] at hr; subst hr; exact hb hrb.symm) id (fun h' => hm h') he
        (fun _ => rfl)).trans (hSe b blk hblk),
    rfl, rfl, rfl, rfl, rfl, fun b hb => by
      have := (hnmF b hb).1
      cases hmb : m.blocks b with
      | none => rfl
      | some blk => rw [hSe b blk hmb, hmb] at this; cases this⟩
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

end Zlib.Proof.GzreadDc
