import Zlib.Proof.Gzwrite.Zero.Help
import Zlib.Proof.Gzwrite.Zero.SpecOf
import Zlib.Proof.Gzwrite.Zero.Entry
import Zlib.Proof.Gzwrite.Comp.RestL

/-! # `gz_zero`: the residual outside the loop body, and the spec (`Zlib.Proof.GzwriteZeroClose`)

Everything of `GzZeroResidual` except one loop iteration is proved here: the `gz_init` entry, the
`avail_in`/`gz_comp` pre-flush (both returns), the loop entry `GzwZeroLI … 1`, the termination measure `skip`,
and the loop exit.  One iteration is the named hypothesis `GzwZeroBodyHyp`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxHeartbeats 400000

/-- One iteration of the `gz_zero` loop, from the loop invariant (given the step from the function entry to the
loop entry). -/
def GzwZeroBodyHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (Q : Prop) (cfg : AnnConfig)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gwE : GzWitness) (gz : BlockId) (mm : Mem) (osm : OSState) (gwM0 : GzWitness),
    gwE.gzBid = gz → gwM0.gzBid = gz →
    FrozenGzWriteStepPostCore true prog gEnv m0 os0 m os gwE mm osm gwM0 →
    GzWriteStepPre prog gEnv m0 os0 m os gwE →
    (∀ fld, fld ∈ (["want", "direct", "level", "strategy"] : List String) →
      readField? prog.tags mm (.ptr gz 0) "gz_state" fld = readField? prog.tags m (.ptr gz 0) "gz_state" fld) →
    (∀ s, readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some s → s > 0 →
      readNatField? prog.tags mm (.ptr gz 0) "gz_state" "size" = some s) →
    ∀ m' os' nv rv (f : BitVec 32), GzwZeroLI prog gEnv m0 os0 gz mm osm m' os' f →
    ∀ kk : ContPost,
      kk.onReturn = (fnEntryPost gzwriteTU_fn_gz_zero (GzwZeroPostCQ Q prog gEnv m0 os0) m os [.ptr gz 0]).onReturn →
      (∀ m'' os'' nv' rv' (f' : BitVec 32) (vals : FieldVals) (sk : BitVec 64),
        GzZeroSkipDec prog.tags gz m' os' m'' os'' sk → GzwZeroLI prog gEnv m0 os0 gz mm osm m'' os'' f' →
        StructAt prog.tags m'' gz 0 gzStateSchema true vals → vals "skip" = some (.int .i64 sk) →
        kk.normal { regs := gzZeroRegsV gz nv' rv' (.int .i32 f'), stack := [], mem := m'', os := os'' }) →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
        { regs := gzZeroRegsV gz nv rv (.int .i32 f), stack := [], mem := m', os := os' } (gzZeroIterBody cfg)

theorem gzw_zero_residual {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {PI : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (hPI : ∀ m os args rv m1 os1, PI m os args rv m1 os1 → FrozenGzInitPostC0 prog gEnv m0 os0 m os args rv m1 os1)
    (Q : Prop) (hIQ : Q → ∀ m os gz rv m1 os1, PI m os [.ptr gz 0] rv m1 os1 → GzWriteRest prog.tags m1 gz)
    (cfg : AnnConfig) (contracts : ContractEnv)
    (HB : GzwZeroBodyHyp prog gEnv m0 os0 Q cfg contracts)
    (m : Mem) (os : OSState) (gw : GzWitness) (hpre : GzZeroPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0]) :
    GzZeroResidual prog gEnv m0 os0 Q PI cfg contracts (GzwZeroLI prog gEnv m0 os0) (GzZeroSkipDec prog.tags)
      m os gw.gzBid := by
  obtain ⟨sz, hsat, hsz, hpreI, Hret⟩ := gzZero_entry_facts h hPI Q hIQ hpre
  obtain ⟨gwP, hargsP, hstepP⟩ := hpre
  have hgP : gwP.gzBid = gw.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsP; exact hargsP.symm
  refine ⟨sz, hsat, hsz, hpreI, Hret, fun m1 os1 hc1 => ?_⟩
  -- the state after the optional `gz_init`
  have S1 : ∃ gwE gw1 sz1, gwE.gzBid = gw.gzBid ∧ gw1.gzBid = gw.gzBid ∧
      FrozenGzWriteStepPostCore true prog gEnv m0 os0 m os gwE m1 os1 gw1 ∧
      (∀ fld, fld ∈ (["want", "direct", "level", "strategy"] : List String) →
        readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld) ∧
      (∀ s, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some s → s > 0 →
        readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some s) ∧
      readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz1 ∧ 8 ≤ sz1 ∧
      GzWriteStepPre prog gEnv m0 os0 m os gwE ∧
      (Q → GzWriteRest prog.tags m gw.gzBid → GzWriteRest prog.tags m1 gw.gzBid) := by
    rcases hc1 with ⟨hne, rfl, rfl⟩ | ⟨h0, rv, hpo, hrv⟩
    · have hinv := hstepP.2.1
      rcases hinv with ⟨_, _, _, _, mode, fd, size, want, direct, again, past, level,
        strat, skip, err, xHave, xPos, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
        b1, b2, b3, b4, b5, _⟩
      rw [hgP, hsz] at f3; cases f3
      have hw : sz = want := by
        rcases b5 with h5 | h5
        · exact absurd h5 hne
        · exact h5
      exact ⟨gwP, gwP, sz, hgP, hgP, gzw_frozenStep_refl hstepP, fun _ _ => rfl, fun s hs _ => hs, hsz, by omega, hstepP,
        fun _ hr => hr⟩
    · have hRI : Q → GzWriteRest prog.tags m1 gw.gzBid := fun hq => hIQ hq _ _ _ _ _ _ hpo
      replace hpo := hPI _ _ _ _ _ _ hpo
      obtain ⟨⟨⟨gwa, r, gwa', hargsa, hrva, hr, hsta, hflds, _, _, hok⟩, _⟩, hcoh⟩ := hpo
      obtain ⟨gwb', hfz⟩ := hcoh gwP hargsP hstepP
      have hga : gwa.gzBid = gw.gzBid := by
        simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsa; exact hargsa.symm
      have hga' : gwa'.gzBid = gw.gzBid := hsta.2.2.2.1.trans hga
      have hr0 : r.toInt = 0 := by
        rcases hr with h1 | h1
        · exact h1
        · exact absurd (by rw [hrva]; congr 1; exact BitVec.eq_of_toInt_eq (by rw [h1]; decide)) hrv
      obtain ⟨_, sz1, hsz1, h81⟩ := hok hr0
      rw [hga'] at hsz1
      refine ⟨gwP, gwb', sz1, hgP, hfz.1.2.2.2.1.trans hgP, hfz, fun fld hf => ?_, fun s hs hp => ?_, hsz1, h81, hstepP,
        fun hq _ => hRI hq⟩
      · have hf' : fld ∈ (["want", "skip", "direct", "level", "strategy"] : List String) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
          rcases hf with h | h | h | h <;> simp [h]
        have := hflds fld hf'
        rw [hga', hga] at this; exact this
      · rw [h0] at hsz; rw [hsz] at hs; cases hs; omega
  obtain ⟨gwE, gw1, sz1, hgE, hg1, F1, hfl1, hszr1, hsz1, h81, hPE, hR1⟩ := S1
  have hsz1' := hsz1; rw [← hg1] at hsz1'
  have hmode1 := F1.1.2.2.2.2.2.2.1
  obtain ⟨ib, blk, nI, a, hinw, hin, hblk, hbsz, hni, hav, hcl⟩ :=
    gzw_inClause_of_inv F1.1.2.2.2.2.2.1 hmode1 hsz1' (by omega)
  have hsz32 : sz1 < 2 ^ 32 := readNatField?_u32_lt (gzStateLayoutOK_of_init h) rfl
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) rfl hsz1
  have hst1 := gzw_strm_structAt h F1.1.2.2.2.2.2.1
  rw [hg1] at hin hni hav hst1
  have hpre1 := gzw_pre_of_post F1.1
  -- `next_in` as a slice of `in` when `avail_in ≠ 0`
  have hslice : a ≠ 0 → ∃ o, nI = .ptr ib (Int64.ofNat o) ∧ o + a ≤ 2 * sz1 ∧
      ∀ j < a, ∃ u : UInt8, blk.bytes (o + j) = .byte u := fun ha => by
    rcases hcl with ⟨h0, _⟩ | hc
    · exact absurd h0 ha
    · exact hc
  refine ⟨a, hst1, hav, fun ha => ?_, fun ha rv m2 os2 hpo hrv => ?_, fun m2 os2 hc2 => ?_⟩
  · obtain ⟨o, hnI, hle, hby⟩ := hslice ha
    subst hnI
    have := gzw_compPre_of h hpre1 hsz1' (by omega) (by rw [hg1]; exact hin) (by rw [hg1]; exact hni)
      (by rw [hg1]; exact hav) hle (fun blk' hb' => by rw [hblk] at hb'; cases hb'; exact hby)
    rw [hg1] at this; exact this
  · -- `gz_comp` failed before the loop
    subst hrv
    obtain ⟨o, hnI, hle, hby⟩ := hslice ha
    subst hnI
    obtain ⟨gw2, hg2, hin2, hib2, F2⟩ := hpo.2 gw1 0 (by rw [hg1]; rfl) hpre1 sz1 hsz1' (by omega)
    have hg2g : gw2.gzBid = gw.gzBid := hg2.trans hg1
    have hb2 : m2.blocks ib = some blk := (hib2 ib hinw).trans hblk
    obtain ⟨nI', a', hni', hav', _, hcl', hsz2, _⟩ :=
      gzw_inClause_after_comp hpo.1.1.1 hsz1 (by omega) hni hav hle hsz32 hblk hb2 hby
    obtain ⟨_, hflc, _, herrc, hinc⟩ := gzw_compPostC_facts hpo hsz1 (by omega)
    have T := gzw_frozenStepPost_trans F1 F2
    have T' := gzw_frozen_upgrade_clause T (sz := sz1) (ib := ib) (by rw [hg2g]; exact hsz2) (by omega)
      (by rw [hg2g, hinc]; exact hin)
      (fun blk' hb' => by
        rw [hb2] at hb'; cases hb'
        exact ⟨nI', a', by rw [hg2g]; exact hni', by rw [hg2g]; exact hav', hcl'⟩)
    show GzwZeroPostCQ Q prog gEnv m0 os0 m os [.ptr gw.gzBid 0] (.int .i32 (BitVec.ofInt 32 (-1))) m2 os2
    refine ⟨?_, fun hq gz' ha hr => ?_⟩
    rotate_left
    · have e : gz' = gw.gzBid := by simp only [List.cons.injEq, Val.ptr.injEq, and_true] at ha; exact ha.symm
      subst e
      have := gzw_compPostC_rest h F1.1.2.2.2.2.2.1 hmode1 hsz1' (by omega) (by rw [hg1]; exact hpo)
        (by rw [hg1]; exact hR1 hq hr)
      rw [hg1] at this; exact this
    refine gzw_zeroPostC_mk hgE hPE ⟨⟨gwE, BitVec.ofInt 32 (-1), gw2, by rw [hgE], rfl, Or.inr (by decide), T'.1,
      fun fld hf => ?_, fun s hs hp => ?_, fun _ => ?_, fun h => absurd h (by decide)⟩, gwE, gw2, by rw [hgE], T'⟩ T'
      (fun h => absurd h gzw_val_m1_ne_0)
    · have hf' : fld ∈ (["want", "skip", "direct", "level", "strategy"] : List String) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
        rcases hf with h | h | h | h <;> simp [h]
      rw [hg2g, hgE, hflc fld hf', hfl1 fld hf]
    · rw [hgE] at hs
      have e1 := hszr1 s hs hp
      rw [hsz1] at e1; cases e1
      rw [hg2g]; exact hsz2
    · obtain ⟨err', he, hne⟩ := herrc (by decide)
      exact ⟨err', by rw [hg2g]; exact he, hne⟩
  · -- the loop entry
    have S2 : ∃ gw2 nI2, gw2.gzBid = gw.gzBid ∧ gw2.in? = some ib ∧
        FrozenGzWriteStepPostCore true prog gEnv m0 os0 m os gwE m2 os2 gw2 ∧
        readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "size" = some sz1 ∧
        readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "in" = some (.ptr ib 0) ∧
        readNatField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 ∧
        readField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "next_in" = some nI2 ∧
        (nI2 = .null ∨ ∃ o ≤ 2 * sz1, nI2 = .ptr ib (Int64.ofNat o)) ∧
        (Q → GzWriteRest prog.tags m1 gw.gzBid → GzWriteRest prog.tags m2 gw.gzBid) ∧
        (∀ fld, fld ∈ (["want", "direct", "level", "strategy"] : List String) →
          readField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld) ∧
        (∀ s, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some s → s > 0 →
          readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "size" = some s) := by
      rcases hc2 with ⟨ha0, rfl, rfl⟩ | ⟨ha, rv, hpo, hrv⟩
      · subst ha0
        refine ⟨gw1, nI, hg1, hinw, F1, hsz1, hin, hav, hni, ?_, fun _ hr => hr, hfl1, hszr1⟩
        rcases hcl with ⟨_, hc⟩ | ⟨o, hnI, hle, _⟩
        · exact hc
        · exact Or.inr ⟨o, by omega, hnI⟩
      · obtain ⟨o, hnI, hle, hby⟩ := hslice ha
        subst hnI
        obtain ⟨_, _, r, _, _, hrvr, _⟩ := hpo.1.1.1
        subst hrvr
        obtain ⟨gw2, hg2, hin2, hib2, F2⟩ := hpo.2 gw1 0 (by rw [hg1]; rfl) hpre1 sz1 hsz1' (by omega)
        have hg2g : gw2.gzBid = gw.gzBid := hg2.trans hg1
        have hb2 : m2.blocks ib = some blk := (hib2 ib hinw).trans hblk
        obtain ⟨nI', a', hni', hav', _, _, hsz2, hdr⟩ :=
          gzw_inClause_after_comp hpo.1.1.1 hsz1 (by omega) hni hav hle hsz32 hblk hb2 hby
        obtain ⟨hr, hflc, _, _, hinc⟩ := gzw_compPostC_facts hpo hsz1 (by omega)
        have hr0 : r.toInt = 0 := by
          rcases hr with h1 | h1
          · exact h1
          · exact absurd (by congr 1; exact BitVec.eq_of_toInt_eq (h1.trans (by decide))) hrv
        obtain ⟨ha', hnI'⟩ := hdr hr0
        subst ha' hnI'
        have T := gzw_frozenStepPost_trans F1 F2
        have T' := gzw_frozen_upgrade_clause T (sz := sz1) (ib := ib) (by rw [hg2g]; exact hsz2) (by omega)
          (by rw [hg2g, hinc]; exact hin)
          (fun blk' _ => ⟨_, 0, by rw [hg2g]; exact hni', by rw [hg2g]; exact hav',
            Or.inl ⟨rfl, Or.inr ⟨o + a, hle, rfl⟩⟩⟩)
        refine ⟨gw2, _, hg2g, by rw [hin2]; exact hinw, T', hsz2, by rw [hinc]; exact hin, hav', hni',
          Or.inr ⟨o + a, hle, rfl⟩, fun hq hr => ?_, fun fld hf => ?_, fun s hs hp => ?_⟩
        · have := gzw_compPostC_rest h F1.1.2.2.2.2.2.1 hmode1 hsz1' (by omega) (by rw [hg1]; exact hpo)
            (by rw [hg1]; exact hr)
          rw [hg1] at this; exact this
        · have hf' : fld ∈ (["want", "skip", "direct", "level", "strategy"] : List String) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
            rcases hf with h | h | h | h <;> simp [h]
          rw [hflc fld hf', hfl1 fld hf]
        · have e1 := hszr1 s hs hp
          rw [hsz1] at e1; cases e1; exact hsz2
    obtain ⟨gw2, nI2, hg2g, hinw2, T', hsz2, hin2, hav2, hni2, hnic2, hR2, hfE, hszE⟩ := S2
    refine ⟨⟨sz1, ib, ⟨hsz2, h81, hsz2, hin2, fun _ _ => rfl⟩,
      ⟨⟨gw2, hg2g, gzw_pre_of_post T'.1⟩, fun gwM hgM hpM => ⟨gwM, hgM, ?_, gzw_frozenStep_refl hpM⟩⟩,
      hav2, ⟨nI2, hni2, hnic2, fun hc => ?_⟩, fun h => absurd h (by decide)⟩,
      fun m' os' nv rv f hli kk hkk K => HB m os gwE gw.gzBid m2 os2 gw2 hgE hg2g T' hPE hfE hszE m' os' nv rv f hli kk hkk K,
      fun m' os' f vals hli hsv hsk => ?_⟩
    · exact (gzw_in_of_field hpM.2.1 hpM.2.2.1 (by rw [hgM]; exact hsz2) (by omega) (by rw [hgM]; exact hin2)).1
    · rcases hc with hc | hr
      · exact absurd hc (by decide)
      · have hmd := T'.1.2.2.2.2.2.2.1
        rw [hg2g] at hmd
        exact gzw_tight_of_rest hr hsz2 (by omega) hmd hin2 hni2 hav2
    · have hrf := structAt_readField?_eq_i hsv rfl (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _) hsk
      exact gzw_zero_exit hgE hg2g T' hfE hszE hli (by unfold readIntField?; rw [hrf]; rfl) hPE Q
        (fun hq hr => hR2 hq (hR1 hq hr))

/-- The loop annotation of `gz_zero`: invariant `GzwZeroLI`, measure `state->skip`. -/
noncomputable def gzwZeroCfg (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnConfig :=
  gzZeroCfg (GzwZeroLI prog gEnv m0 os0)
    (Classical.choose (gzZeroTermHyp_skip prog.tags (GzwZeroLI prog gEnv m0 os0)))

/-- **`gz_zero`** from the callee specs and one loop iteration (`GzwZeroBodyHyp`). -/
noncomputable def gzZeroSpecB {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {PI : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init (GzInitPre prog gEnv m0 os0) PI)
    (hPI : ∀ m os args rv m1 os1, PI m os args rv m1 os1 → FrozenGzInitPostC0 prog gEnv m0 os0 m os args rv m1 os1)
    (Q : Prop) (hIQ : Q → ∀ m os gz rv m1 os1, PI m os [.ptr gz 0] rv m1 os1 → GzWriteRest prog.tags m1 gz)
    (C : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0))
    (HB : GzwZeroBodyHyp prog gEnv m0 os0 Q (gzwZeroCfg prog gEnv m0 os0) (gzZeroSpecs h userExt I C).toContracts) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (GzwZeroPostCQ Q prog gEnv m0 os0) :=
  gzZeroSpecOfVCCQ h userExt Q (gzZeroSpecs h userExt I C) _
    (gzZero_vcFn_of_residual h userExt I hPI C Q (GzwZeroLI prog gEnv m0 os0) (GzZeroSkipDec prog.tags)
      (gzZeroTermHyp_skip prog.tags _) (fun m os gw hp => gzw_zero_residual h hPI Q hIQ _ _ HB m os gw hp))

end Zlib.Proof
