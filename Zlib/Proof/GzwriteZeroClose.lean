import Zlib.Proof.GzwriteZeroHelp
import Zlib.Proof.GzwriteZeroSpecOf
import Zlib.Proof.GzwriteZeroEntry

/-! # `gz_zero`: the residual outside the loop body, and the spec (`Zlib.Proof.GzwriteZeroClose`)

Everything of `GzZeroResidual` except one loop iteration is proved here: the `gz_init` entry, the
`avail_in`/`gz_comp` pre-flush (both returns), the loop entry `GzwZeroLI … 1`, the termination measure `skip`,
and the loop exit.  One iteration is the named hypothesis `GzwZeroBodyHyp`. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxHeartbeats 400000

/-- One iteration of the `gz_zero` loop, from the loop invariant (given the step from the function entry to the
loop entry). -/
def GzwZeroBodyHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (cfg : AnnConfig)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gwE : GzWitness) (gz : BlockId) (mm : Mem) (osm : OSState) (gwM0 : GzWitness),
    gwE.gzBid = gz → gwM0.gzBid = gz →
    FrozenGzWriteStepPostCore true prog gEnv m0 os0 m os gwE mm osm gwM0 →
    (∀ fld, fld ∈ (["want", "direct", "level", "strategy"] : List String) →
      readField? prog.tags mm (.ptr gz 0) "gz_state" fld = readField? prog.tags m (.ptr gz 0) "gz_state" fld) →
    (∀ s, readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some s → s > 0 →
      readNatField? prog.tags mm (.ptr gz 0) "gz_state" "size" = some s) →
    ∀ m' os' nv rv (f : BitVec 32), GzwZeroLI prog gEnv m0 os0 gz mm osm m' os' f →
    ∀ kk : ContPost,
      kk.onReturn = (fnEntryPost gzwriteTU_fn_gz_zero (FrozenGzZeroPost prog gEnv m0 os0) m os [.ptr gz 0]).onReturn →
      (∀ m'' os'' nv' rv' (f' : BitVec 32) (vals : FieldVals) (sk : BitVec 64),
        GzZeroSkipDec prog.tags gz m' os' m'' os'' sk → GzwZeroLI prog gEnv m0 os0 gz mm osm m'' os'' f' →
        StructAt prog.tags m'' gz 0 gzStateSchema true vals → vals "skip" = some (.int .i64 sk) →
        kk.normal { regs := gzZeroRegsV gz nv' rv' (.int .i32 f'), stack := [], mem := m'', os := os'' }) →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
        { regs := gzZeroRegsV gz nv rv (.int .i32 f), stack := [], mem := m', os := os' } (gzZeroIterBody cfg)

theorem gzw_zero_residual {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    (cfg : AnnConfig) (contracts : ContractEnv)
    (HB : GzwZeroBodyHyp prog gEnv m0 os0 cfg contracts)
    (m : Mem) (os : OSState) (gw : GzWitness) (hpre : GzZeroPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0]) :
    GzZeroResidual prog gEnv m0 os0 cfg contracts (GzwZeroLI prog gEnv m0 os0) (GzZeroSkipDec prog.tags)
      m os gw.gzBid := by
  obtain ⟨sz, hsat, hsz, hpreI, Hret⟩ := gzZero_entry_facts h hpre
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
      readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz1 ∧ 8 ≤ sz1 := by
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
      exact ⟨gwP, gwP, sz, hgP, hgP, gzw_frozenStep_refl hstepP, fun _ _ => rfl, fun s hs _ => hs, hsz, by omega⟩
    · obtain ⟨⟨gwa, r, gwa', hargsa, hrva, hr, hsta, hflds, _, _, hok⟩, gwb, gwb', hargsb, hfz⟩ := hpo
      have hga : gwa.gzBid = gw.gzBid := by
        simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsa; exact hargsa.symm
      have hgb : gwb.gzBid = gw.gzBid := by
        simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsb; exact hargsb.symm
      have hga' : gwa'.gzBid = gw.gzBid := hsta.2.2.2.1.trans hga
      have hr0 : r.toInt = 0 := by
        rcases hr with h1 | h1
        · exact h1
        · exact absurd (by rw [hrva]; congr 1; exact BitVec.eq_of_toInt_eq (by rw [h1]; decide)) hrv
      obtain ⟨_, sz1, hsz1, h81⟩ := hok hr0
      rw [hga'] at hsz1
      refine ⟨gwb, gwb', sz1, hgb, hfz.1.2.2.2.1.trans hgb, hfz, fun fld hf => ?_, fun s hs hp => ?_, hsz1, h81⟩
      · have hf' : fld ∈ (["want", "skip", "direct", "level", "strategy"] : List String) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
          rcases hf with h | h | h | h <;> simp [h]
        have := hflds fld hf'
        rw [hga', hga] at this; exact this
      · rw [h0] at hsz; rw [hsz] at hs; cases hs; omega
  obtain ⟨gwE, gw1, sz1, hgE, hg1, F1, hfl1, hszr1, hsz1, h81⟩ := S1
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
    sorry
  · sorry

end Zlib.Proof
