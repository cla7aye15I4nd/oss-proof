import Zlib.Proof.Gzwrite.Comp.EntryC

/-! # `gz_comp` against `GzCompPostC` from the narrowed main hypothesis (`Zlib.Proof.GzwriteCompMainC`)

`GzCompResidualC` is proved except for `GzwCompMainHyp`: the direct-mode block, the `deflateReset` path and the
compressed loop.  The entry, the `gz_init` failure and the `reset` early return are discharged. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

def GzwCompMainHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (cfg : AnnConfig) (contracts : ContractEnv)
    (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop) : Prop :=
  ∀ m os (gw : GzWitness) (flush : BitVec 32), GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush] →
  ∀ sz, readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz →
  ∀ m1 os1, ((sz ≠ 0 ∧ m1 = m ∧ os1 = os) ∨
      (sz = 0 ∧ ∃ rv, FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m1 os1 ∧
        rv ≠ .int .i32 (BitVec.ofInt 32 (-1)))) →
  ∀ (d rr : BitVec 32) (a : Nat),
    readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "direct" = some (.int .i32 d) →
    readField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "reset" = some (.int .i32 rr) →
    readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a →
    (d ≠ 0 → ∀ kk : ContPost,
      kk.normal = (fun s1 => vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32)
        (gzwKBlk (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0, .int .i32 flush]) 2) s1 ((gzCompBodyList cfg).drop 5)) →
      kk.onReturn = (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0, .int .i32 flush]).onReturn →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
        { regs := gzCompRegs gw.gzBid flush, stack := [], mem := m1, os := os1 } (gzCompDirBlock cfg)) ∧
    (d = 0 →
      (rr ≠ 0 → ¬ (a = 0 ∧ flush = 0) →
        DeflateResetPre prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 136] ∧
        ∀ rv m2 os2, FrozenDeflateResetPost prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 136] rv m2 os2 →
          StructAt prog.tags m2 gw.gzBid 0 gzStateSchema true FieldVals.empty ∧
          ∀ m3, MemMutRange m2 m3 gw.gzBid 104 108 →
            readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "reset" = some 0 →
            GzCompLoopResX prog gEnv m0 os0 userExt cfg contracts LI
              (gzwKBlk (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m os
                [.ptr gw.gzBid 0, .int .i32 flush]) 2) gw.gzBid flush m3 os2) ∧
      (rr = 0 → GzCompLoopResX prog gEnv m0 os0 userExt cfg contracts LI
        (gzwKBlk (fnEntryPost gzwriteTU_fn_gz_comp (GzCompPostC prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0, .int .i32 flush]) 2) gw.gzBid flush m1 os1))

/-- The state after the optional `gz_init`: a write invariant with allocated buffers, and `avail_in`. -/
theorem gzw_comp_after_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {flush : BitVec 32} {sz : Nat} {m1 : Mem} {os1 : OSState}
    (hpre : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush])
    (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz)
    (hc1 : (sz ≠ 0 ∧ m1 = m ∧ os1 = os) ∨
        (sz = 0 ∧ ∃ rv, FrozenGzInitPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m1 os1 ∧
          rv ≠ .int .i32 (BitVec.ofInt 32 (-1)))) :
    ∃ gwX a, gwX.gzBid = gw.gzBid ∧ GzStateInvBase true true false prog.tags gEnv m1 gwX ∧
      readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 ∧
      readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a := by
  obtain ⟨gwP, flP, hargsP, hpP, _, _, hcase⟩ := hpre
  have hgP : gwP.gzBid = gw.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsP; exact hargsP.1.symm
  rcases hc1 with ⟨hne, rfl, rfl⟩ | ⟨_, rv, hpo, hrv⟩
  · rcases hcase with h0 | ⟨_, _, aI, _, _, _, hav, _⟩
    · rw [hgP, hsz] at h0; cases h0; exact absurd rfl hne
    · rw [hgP] at hav
      exact ⟨gwP, aI, hgP, hpP.2.1, by rw [← hgP]; exact hpP.2.2.1, hav⟩
  · obtain ⟨⟨gwa, r, gwa', hargsa, hrva, hr, hsta, _, _, _, hok⟩, gwb, gwb', hargsb, hfz⟩ := hpo
    have hga : gwa.gzBid = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsa; exact hargsa.symm
    have hgb : gwb.gzBid = gw.gzBid := by
      simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsb; exact hargsb.symm
    have hga' : gwa'.gzBid = gw.gzBid := hsta.2.2.2.1.trans hga
    have hgb' : gwb'.gzBid = gw.gzBid := hfz.1.2.2.2.1.trans hgb
    have hr0 : r.toInt = 0 := by
      rcases hr with h1 | h1
      · exact h1
      · exact absurd (by rw [hrva]; congr 1; exact BitVec.eq_of_toInt_eq (h1.trans (by decide))) hrv
    obtain ⟨hav, _⟩ := hok hr0
    rw [hga'] at hav
    exact ⟨gwb', 0, hgb', GzStateInvBase.weaken id id (fun h => by cases h) hfz.1.2.2.2.2.2.1,
      by rw [← hgb']; exact hfz.1.2.2.2.2.2.2.1, hav⟩

theorem gzw_comp_residualC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} (cfg : AnnConfig) (contracts : ContractEnv)
    (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (HM : GzwCompMainHyp prog gEnv m0 os0 userExt cfg contracts LI)
    (m : Mem) (os : OSState) (gw : GzWitness) (flush : BitVec 32)
    (hpre : GzCompPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .int .i32 flush]) :
    GzCompResidualC prog gEnv m0 os0 userExt cfg contracts LI m os gw.gzBid flush := by
  obtain ⟨sz, hsat, hsz, hpreI, _⟩ := gzComp_entry_facts h hpre
  refine ⟨sz, hsat, hsz, hpreI, fun h0 rv m1 os1 hpo hrv => ?_, fun m1 os1 hc1 => ?_⟩
  · subst h0 hrv
    exact gzw_compPostC_of_initFail hsz hpo
  obtain ⟨gwX, a, hgX, inv, hmode, hav⟩ := gzw_comp_after_init hpre hsz hc1
  rw [← hgX] at hmode hav
  have inv0 := inv
  obtain ⟨_, _, ⟨_, _, _, hpath⟩, _, mode, fd, size, want, direct, again, past, level, strat, skip, err, xHave, xPos,
    f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, _, _, _, _, _, _, _, _, _, _, _, hmw, _⟩ := inv0
  obtain ⟨rst, hrst⟩ := hmw (by rw [hmode] at f1; cases f1; rfl)
  have hok := gzStateLayoutOK_of_init h
  have hS0 := gzState_to_structAt_empty h inv.2.1 hpath
  obtain ⟨_, _, hrd⟩ := readVal_i32_of_readIntField?_schema hok rfl
    (by gz_schema_field_tac : gzStateSchema.field? "direct" = some _) rfl f5
  obtain ⟨_, _, hrr⟩ := readVal_i32_of_readIntField?_schema hok rfl
    (by gz_schema_field_tac : gzStateSchema.field? "reset" = some _) rfl hrst
  have hS := (hS0.withField (by gz_schema_field_tac : gzStateSchema.field? "direct" = some _) hrd).withField
    (by gz_schema_field_tac : gzStateSchema.field? "reset" = some _) hrr
  have hfd := structAt_readField?_eq_i hS rfl (by gz_schema_field_tac : gzStateSchema.field? "direct" = some _)
    (by simp only [FieldVals.set]; exact rfl)
  have hfr := structAt_readField?_eq_i hS rfl (by gz_schema_field_tac : gzStateSchema.field? "reset" = some _)
    (by simp only [FieldVals.set]; exact rfl)
  rw [hgX] at hS hfd hfr hav
  have hst := gzw_strm_structAt h inv
  rw [hgX] at hst
  obtain ⟨HD, HC⟩ := HM m os gw flush hpre sz hsz m1 os1 hc1 _ _ a hfd hfr hav
  refine ⟨_, _, _, a, hS, by simp only [FieldVals.set]; exact rfl, by simp only [FieldVals.set]; exact rfl,
    fun hd kk hn hr => HD hd kk hn hr, fun hd0 => ⟨hst, hav, fun _ ha0 hf0 => ?_, (HC hd0).1, (HC hd0).2⟩⟩
  subst ha0
  exact gzw_compPostC_early hpre hsz hc1 hav

/-- **`gz_comp`** against `GzCompPostC`, from the termination hypothesis and the narrowed main hypothesis. -/
noncomputable def gzCompSpecM {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {PI : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (I : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_init
      (GzInitPre prog gEnv m0 os0) PI)
    (hI : ∀ m os args rv m1 os1, PI m os args rv m1 os1 → FrozenGzInitPost prog gEnv m0 os0 m os args rv m1 os1)
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflate
      (DeflatePre prog gEnv m0 os0) (GzwDeflPostX prog gEnv m0 os0))
    (R : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateReset
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0))
    (A0 A2 : LoopAnn) (LI : BlockId → BitVec 32 → Mem → OSState → Mem → OSState → Prop)
    (HT : GzCompTermHyp prog gEnv m0 os0 LI)
    (HM : GzwCompMainHyp prog gEnv m0 os0 userExt (gzCompCfg A0 A2 LI (Classical.choose HT))
      (gzCompSpecs h userExt I D R).toContracts LI) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzCompPostC prog gEnv m0 os0) :=
  gzCompSpecWC h userExt I hI D R A0 A2 LI HT (fun m os gw flush hp => gzw_comp_residualC h _ _ LI HM m os gw flush hp)

end Zlib.Proof
