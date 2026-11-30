import Zlib.Proof.Gzwrite.Api.Flush2

/-! # `gz_error(state, Z_OK, NULL);` as a reusable segment (`Zlib.Proof.GzwriteApiErrOk`)

For any registers holding `state` (and not shadowing `gz_error`) and any continuation statements: the call is the
coherent write step `gzwa_frozenStep_clearMsg` to `{gw with msg? := none}` with `err = 0`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzwaErrOkStmt : AnnStmt :=
  .expr ((CExpr.var "gz_error").call [CExpr.var "state", CExpr.lit 0, CExpr.lit 0])

theorem gzwa_errOk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {contracts : ContractEnv}
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    {retTy : CTy} {k : ContPost} {R : RegEnv} {stk : Env} {r1 : AnnStmt} {rest : List AnnStmt} {m : Mem} {os : OSState} {gw : GzWitness}
    (hR : R.lookup "state" = some (.ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)))
    (hRe : R.lookup "gz_error" = none)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hinv0 : GzStateInv prog.tags gEnv m gw)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList) (hstrv : OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList))
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153)
    (K : ∀ m3, LibGlobalsOk prog gEnv m0 os0 m3 os →
      FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m3 os { gw with msg? := none } →
      readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "err" = some 0 →
      (∀ fld fd, gzStateSchema.field? fld = some fd → (136 ≤ fd.off ∨ fd.off + fd.sz ≤ 120) →
        readField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" fld = readField? prog.tags m (.ptr gw.gzBid 0) "gz_state" fld) →
      (GzwaRest prog.tags m gw.gzBid → GzwaRest prog.tags m3 gw.gzBid) →
      vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
        { regs := R, stack := stk, mem := m3, os := os } (r1 :: rest))
    (hSe : List.lookup "gz_error" stk = none := by rfl) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv retTy k
      { regs := R, stack := stk, mem := m, os := os } (gzwaErrOkStmt :: r1 :: rest) := by
  have hgz_inv := hinv0
  rcases hgz_inv with ⟨hnd, hgz_blk, ⟨plen, ⟨pblk, hpb_m, hpk_m, hpp_m, _, _⟩, hplen_m, hpath_f⟩, hmsg_m,
    mode, _, size, want, _, _, past, _, _, skip, err, xHave, xPos, f1, _, f3, f4, _, _, f7, _, _, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, _, hsz0, hread0, hwrite0⟩
  have hm31 : mode = 31153 := Option.some.inj (f1.symm.trans hmode)
  have hgz_ne_err : gw.gzBid ≠ os.errnoBlk := by
    rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
  have hpath_ne_gz : gw.pathBid ≠ gw.gzBid := fun heq => by
    dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq])
  have hmb_ne : ∀ mb, gw.msg? = some mb → mb ≠ gw.gzBid ∧ mb ≠ gw.pathBid := fun mb hmb => by
    dsimp only [GzWitness.ownedList] at hnd; rw [hmb] at hnd; simp only [Option.toList_some, List.cons_append] at hnd
    have ⟨h1, h2⟩ := List.nodup_cons.mp hnd; have ⟨h3, _⟩ := List.nodup_cons.mp h2
    exact ⟨fun he => h1 (by simp [he]), fun he => h3 (by simp [he])⟩
  rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprR; unfold vcExprR
  simp only [hRe, hSe]
  dsimp only [List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_error ?_; (try dsimp only [CTy.unqual]); rw [hlu_e]
  refine ⟨(gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq.symm,
    by rw [(gz_errorCoreSpec h userExt).paramTys_eq], (gz_errorCoreSpec h userExt).variadic_eq.symm, ?_⟩
  (try dsimp only); rw [vcCallArgs_cons_mk, vcExprR_var_mk, hR, vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
  change match Sem.coerceCallArgs m (gz_errorCoreSpec h userExt).spec.paramTys (gz_errorCoreSpec h userExt).spec.variadic
      [(.ptr gw.gzBid 0, .ptr gzStateAnonTy), (.int .i32 0, .int .i32), (.int .i32 0, .int .i32)] with
    | some coerced => _ | none => False
  rw [coerceCallArgs_gz_error_ok_null h userExt gw.gzBid, (gz_errorCoreSpec h userExt).pre_eq,
    (gz_errorCoreSpec h userExt).post_eq]
  refine ⟨⟨hlib, .ptr gw.gzBid 0, 0, .null, gw.gzBid, gw.pathBid, gw.msg?, rfl, rfl, hgz_blk,
    fun b hb => hfresh b (by
      simp only [List.mem_cons, List.mem_append, GzWitness.ownedList] at hb ⊢
      rcases hb with rfl | rfl | hm
      · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hm))))),
    hpath_f, ⟨pblk, hpb_m, hpk_m, hpp_m, plen, hplen_m⟩, ⟨err, f11, ?_⟩, hpath_ne_gz, hmb_ne, Or.inl rfl,
    fun _ hc => by cases hc⟩, ?_⟩
  · cases hmg : gw.msg? with
    | none => rw [hmg] at hmsg_m; exact Or.inl hmsg_m
    | some mb =>
      rw [hmg] at hmsg_m; obtain ⟨ml, ⟨mblk, hmb, hmk, hmp, _, _⟩, hml, hmf⟩ := hmsg_m
      exact ⟨b2.1 (by simp [hmg]), hmf, mblk, hmb, hmk, hmp, ml, hml⟩
  · rintro _ m3 os3 ⟨rfl, hos3, _, _, _, gbe, _, mbe?, mbe'?, hargs_e, hst_e, _, heff_e, hnull_e, hmn_e, hfr_e, _, herr_e⟩
    subst os3; injection hargs_e with h1 hr1; subst h1; injection hst_e with hgb; subst hgb
    injection hr1 with h2 hr2; cases h2; injection hr2 with h3 _; subst h3
    obtain ⟨hmbe'_none, _⟩ := hnull_e rfl; subst hmbe'_none
    have hmbe_eq : mbe? = gw.msg? := by
      cases hme : mbe? with
      | none =>
        cases hmg : gw.msg? with
        | none => rfl
        | some mb0 =>
          exfalso; rw [hmg] at hmsg_m
          exact (hmn_e hme).elim (fun hn => by rw [hmsg_m.choose_spec.2.2] at hn; cases hn)
            (fun hm4 => by rw [f11] at hm4; cases hm4; exact b2.1 (by simp [hmg]) rfl)
      | some mb =>
        obtain ⟨hmf2, _, _⟩ := hfr_e mb hme
        cases hmg : gw.msg? with
        | none => exfalso; rw [hmg] at hmsg_m; rw [hmsg_m] at hmf2; cases hmf2
        | some mb0 => rw [hmg] at hmsg_m; rw [hmsg_m.choose_spec.2.2] at hmf2; cases hmf2; rfl
    subst hmbe_eq
    have heff3 : OSLocalEffect m m3 os os [(gw.gzBid, 120, 136)] (fun _ => False) (fun _ => False)
        (fun b => gw.msg? = some b) :=
      heff_e.mono (fun _ _ hc => hc) (fun _ hc => hc) (fun _ hc => hc) (fun _ hc => by cases hc)
    obtain ⟨e3, he3, _, _, hne3, hmsg3⟩ := herr_e; have he3_0 : e3 = 0 := hne3 rfl; subst he3_0
    have hgz_not_msg : ¬ (gw.msg? = some gw.gzBid) := fun hm => (hmb_ne gw.gzBid hm).1 rfl
    have hpr_e := fun (fld : String) (fd : FieldDesc) (hf : gzStateSchema.field? fld = some fd)
        (hd : 136 ≤ fd.off ∨ fd.off + fd.sz ≤ 120) =>
      readField?_gz_of_osLocalEffect h heff3 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl) hf
        (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact hd)
    have hmode3 : readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 := by
      unfold readIntField?; rw [hpr_e "mode" _ (by gz_schema_field_tac) (by decide)]; exact hmode
    have hdisj : ∀ r ∈ [(gw.gzBid, 120, 136)], (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 88 ≤ r.2.1) ∧
        (r.2.2 ≤ 96 ∨ 112 ≤ r.2.1) ∧ (r.2.2 ≤ 136 ∨ 144 ≤ r.2.1) ∧ (r.2.2 ≤ 148 ∨ 248 ≤ r.2.1) := by
      intro r hr; simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide
    have hgz_inv3 : GzStateInv prog.tags gEnv m3 { gw with msg? := none } := by
      refine gzStateInv_of_gz_mut (clearMsg := true) (wantN := want) (past' := past) (skip' := skip) (err' := 0)
        (xHaveN := xHave) (xPos' := xPos)
        h hlib hinv0 hfresh (heff3.congr_freed fun _ => by simp) rfl
        (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rfl) hdisj
        (by unfold readNatField?; rw [hpr_e "want" _ (by gz_schema_field_tac) (by decide)]; exact f4)
        (by unfold readIntField?; rw [hpr_e "past" _ (by gz_schema_field_tac) (by decide)]; exact f7)
        (by unfold readIntField?; rw [hpr_e "skip" _ (by gz_schema_field_tac) (by decide)]; exact f10)
        he3
        (by unfold readNatField?; rw [readField?_eq_of_osLocalEffect_ranges heff3 hgz_blk.choose_spec.1 hgz_ne_err
              hgz_not_msg (fun _ => rfl) (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_have) (by decide)
              (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; rw [sizeofTy_int]; dsimp only; decide)]
            exact f12)
        (by unfold readIntField?; rw [readField?_eq_of_osLocalEffect_ranges heff3 hgz_blk.choose_spec.1 hgz_ne_err
              hgz_not_msg (fun _ => rfl) (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_pos) (by decide)
              (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; rw [sizeofTy_typedef, sizeofTy_int]; dsimp only; decide)]
            exact f13)
        (fun hm => by rw [hmode] at hm; cases hm)
        hmsg3 b3 b4 (fun sz0 hs0 => by rw [f3] at hs0; cases hs0; exact b5) ⟨b6, b7, b8, b9, fun _ => b10 hm31⟩
        (fun hs0 => by
          rw [f3] at hs0; cases hs0
          exact ⟨(hsz0 rfl).2.2.2.1, by
            unfold readNatField?
            rw [readField?_strm_of_osLocalEffect h heff3 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl)
              (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
              (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide)]
            exact (hsz0 rfl).2.2.2.2.2.1⟩)
        (fun _ _ _ hmr0 => by rw [hmode] at hmr0; cases hmr0)
        (fun sz0 hs0 hpos hmw0 => by
          rw [f3] at hs0; cases hs0
          exact ⟨(hwrite0 ⟨hpos, hm31⟩).2.1, fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide,
            fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide⟩)
    have hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os :=
      OSLocalEffect.to_libGlobalsOk hlib heff3 (fun b hm0b _ => ⟨fun ht => by
          obtain ⟨r, hr, hrx⟩ := ht; simp only [List.mem_singleton] at hr; subst hr
          have hn0 := (hfresh gw.gzBid (by simp [GzWitness.ownedList])).1
          rw [← hrx] at hm0b; cases hm0 : m0.blocks gw.gzBid <;> simp [hm0] at hm0b hn0,
        id, fun hf => by
          have hn0 := (hfresh b (by simp [GzWitness.ownedList, hf])).1
          cases hm0 : m0.blocks b <;> simp [hm0] at hm0b hn0, fun _ => rfl⟩) (fun _ => rfl)
    exact K m3 hlib3 (Zlib.Proof.GzwriteApi.gzwa_frozenStep_clearMsg ⟨hlib, hinv0, hmode, hfresh, hstrv,
      gzStrmMsgSafe_of_write hmode⟩ heff3
      (fun b ⟨r, hr, hrx⟩ => by
        simp only [List.mem_singleton] at hr; subst hr; rw [← hrx]; simp [GzWitness.ownedList])
      hgz_inv3 hmode3 (gzStrmMsgSafe_of_write hmode3)) he3 hpr_e (GzwaRest.of_fields
      (fun fld hfld => by
        rcases hfld with rfl | rfl | rfl
        · exact hpr_e "size" _ (by gz_schema_field_tac) (by decide)
        · exact hpr_e "mode" _ (by gz_schema_field_tac) (by decide)
        · exact hpr_e "in" _ (by gz_schema_field_tac) (by decide))
      (fun fld hfld => by
        rcases hfld with rfl | rfl
        · exact readField?_strm_of_osLocalEffect h heff3 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl)
            (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
            (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide)
        · exact readField?_strm_of_osLocalEffect h heff3 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl)
            (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
            (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide)))

end Zlib.Proof.GzwriteApi
