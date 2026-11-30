import Zlib.Proof.Gzwrite.Api.Setp2

/-! # `gzsetparams` body, segments 2-4 proof (`Zlib.Proof.GzwriteApiSetp3`) -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

private theorem gzwa_i32_toInt2' {x : Int} (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem gzwa_setp_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    {contracts : ContractEnv}
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (hctr : contracts "gz_zero" = some Zc.spec.toCallContract)
    (HZr : GzwaZeroRestHyp prog gEnv m0 os0)
    (HT3 : GzwaSetpTail3Hyp prog gEnv m0 os0 contracts) :
    GzwaSetpTailHyp prog gEnv m0 os0 contracts := by
  intro m os gw lv st k hpre hinv hfresh hstrv hrest hk
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hlib := hpre.1
  dsimp only [gzwaSetpTail, gzwriteTU_fn_gzsetparams, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  obtain ⟨PQ, hE, hPQ⟩ := gzwa_modeCond_expr h (contracts := contracts) (baseEnv := prog.globalEnv)
    (R := gzwaSetpRegs gw.gzBid lv st) (stk := []) (os := os) rfl hinv
  have hinvD := hinv
  rcases hinvD with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, direct, _, _, _, _, _, _, _, _,
    _, _, _, _, f5, _⟩
  have hok_g := gzStateLayoutOK_of_init h
  have hsatD : StructAt prog.tags m gw.gzBid 0 gzStateSchema true
      (FieldVals.empty.set "direct" (.int .i32 (BitVec.ofInt 32 direct))) :=
    (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
      (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f5).2.2
  have hret0 : ∀ k' : ContPost, k'.onReturn = k.onReturn →
      vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k'
      { regs := gzwaSetpRegs gw.gzBid lv st, stack := [], mem := m, os := os }
      (.returnStmt (some (.paren (.unary .neg (.lit 2))))) := by
    intro k' hk'
    unfold vcStmtGen
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    dsimp only [SymState.exitFn, List.map]; rw [hk', hk, hfs]
    exact ⟨⟨_, rfl⟩, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk]
  refine vcExprR_mono (fun v _ s1 _ _ ⟨hv, hs1⟩ => ?_) hE; subst hv; subst hs1
  cases PQ
  · refine vcBranch_int_eq_zero rfl ?_
    gz_read h, hsatD, "direct"
    by_cases hd : BitVec.ofInt 32 direct = 0
    · have hdir0 : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "direct" = some 0 := by
        obtain ⟨hd1, hd2, _⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f5
        have := gzwa_i32_toInt2' hd1 hd2; rw [hd] at this
        rw [f5, ← this]; rfl
      refine vcBranch_int_eq_zero hd (vcBranch_int_eq_zero rfl ?_)
      obtain ⟨hmode, _⟩ := hPQ rfl
      show vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k _ _
      refine gzwa_errOk h userExt hlu_e rfl rfl hlib hinv hfresh hstrv hmode (fun m3 hlib3 F he hpr3 hR3 => ?_)
      have hinv3 := F.1.2.2.2.2.2.1
      rcases hinv3 with ⟨_, hgz3, ⟨_, _, _, hpath3⟩, _, _, _, _, _, _, _, _, level, strategy, _, _, _, _,
        _, _, _, _, _, _, _, g8, g9, _⟩
      have hsat3 : StructAt prog.tags m3 gw.gzBid 0 gzStateSchema true
          ((FieldVals.empty.set "level" (.int .i32 (BitVec.ofInt 32 level))).set
            "strategy" (.int .i32 (BitVec.ofInt 32 strategy))) :=
        ((gzState_to_structAt_empty h hgz3 hpath3).withField (by gz_schema_field_tac)
          (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl g8).2.2).withField
          (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl g9).2.2
      have hret_ok : ∀ k' : ContPost, k'.onReturn = k.onReturn →
          vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k'
            { regs := gzwaSetpRegs gw.gzBid lv st, stack := [], mem := m3, os := os }
            (.returnStmt (some (.lit 0))) := by
        intro k' hk'
        unfold vcStmtGen; rw [vcExprR_lit_mk]
        refine vcReturn_int (k := .i32) rfl ?_
        dsimp only [SymState.exitFn, List.map]; rw [hk', hk, hfs]
        exact ⟨⟨_, rfl⟩, Or.inr ⟨gw.gzBid, rfl, fun gw0 hb0 hi0 => by
          cases gzWitness_eq_of_inv hb0 hi0 hinv; exact ⟨_, F, hR3 hrest⟩⟩⟩
      have Hnext : vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
          { regs := gzwaSetpRegs gw.gzBid lv st, stack := [], mem := m3, os := os }
          (.ifStmt gzwaZeroCond (.returnStmt (some (.arrow (.var "state") "err"))) none :: gzwaSetpTail3) := by
        dsimp only [gzwaSetpTail3, gzwriteTU_fn_gzsetparams, annotateCStmt, annotateCStmtAux,
          annotateCStmtListAux, List.drop]
        exact gzwa_zeroIf h Zc hctr HZr rfl rfl F
          (fun k' hk' m4 os4 gw4 F4 hR4 _ => gzwa_setp_ret_err h hinv F4 (hR4 (hR3 hrest)) (hk'.trans hk))
          (fun m4 os4 gw4 F4 hfz _ hR4 _ => HT3 m os gw lv st k m4 os4 gw4 hinv F4 (by
            unfold readIntField? at hdir0 ⊢
            rw [hfz "direct" (by simp), hpr3 "direct" _ (by gz_schema_field_tac) (by decide)]; exact hdir0)
            (hR4 (hR3 hrest)) hk)
      rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk]
      unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
      refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
      gz_read h, hsat3, "level"
      refine vcBinary_i32_eq (a := lv) (b := BitVec.ofInt 32 level) ?_
      by_cases hlv : lv.toInt = (BitVec.ofInt 32 level).toInt
      · simp only [hlv, eq_self, decide_true, ↓reduceIte]
        refine vcBranch_int_ne_zero (by decide) ?_
        unfold vcExprR; unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
        refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
        gz_read h, hsat3, "strategy"
        refine vcBinary_i32_eq (a := st) (b := BitVec.ofInt 32 strategy) ?_
        by_cases hst : st.toInt = (BitVec.ofInt 32 strategy).toInt
        · simp only [hst, eq_self, decide_true, ↓reduceIte]
          exact vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) (hret_ok _ rfl))
        · simp only [hst, decide_false, ↓reduceIte, Bool.false_eq_true]
          exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl Hnext)
      · simp only [hlv, decide_false, ↓reduceIte, Bool.false_eq_true]
        exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl Hnext)
    · exact vcBranch_int_ne_zero hd (vcBranch_int_ne_zero (by decide) (hret0 _ rfl))
  · exact vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) (hret0 _ rfl))

end Zlib.Proof.GzwriteApi
