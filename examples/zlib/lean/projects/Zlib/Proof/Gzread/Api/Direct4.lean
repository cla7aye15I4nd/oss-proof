import Zlib.Proof.Gzread.Api.Direct3

/-! # `gzdirect`: the body VC (`Zlib.Proof.GzreadApiDirect4`) -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

/-- The fields `gzdirect` reads, from a handle invariant. -/
theorem gzra_direct_fields {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw) :
    HeapRwBlock m gw.gzBid 248 8 ∧ readField? tags m (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) ∧
    (∃ mode, readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some mode ∧
      (mode = 7247 → ∃ how, readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "how" = some how)) ∧
    (∃ xHave, readNatField? tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some xHave) ∧
    (∃ d, readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "direct" = some d) := by
  obtain ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, _, _, direct, _, _, _, _, _, _, xHave, _,
    f1, _, _, _, f5, _, _, _, _, _, _, f12, _, _, _, _, _, _, _, _, _, _, _, hmr, _⟩ := hinv
  exact ⟨hgz_blk, hpath_f, ⟨mode, f1, fun hm => let ⟨_, how, _, _, _, hh, _⟩ := hmr hm; ⟨how, hh⟩⟩, ⟨xHave, f12⟩,
    ⟨direct, f5⟩⟩

theorem gzra_gzdirect_body {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cL cS : CallContract}
    (hcL : contracts "gz_look" = some cL) (hsymL : cL.sym = "gz_look") (hretL : cL.retTy = .int .i32)
    (hptL : cL.paramTys = gzreadTU_fn_gz_look.params.map (·.ty)) (hvaL : cL.variadic = false)
    (HL : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzLookPre prog gEnv m0 os0 m1 os1 args →
      cL.pre m1 os1 args ∧ ∀ rv m2 os2, cL.post m1 os1 args rv m2 os2 →
        Zlib.Proof.FrozenGzLookPostCoh prog gEnv m0 os0 m1 os1 args rv m2 os2)
    (hcS : contracts "gz_skip_have" = some cS) (hsymS : cS.sym = "gz_skip_have") (hretS : cS.retTy = .void)
    (hptS : cS.paramTys = gzreadTU_fn_gz_skip_have.params.map (·.ty)) (hvaS : cS.variadic = false)
    (HS : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzSkipHavePre prog gEnv m0 os0 m1 os1 args →
      cS.pre m1 os1 args ∧ ∀ rv m2 os2, cS.post m1 os1 args rv m2 os2 →
        GzrdSkipHavePostV prog gEnv m0 os0 m1 os1 args rv m2 os2)
    {m : Mem} {os : OSState} {file : Val} (hpre : GzraPre prog gEnv m0 os0 m os [file])
    (hbud : strict = true → os.readBudget.isSome = true) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv gzreadTU_fn_gzdirect.retTy
      (fnEntryPost gzreadTU_fn_gzdirect (GzraPostR gzraRetI32 prog gEnv m0 os0) m os [file])
      (fnEntryState gzreadTU_fn_gzdirect m os [file]) (annotateCStmt {} gzreadTU_fn_gzdirect.body) := by
  obtain ⟨hlib, f, rest, hargs, hcase⟩ := hpre
  simp only [List.cons.injEq] at hargs
  obtain ⟨rfl, rfl⟩ := hargs
  have hne : file ≠ .undef := by
    rcases hcase with rfl | ⟨_, rfl, _⟩ <;> exact fun h => Val.noConfusion h
  dsimp only [gzreadTU_fn_gzdirect, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
  simp only [List.zip, List.zipWith, List.take, List.reverse, List.reverseAux, List.map, List.length]
  rw [vcStmtGen_block_cons_mk]
  simp only [List.contains, List.elem, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_binary_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
    decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
    vcVarCont_some, isScalarPlaceTy_typedef, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨hne, ?_⟩
  rw [vcExprR_lit_mk]
  rcases hcase with rfl | ⟨gw, rfl, hinv, hfresh, hsv, hsafe⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_)
    rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_i32 ?_
    simp only [SymState.exitFn_of_stack_nil]
    exact ⟨⟨⟨_, rfl⟩, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩, fun _ _ h => h⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    gz_assign_state
    obtain ⟨hblk, hpath, ⟨mode, hmode, hhow⟩, ⟨xHave, hhv⟩, ⟨d, hd⟩⟩ := gzra_direct_fields hinv
    rw [vcStmtListGen_cons_mk]
    refine gzra_direct_if h hblk hpath hmode hhv hhow (fun hm hh hx => ?_) (fun _ => ?_)
    · subst hm
      have hst : GzReadStepPre prog gEnv m0 os0 m os gw :=
        ⟨hlib, GzStateInvBase.weaken (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hinv, hmode, hfresh, hsv, hsafe⟩
      have hlp : GzLookPre prog gEnv m0 os0 m os [.ptr gw.gzBid 0] := ⟨gw, rfl, hst, hh, by rw [hhv, hx]⟩
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
      refine gzra_look_stmt h hcL hsymL hretL hptL hvaL (HL _ _ _ hbud hlp).1 (fun rv m2 os2 hpo => ?_)
      obtain ⟨r, gw2, _, W⟩ := (HL _ _ _ hbud hlp).2 rv m2 os2 hpo gw rfl hst
      obtain ⟨_, a2, _, _, _, _, a7, a8, a9, _⟩ := W
      have hgz2 : gw2.gzBid = gw.gzBid := a9.1.2.2.1
      have hst2 := gzrd_stepPre_of_post a9.1
      have hbud2 : strict = true → os2.readBudget.isSome = true := fun hs => a8 (hbud hs)
      have hsp : GzSkipHavePre prog gEnv m0 os0 m2 os2 [.ptr gw.gzBid 0] := ⟨gw2, by rw [hgz2], hst2⟩
      dsimp only
      rw [vcStmtListGen_singleton_mk]
      refine gzra_skipHave_stmt h hcS hsymS hretS hptS hvaS (HS _ _ _ hbud2 hsp).1 (fun rv3 m3 os3 hpo3 => ?_)
      have V := (HS _ _ _ hbud2 hsp).2 rv3 m3 os3 hpo3
      obtain ⟨_, hos3, hinvT3, _, F3⟩ := V.2 gw2 (by rw [hgz2]) hst2
      subst hos3
      obtain ⟨hblk3, hpath3, _, _, ⟨d3, hd3⟩⟩ := gzra_direct_fields F3.1.2.2.2.2.1
      rw [hgz2] at hblk3 hpath3 hd3
      show vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) _
        (({ regs := gzraDirRegs gw.gzBid, stack := [], mem := m3, os := os3 } : SymState).exitBlock 2 0) _
      rw [show (({ regs := gzraDirRegs gw.gzBid, stack := [], mem := m3, os := os3 } : SymState).exitBlock 2 0) =
        { regs := gzraDirRegs gw.gzBid, stack := [], mem := m3, os := os3 } by simp [SymState.exitBlock]]
      rw [vcStmtListGen_singleton_mk]
      refine gzra_direct_ret h hblk3 (pv := .ptr gw2.pathBid 0) hpath3 hd3 (fun r3 => ?_)
      refine ⟨⟨⟨r3, rfl⟩, a7, a8, Or.inr ⟨gw.gzBid, rfl, hmode, fun gwX hgX hiX hsX => ?_⟩⟩, fun gb hg _ => ?_⟩
      · have e := GzStateInvBase.gzr_witness_unique hst.2.1 hsX.2.1 hgX.symm hst.2.2.1
        subst e
        exact ⟨gw2, frozenGzReadStepPost_trans (gzrd_own_isSome hst) a9 F3, hinvT3 (a2 hiX)⟩
      · simp only [List.getElem?_cons_zero, Option.some.injEq, Val.ptr.injEq, and_true] at hg
        subst hg
        intro s x hs hx hne
        rcases (V.1.2 _ rfl).2 x s hx hs with h0 | h0
        · exact h0
        · exact absurd h0 hne
    · dsimp only
      rw [vcStmtListGen_singleton_mk]
      exact gzra_direct_ret h hblk hpath hd (fun r => ⟨⟨⟨r, rfl⟩, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id,
        Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩, fun _ _ h => h⟩)

end Zlib.Proof.GzreadApi
