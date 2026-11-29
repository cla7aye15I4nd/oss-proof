import Zlib.Proof.GzreadPubGets11

/-! # `gzgets` loop body, statements 1–2: `if (state->x.have == 0 && gz_fetch(state) == -1 &&
state->x.have == 0) break; if (state->x.have == 0) { state->past = 1; break; }` (`Zlib.Proof.GzreadPubGets12`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

/-- The exits of the loop body (block continuation `kb`): a completed iteration copied more bytes, a
`break` is any loop-head state. -/
def GzrpGKb (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (S0 : SymState) (gz b : BlockId) (o : Int64)
    (bv : BitVec 32) (j : Nat) (kb : ContPost) : Prop :=
  (∀ s' j' e' n', j < j' → (e' = .null ∨ ∃ eb eo, e' = .ptr eb eo) →
    GzrpGAtP prog gEnv m0 os0 S0 s' gz b o bv j' e' n' → kb.normal s') ∧
  (∀ s' j' e' n', GzrpGAtP prog gEnv m0 os0 S0 s' gz b o bv j' e' n' → kb.onBreak s')

/-- Named: the body from statement 3 on (`n = MIN(have, left); …`), with `x.have ≠ 0`. -/
def GzrpGSegBHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) (LA : LoopAnn) : Prop :=
  ∀ (S0 : SymState) (gz b : BlockId) (o : Int64) (bv : BitVec 32) (j : Nat) (eolV nV : Val) (mm : Mem)
    (oss : OSState) (gw2 : GzWitness) (xh : Nat) (kb : ContPost),
    GzrpGI prog gEnv m0 os0 S0 gz b o bv j (gzrpGSt gz b o bv eolV nV j [] mm oss) gw2 →
    readNatField? prog.tags mm (.ptr gz 0) "gzFile_s" "have" = some xh → xh ≠ 0 →
    (strict = true → oss.readBudget.isSome = true) →
    GzrpGKb prog gEnv m0 os0 S0 gz b o bv j kb →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr kb
      (gzrpGSt gz b o bv eolV nV j [] mm oss) ((gzrpGBL LA).drop 2)

/-- Statement 2: `if (state->x.have == 0) { state->past = 1; break; }`. -/
theorem gzrp_gets_stmt2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {LA : LoopAnn}
    (HB : GzrpGSegBHyp prog gEnv m0 os0 strict contracts LA)
    (S0 : SymState) (gz b : BlockId) (o : Int64) (bv : BitVec 32) (j : Nat) (eolV nV : Val) (mm : Mem)
    (oss : OSState) (gw2 : GzWitness) (kb : ContPost)
    (G : GzrpGI prog gEnv m0 os0 S0 gz b o bv j (gzrpGSt gz b o bv eolV nV j [] mm oss) gw2)
    (hbud : strict = true → oss.readBudget.isSome = true)
    (KB : GzrpGKb prog gEnv m0 os0 S0 gz b o bv j kb) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr kb
      (gzrpGSt gz b o bv eolV nV j [] mm oss) ((gzrpGBL LA).drop 1) := by
  have HB' := HB S0 gz b o bv j
  unfold gzrpGBL gzrpGBody gzrpGLoop gzrpGetsTail at HB' ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg] at HB' ⊢
  simp only [List.drop] at HB' ⊢
  have S2 := G.2.2.2.2.2.1
  have hg2 : gw2.gzBid = gz := G.2.2.2.2.2.2.1
  obtain ⟨xh, hxh, hlt, hsx⟩ := gzrd_haveStruct h S2.2.1
  have hxh0 := hxh
  rw [hg2] at hxh hsx
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) hlt (by decide) rfl ?_
  by_cases h0 : xh = 0
  · subst h0
    refine vcBranch_int_ne_zero (by decide) ?_
    obtain ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _⟩ := S2.2.1
    rw [hg2] at hgz_blk hpath_f
    have hsat0 := gzState_to_structAt_empty h hgz_blk hpath_f
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_gzState h rfl (by decide)
      (by gz_schema_field_tac : gzStateSchema.field? "past" = some _) (by decide) ?_
    rw [vcExprR_lit_mk]
    refine gzState_vc_write hsat0
      (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "past" = some _)).1
      rfl rfl (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_i32 ⟨vst_int _, fun mC _ hsatC hmutC => ?_⟩
    try dsimp only
    have heff0 : OSLocalEffect mm mm oss oss (gzrdPastMr gz) (fun _ => False) (fun _ => False) (fun _ => False) :=
      OSLocalEffect.refl_mr mm oss _
    have heffC := OSLocalEffect.step_range_mem heff0 hmutC (Option.isSome_iff_exists.mpr hsat0.blk_some) (.head _)
      (by change 92 ≤ 0 + 92; omega) (by change 0 + 92 + 4 ≤ 96; omega)
    have hpastC : readIntField? prog.tags mC (.ptr gz 0) "gz_state" "past" = some 1 :=
      hsatC.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide)
    rw [← hg2] at heffC hpastC
    obtain ⟨F, hpos, hhave, hskE⟩ := gzrd_pastWrite_step h S2 heffC hpastC
    rw [hg2] at hpos hhave hskE
    have G3 := gzrp_GI_step [] (gzrpGSt gz b o bv eolV nV j [] mm oss).regs G F (fun rb h => ⟨rb, h, Nat.le_refl _⟩) id
      hpos hskE (fun x hx hlt => by
        have := Zlib.Proof.Gzread.gzr_inv_tight_of_bound F.1.2.2.2.2.1 (hg2 ▸ hpos ▸ hx : _) (hg2 ▸ hhave.trans hxh)
        exact this (by omega)) rfl
    rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
    dsimp only
    rw [gzrd_exitBlockR rfl rfl]
    exact KB.2 _ j eolV nV (gzrp_at_of_GI_have0 G3 rfl (hhave.trans hxh))
  · have hcmp : Sem.cmpOrd .eq (xh : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, h0]
    rw [hcmp]
    refine vcBranch_int_eq_zero rfl ?_
    exact HB' eolV nV mm oss gw2 xh kb G hxh h0 hbud KB

theorem gzrp_gets_segA {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {LA : LoopAnn} {c2 : CallContract}
    (hc2 : contracts "gz_fetch" = some c2) (hsym2 : c2.sym = "gz_fetch") (hret2 : c2.retTy = .int .i32)
    (hpt2 : c2.paramTys = gzreadTU_fn_gz_fetch.params.map (·.ty)) (hva2 : c2.variadic = false)
    (HC2 : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → GzFetchPre prog gEnv m0 os0 mS osS args →
      c2.pre mS osS args ∧ ∀ rv m'' os'', c2.post mS osS args rv m'' os'' →
        Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0 mS osS args rv m'' os'')
    (HB : GzrpGSegBHyp prog gEnv m0 os0 strict contracts LA)
    (S0 : SymState) (gz b : BlockId) (o : Int64) (bv : BitVec 32) (j : Nat) (eolV nV : Val) (mm : Mem)
    (oss : OSState) (gw2 : GzWitness) (kb : ContPost)
    (G : GzrpGI prog gEnv m0 os0 S0 gz b o bv j (gzrpGSt gz b o bv eolV nV j [] mm oss) gw2)
    (hbud : strict = true → oss.readBudget.isSome = true)
    (KB : GzrpGKb prog gEnv m0 os0 S0 gz b o bv j kb) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr kb
      (gzrpGSt gz b o bv eolV nV j [] mm oss) (gzrpGBL LA) := by
  have HB' := HB S0 gz b o bv j
  have ST2 := gzrp_gets_stmt2 (LA := LA) h HB S0 gz b o bv j
  unfold gzrpGBL gzrpGBody gzrpGLoop gzrpGetsTail at HB' ST2 ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg] at HB' ST2 ⊢
  simp only [List.drop] at HB' ST2 ⊢
  have S2 := G.2.2.2.2.2.1
  have hg2 : gw2.gzBid = gz := G.2.2.2.2.2.2.1
  obtain ⟨xh, hxh, hlt, hsx⟩ := gzrd_haveStruct h S2.2.1
  have hxh0 := hxh
  rw [hg2] at hxh hsx
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) hlt (by decide) rfl ?_
  by_cases h0 : xh = 0
  · subst h0
    refine vcBranch_int_ne_zero (by decide) ?_
    have hfp : GzFetchPre prog gEnv m0 os0 mm oss [.ptr gz 0] := ⟨gw2, by rw [hg2], S2, hxh0⟩
    rw [vcExprR_binary_mk]
    unfold vcExprR
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_fetch ?_
    simp only [CTy.unqual]; rw [hc2]
    refine ⟨hsym2, by rw [hret2]; rfl, by rw [hpt2], by rw [hva2]; rfl, ?_⟩
    rw [vcCallArgs_cons_mk]
    unfold vcExprR; try dsimp only [gzrpGRegsF, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
      ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    try dsimp only
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, List.cons_append]
    rw [hpt2, hva2, gzrd_coerceCallArgs_fetch]
    dsimp only
    refine ⟨(HC2 _ _ _ hbud hfp).1, fun rv m3 os3 hpo => ?_⟩
    obtain ⟨r', gw3, rfl, W, F⟩ := (HC2 _ _ _ hbud hfp).2 rv m3 os3 hpo gw2 (by rw [hg2]) S2
    have hg3 : gw3.gzBid = gz := F.1.2.2.1.trans hg2
    have hst3 := gzrd_stepPre_of_post F.1
    have hposE : readIntField? prog.tags m3 (.ptr gz 0) "gzFile_s" "pos" =
        readIntField? prog.tags mm (.ptr gz 0) "gzFile_s" "pos" := by
      have := W.2.1; rw [hg3, hg2] at this; exact this
    have hskE : readIntField? prog.tags m3 (.ptr gz 0) "gz_state" "skip" =
        readIntField? prog.tags mm (.ptr gz 0) "gz_state" "skip" := by
      have := W.2.2.1; rw [hg3, hg2] at this; exact this
    have G3 := gzrp_GI_step [] (gzrpGSt gz b o bv eolV nV j [] mm oss).regs G F W.2.2.2.2.2.1 W.2.2.2.2.2.2.1
      hposE hskE (fun x hx hlt => W.2.2.2.1 x (by rw [hg2]; exact hx) hlt) rfl
    have hbud3 : strict = true → os3.readBudget.isSome = true := fun hs => W.2.2.2.2.2.2.1 (hbud hs)
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    rw [hret2]
    refine vcBinary_i32_eq (a' := r') (ha := ⟨rfl⟩) ?_
    obtain ⟨xh3, hxh3, hlt3, hsx3⟩ := gzrd_haveStruct h hst3.2.1
    have hxh30 := hxh3
    rw [hg3] at hxh3 hsx3
    by_cases hr : r'.toInt = -1
    · have hr' : r' = BitVec.ofInt 32 (-1) := BitVec.eq_of_toInt_eq (by rw [hr]; decide)
      subst hr'
      refine vcBranch_int_ne_zero (by simp; decide) (vcBranch_int_ne_zero (by decide) ?_)
      rw [vcExprR_binary_mk]
      refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx3
        (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) (by decide) (fun _ hp => by cases hp)
        (by vc_field_vals_tac) ?_
      rw [vcExprR_lit_mk]
      refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) hlt3 (by decide) rfl ?_
      by_cases h3 : xh3 = 0
      · subst h3
        refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
        rw [vcStmtGen_breakStmt_mk]
        dsimp only
        exact KB.2 _ j eolV nV (gzrp_at_of_GI_have0 G3 rfl hxh3)
      · have hcmp : Sem.cmpOrd .eq (xh3 : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, h3]
        rw [hcmp]
        refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
        exact ST2 eolV nV m3 os3 gw3 kb G3 hbud3 KB
    · have hm1' : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
      refine vcBranch_int_eq_zero (by
        split
        · rename_i hc; exact absurd ((of_decide_eq_true hc).trans hm1') hr
        · rfl) (vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_))
      exact ST2 eolV nV m3 os3 gw3 kb G3 hbud3 KB
  · have hcmp : Sem.cmpOrd .eq (xh : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, h0]
    rw [hcmp]
    refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_))
    dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) hlt (by decide) rfl ?_
    rw [hcmp]
    refine vcBranch_int_eq_zero rfl ?_
    exact HB' eolV nV mm oss gw2 xh kb G hxh h0 hbud KB

end Zlib.Proof.GzreadPub
