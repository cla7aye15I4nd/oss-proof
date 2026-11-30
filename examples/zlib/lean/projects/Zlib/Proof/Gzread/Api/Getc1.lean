import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc7
import Zlib.Proof.Gzread.Api.InvW

/-! # The common prefix of `gzread`, `gzfread`, `gzgetc` (`Zlib.Proof.GzreadApiGetc1`)

`state = (gz_statep)file;` with any stack, and the three statements
`if (state->mode != GZ_READ) return R;`
`if (state->err != Z_OK && state->err != Z_BUF_ERROR && !state->again && state->x.have == 0) return R;`
`if (state->again) gz_error(state, Z_OK, NULL);`
for any registers holding `state` (`gzra_prefix`). -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzreadPub
set_option maxRecDepth 200000

theorem gzra_assign_state {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {gb : BlockId}
    {hd : AnnStmt} {tl : List AnnStmt}
    (hf : r.lookup "file" = some (.ptr gb 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s"))))
    (hs : r.lookup "state" = some (.undef, .typedef "gz_statep" (.ptr gzStateAnonTy)))
    (hk : vcStmtListGen strict prog cfg contracts baseEnv retTy k
      { regs := r.set "state" (.ptr gb 0) (.typedef "gz_statep" (.ptr gzStateAnonTy)), stack := stk, mem := m, os := os }
      (hd :: tl)) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k
      { regs := r, stack := stk, mem := m, os := os }
      (.expr (.assign .eq (.var "state") (.cast (.typedef "gz_statep" (.ptr gzStateAnonTy)) (.var "file"))) :: hd :: tl) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, hs, vcDiscardAssignVarCont_some]
  rw [vcExprR_cast_mk, vcExprR_var_mk, hf, vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, vcCast_ptr_ptr ⟨List.not_mem_nil, rfl, ?_⟩⟩
  rw [hs, vcDiscardAssignStepCont_some]
  exact ⟨rfl, vcCast_ptr_ptr ⟨vst_ptr _ _, fun o ho => by subst ho; exact hk⟩⟩

abbrev gzraModeCond : CExpr :=
  CExpr.binary BinOp.ne ((CExpr.var "state").arrow "mode") (CExpr.lit (Int.ofNat 7247))

theorem gzra_if_mode {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {retTy : CTy} {K : ContPost} {r : RegEnv} {stk : Env}
    {m : Mem} {os : OSState} {gz : BlockId} {pv : Val} {mode : Int} {thn : AnnStmt}
    (hr : r.lookup "state" = some (.ptr gz 0, gzrdStTy))
    (hblk : HeapRwBlock m gz 248 8) (hpath : readField? prog.tags m (.ptr gz 0) "gz_state" "path" = some pv)
    (hmode : readIntField? prog.tags m (.ptr gz 0) "gz_state" "mode" = some mode)
    (HT : mode ≠ 7247 → vcStmtGen strict prog zlibPointerConfig contracts gEnv retTy K
        { regs := r, stack := stk, mem := m, os := os } thn)
    (HF : mode = 7247 → K.normal { regs := r, stack := stk, mem := m, os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv retTy K
      { regs := r, stack := stk, mem := m, os := os } (.ifStmt gzraModeCond thn none) := by
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨hm1, hm2, hmrv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hmode
  have hsat := (gzState_to_structAt_empty h hblk hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "mode" = some _) hmrv
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h hr (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "mode" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_i32_ne ?_
  rw [gzra_toInt32 hm1 hm2]
  have e7 : (BitVec.ofInt 32 (Int.ofNat 7247)).toInt = 7247 := by decide
  rw [e7]
  refine gzra_vcBranch_ite (fun hc => ?_) (fun hc => ?_)
  · exact HT (of_decide_eq_true hc)
  · exact HF (Classical.byContradiction fun hne => hc (decide_eq_true hne))

abbrev gzraErrCond : CExpr :=
  (((CExpr.binary BinOp.ne ((CExpr.var "state").arrow "err") (CExpr.lit 0)).logAnd
          (CExpr.binary BinOp.ne ((CExpr.var "state").arrow "err")
            (CExpr.unary UnOp.neg (CExpr.lit 5)).paren)).logAnd
      (CExpr.unary UnOp.logNot ((CExpr.var "state").arrow "again"))).logAnd
    (CExpr.binary BinOp.eq (((CExpr.var "state").arrow "x").member "have") (CExpr.lit 0))

theorem gzra_if_err {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {retTy : CTy} {K : ContPost} {r : RegEnv} {stk : Env}
    {m : Mem} {os : OSState} {gz : BlockId} {pv : Val} {err ag : Int} {xHave : Nat} {thn : AnnStmt}
    (hr : r.lookup "state" = some (.ptr gz 0, gzrdStTy))
    (hblk : HeapRwBlock m gz 248 8) (hpath : readField? prog.tags m (.ptr gz 0) "gz_state" "path" = some pv)
    (herr : readIntField? prog.tags m (.ptr gz 0) "gz_state" "err" = some err)
    (hag : readIntField? prog.tags m (.ptr gz 0) "gz_state" "again" = some ag)
    (hhv : readNatField? prog.tags m (.ptr gz 0) "gzFile_s" "have" = some xHave)
    (HT : err ≠ 0 → err ≠ -5 → ag = 0 → xHave = 0 →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv retTy K
        { regs := r, stack := stk, mem := m, os := os } thn)
    (HF : ¬ (err ≠ 0 ∧ err ≠ -5 ∧ ag = 0 ∧ xHave = 0) →
      K.normal { regs := r, stack := stk, mem := m, os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv retTy K
      { regs := r, stack := stk, mem := m, os := os } (.ifStmt gzraErrCond thn none) := by
  have hok_g := gzStateLayoutOK_of_init h
  have hok_x := gzFileLayoutOK_of_init h
  have hsat0 := gzState_to_structAt_empty h hblk hpath
  obtain ⟨he1, he2, herv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl herr
  obtain ⟨ha1, ha2, harv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hag
  have hsat := (hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) herv).withField
    (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) harv
  have hxlt : xHave < 2 ^ 32 := readNatField?_u32_lt hok_x rfl (by gz_schema_field_tac) rfl hhv
  have hsx := (by simpa using gzState_x_member hsat0 hok_x :
      StructAt prog.tags m gz 0 gzFileSchema true FieldVals.empty).withField
    (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl hhv).2
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_logAnd_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h hr (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_i32_ne ?_
  rw [gzra_toInt32 he1 he2]
  have h0 : (BitVec.ofInt 32 0).toInt = 0 := by decide
  have h5 : (BitVec.ofInt 32 (-5)).toInt = -5 := by decide
  rw [h0]
  refine gzra_vcBranch_ite (fun c1 => ?_) (fun c1 => ?_)
  · have c1' : err ≠ 0 := of_decide_eq_true c1
    rw [vcExprR_binary_mk]
    refine vcExprR_arrow_gzState h hr (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
    refine vcBinary_i32_ne ?_
    rw [gzra_toInt32 he1 he2, h5]
    refine gzra_vcBranch_ite (fun c2 => ?_) (fun c2 => ?_)
    · have c2' : err ≠ -5 := of_decide_eq_true c2
      refine vcBranch_int_ne_zero (by decide) ?_
      rw [vcExprR_unary_mk]
      refine vcExprR_arrow_gzState h hr (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)
        (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
      rw [gzrp_vcUnary_logNot_i32]
      refine ⟨trivial, ?_⟩
      by_cases c3 : ag = 0
      · subst c3
        refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
        rw [vcExprR_binary_mk]
        refine vcExprR_member_arrow_gzFile h hr (by decide) hsx
          (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
          (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
        rw [vcExprR_lit_mk]
        refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) hxlt (by decide) rfl ?_
        by_cases c4 : xHave = 0
        · subst c4
          refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
          exact HT c1' c2' rfl rfl
        · have hcmp : Sem.cmpOrd .eq (xHave : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, c4]
          rw [hcmp]
          exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (HF (fun ⟨_, _, _, h4⟩ => c4 h4)))
      · have hb : (BitVec.ofInt IntKind.i32.bits ag == 0) = false := by
          simp only [beq_eq_false_iff_ne]
          intro he; apply c3
          have := congrArg BitVec.toInt he
          have e2 : (BitVec.ofInt IntKind.i32.bits ag).toInt = ag := gzra_toInt32 ha1 ha2
          rw [e2] at this; simpa using this
        rw [hb]
        exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl
          (HF (fun ⟨_, _, h3, _⟩ => c3 h3))))
    · exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl
        (HF (fun ⟨_, h2, _⟩ => c2 (decide_eq_true h2)))))
  · exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl
      (HF (fun ⟨h1, _⟩ => c1 (decide_eq_true h1)))))

/-- `gz_error(state, Z_OK, NULL);` with any registers. -/
theorem gzra_errOk_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {retTy : CTy} {c : CallContract} {K : ContPost} {r : RegEnv} {stk : Env}
    {m : Mem} {os : OSState} {gz : BlockId}
    (hr : r.lookup "state" = some (.ptr gz 0, gzrdStTy))
    (hrE : r.lookup "gz_error" = none) (hsE : stk.lookup "gz_error" = none)
    (hc : contracts "gz_error" = some c) (hsym : c.sym = "gz_error") (hret : c.retTy = .void)
    (hpt : c.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva : c.variadic = false)
    (hpre : c.pre m os [.ptr gz 0, .int .i32 0, .null])
    (H : ∀ rv m' os', c.post m os [.ptr gz 0, .int .i32 0, .null] rv m' os' →
      K.normal { regs := r, stack := stk, mem := m', os := os' }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv retTy K
      { regs := r, stack := stk, mem := m, os := os }
      (AnnStmt.expr ((CExpr.var "gz_error").call [CExpr.var "state", CExpr.lit 0, CExpr.lit 0])) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base hrE hsE (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hr, vcVarCont_some]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt, hva]
  erw [gzrp_coerce_gz_error_ok_null gz]
  dsimp only
  exact ⟨hpre, fun rv m' os' hpo => H rv m' os' hpo⟩

abbrev gzraAgainStmt : AnnStmt :=
  .ifStmt ((CExpr.var "state").arrow "again")
    (AnnStmt.expr ((CExpr.var "gz_error").call [CExpr.var "state", CExpr.lit 0, CExpr.lit 0])) none

/-- `gz_error` keeps the read-side rest clause (it writes only `msg` / `err` of the state). -/
theorem gzra_rest_gzError {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m1 m3 : Mem} {os1 os3 : OSState} {gz : BlockId} {ev : BitVec 32} {msgArg rv : Val} {blk : Block}
    (hpo : GzErrorCorePost prog gEnv m0 os0 m1 os1 [.ptr gz 0, .int .i32 ev, msgArg] rv m3 os3)
    (hb : m1.blocks gz = some blk) (hne : gz ≠ os1.errnoBlk) (hb3 : (m3.blocks gz).isSome = true)
    (hr : GzReadRest prog.tags m1 gz) : GzReadRest prog.tags m3 gz := by
  obtain ⟨_, _, sp, _, _, gzB, _, _, _, hargs, hsp, _, heff, _⟩ := hpo
  simp only [List.cons.injEq] at hargs
  obtain ⟨rfl, -, -⟩ := hargs
  cases hsp
  refine gzReadRest_of_osLocalEffect h heff hb hne (fun hf => ?_) rfl (fun r hr' _ => ?_) hr
  · obtain ⟨_, _, _, hn⟩ := heff.2.2.2.2.2.2.2.1 _ hf
    rw [hn] at hb3; cases hb3
  · simp only [List.mem_singleton] at hr'; subst hr'; dsimp only; omega

/-- `if (state->again) gz_error(state, Z_OK, NULL);` from a reached state. -/
theorem gzra_again_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {retTy : CTy} {cE : CallContract}
    (hcE : contracts "gz_error" = some cE) (hsymE : cE.sym = "gz_error") (hretE : cE.retTy = .void)
    (hptE : cE.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hvaE : cE.variadic = false)
    (HE : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 m1 os1 args →
      cE.pre m1 os1 args ∧ ∀ rv m2 os2, cE.post m1 os1 args rv m2 os2 → GzErrorCorePost prog gEnv m0 os0 m1 os1 args rv m2 os2)
    {K : ContPost} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {gw : GzWitness}
    {m1 : Mem} {os1 : OSState} {gw1 : GzWitness}
    (hr : r.lookup "state" = some (.ptr gw.gzBid 0, gzrdStTy))
    (hrE : r.lookup "gz_error" = none) (hsE : stk.lookup "gz_error" = none)
    (hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true)
    (St : GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1) (hbud : strict = true → os1.readBudget.isSome = true)
    (hsub : ∀ b ∈ gw1.ownedList, b ∈ gw.ownedList)
    (HK : ∀ m2 gw2, GzrpUSt prog gEnv m0 os0 m os gw m2 os1 gw2 → (∀ b ∈ gw2.ownedList, b ∈ gw.ownedList) →
      (GzReadRest prog.tags m1 gw.gzBid → GzReadRest prog.tags m2 gw.gzBid) →
      K.normal { regs := r, stack := stk, mem := m2, os := os1 }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv retTy K
      { regs := r, stack := stk, mem := m1, os := os1 } gzraAgainStmt := by
  have hg1 := St.2.2.2.1
  obtain ⟨hblk, hpath, _, ⟨ag, hag⟩, _⟩ := gzrp_ungetc_fields St.2.2.1
  rw [hg1] at hblk hpath hag
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨ha1, ha2, harv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hag
  have hsat := (gzState_to_structAt_empty h hblk hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) harv
  rw [vcStmtGen_ifStmt_none_mk]
  refine vcExprR_arrow_gzState h hr (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  by_cases ha0 : ag = 0
  · subst ha0
    exact vcBranch_int_eq_zero rfl (HK m1 gw1 St hsub id)
  · refine vcBranch_int_ne_zero (fun he => ha0 ?_) ?_
    · have := congrArg BitVec.toInt he
      have e2 : (BitVec.ofInt IntKind.i32.bits ag).toInt = ag := gzra_toInt32 ha1 ha2
      rw [e2] at this; simpa using this
    have hpE : GzErrorCorePre prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 0, .int .i32 0, .null] := by
      rw [← hg1]; exact gzrp_errOk_pre St.1 St.2.2.1
    refine gzra_errOk_stmt h hr hrE hsE hcE hsymE hretE hptE hvaE (HE _ _ _ hbud hpE).1 (fun rv m3 os3 hpo => ?_)
    have hpo' := (HE _ _ _ hbud hpE).2 rv m3 os3 hpo
    rw [← hg1] at hpo'
    obtain ⟨St3, _⟩ := gzrp_errOk_St h hown St hpo'
    have hos3 : os3 = os1 := hpo'.2.1
    subst os3
    obtain ⟨gb1, hgb1, _⟩ := St.2.2.1.owned_heap gw1.gzBid (by simp [GzWitness.ownedList])
    obtain ⟨gb3, hgb3, _⟩ := St3.2.2.1.owned_heap gw1.gzBid (by simp [GzWitness.ownedList])
    have hne : gw1.gzBid ≠ os1.errnoBlk := by
      rw [St.1.1.2.2.errnoBlkEq]; exact (St.1.2.2.2.1 gw1.gzBid (by simp [GzWitness.ownedList])).2
    exact HK m3 _ St3 (fun b hb => hsub b (gzrp_mem_clear_msg hb))
      (by rw [← hg1]; exact gzra_rest_gzError h hpo' hgb1 hne (by rw [hgb3]; rfl))

/-- The prefix `if (mode != GZ_READ) R; if (err … && x.have == 0) R; if (again) gz_error(…);` -/
theorem gzra_prefix {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {retTy : CTy} {cE : CallContract}
    (hcE : contracts "gz_error" = some cE) (hsymE : cE.sym = "gz_error") (hretE : cE.retTy = .void)
    (hptE : cE.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hvaE : cE.variadic = false)
    (HE : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 m1 os1 args →
      cE.pre m1 os1 args ∧ ∀ rv m2 os2, cE.post m1 os1 args rv m2 os2 → GzErrorCorePost prog gEnv m0 os0 m1 os1 args rv m2 os2)
    {k : ContPost} {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {gw : GzWitness}
    {retS hd : AnnStmt} {tl : List AnnStmt}
    (hr : r.lookup "state" = some (.ptr gw.gzBid 0, gzrdStTy))
    (hrE : r.lookup "gz_error" = none) (hsE : stk.lookup "gz_error" = none)
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os) (hgw : GzStateInv prog.tags gEnv m gw)
    (hfresh : HeapBlocksFreshFromLib m0 os0 gw.ownedList)
    (hsv : OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList)) (hsafe : GzStrmMsgSafe prog.tags m os gw.gzBid)
    (hbud : strict = true → os.readBudget.isSome = true)
    (HRet : ∀ K' : ContPost, K'.onReturn = k.onReturn →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv retTy K' { regs := r, stack := stk, mem := m, os := os } retS)
    (HK : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
      ∀ m1 gw1, GzrpUSt prog gEnv m0 os0 m os gw m1 os gw1 → (∀ b ∈ gw1.ownedList, b ∈ gw.ownedList) →
      (GzReadRest prog.tags m gw.gzBid → GzReadRest prog.tags m1 gw.gzBid) →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv retTy k
        { regs := r, stack := stk, mem := m1, os := os } (hd :: tl)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv retTy k
      { regs := r, stack := stk, mem := m, os := os }
      (.ifStmt gzraModeCond retS none :: .ifStmt gzraErrCond retS none :: gzraAgainStmt :: hd :: tl) := by
  obtain ⟨hblk, hpath, ⟨mode, hmode, _⟩, ⟨xHave, hhv⟩, _⟩ := gzra_direct_fields hgw
  obtain ⟨_, _, ⟨err, herr⟩, ⟨ag, hag⟩, _⟩ := gzrp_ungetc_fields hgw
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hgw.owned_heap b hb; rw [h1]; rfl
  rw [vcStmtListGen_cons_mk]
  refine gzra_if_mode h hr hblk hpath hmode (fun _ => HRet _ rfl) (fun hm => ?_)
  subst hm
  dsimp only
  rw [vcStmtListGen_cons_mk]
  refine gzra_if_err h hr hblk hpath herr hag hhv (fun _ _ _ _ => HRet _ rfl) (fun _ => ?_)
  dsimp only
  rw [vcStmtListGen_cons_mk]
  have hst : GzReadStepPre prog gEnv m0 os0 m os gw :=
    ⟨hlib, GzStateInvBase.weaken (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hgw, hmode, hfresh, hsv, hsafe⟩
  have St0 : GzrpUSt prog gEnv m0 os0 m os gw m os gw :=
    ⟨hst, gzrd_frozenStepPost_refl hst, hgw, rfl, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id⟩
  exact gzra_again_stmt h hcE hsymE hretE hptE hvaE HE hr hrE hsE hown St0 hbud (fun _ hb => hb)
    (fun m2 gw2 St2 hs2 hR2 => HK hmode m2 gw2 St2 hs2 hR2)

end Zlib.Proof.GzreadApi
