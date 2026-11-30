import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc4

/-! # `gzungetc` tail, segment 2: `if (err != Z_OK && err != Z_BUF_ERROR && !again && size == 0) return -1;`
(`Zlib.Proof.GzreadPubUngetc5`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

theorem gzrp_vcUnary_logNot_i32 (bv : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcUnary .logNot (.int .i32 bv) K = (True ∧ K (.int .i32 (if bv == 0 then 1 else 0)) (.int .i32)) :=
  rfl

abbrev gzrpUCond2 : CExpr :=
  (((CExpr.binary BinOp.ne ((CExpr.var "state").arrow "err") (CExpr.lit 0)).logAnd
          (CExpr.binary BinOp.ne ((CExpr.var "state").arrow "err")
            (CExpr.unary UnOp.neg (CExpr.lit 5)).paren)).logAnd
      (CExpr.unary UnOp.logNot ((CExpr.var "state").arrow "again"))).logAnd
    (CExpr.binary BinOp.eq ((CExpr.var "state").arrow "size") (CExpr.lit 0))

theorem gzrp_ungetc_if2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {pv cv : Val}
    {err ag : Int} {sz : Nat} {thn : AnnStmt}
    (hblk : HeapRwBlock m gz 248 8) (hpath : readField? prog.tags m (.ptr gz 0) "gz_state" "path" = some pv)
    (herr : readIntField? prog.tags m (.ptr gz 0) "gz_state" "err" = some err)
    (hag : readIntField? prog.tags m (.ptr gz 0) "gz_state" "again" = some ag)
    (hsz : readNatField? prog.tags m (.ptr gz 0) "gz_state" "size" = some sz)
    (HT : err ≠ 0 → err ≠ -5 → ag = 0 → sz = 0 →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzrpURegs gz cv, stack := [], mem := m, os := os } thn)
    (HF : ¬ (err ≠ 0 ∧ err ≠ -5 ∧ ag = 0 ∧ sz = 0) →
      K.normal { regs := gzrpURegs gz cv, stack := [], mem := m, os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrpURegs gz cv, stack := [], mem := m, os := os } (.ifStmt gzrpUCond2 thn none) := by
  have hok_g := gzStateLayoutOK_of_init h
  have hsat0 := gzState_to_structAt_empty h hblk hpath
  obtain ⟨he1, he2, herv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl herr
  obtain ⟨ha1, ha2, harv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hag
  obtain ⟨hszlt, hsrv⟩ := readVal_u32_of_readNatField?_schema hok_g rfl
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) rfl hsz
  have hsat := ((hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) herv).withField
    (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) harv).withField
    (by gz_schema_field_tac : gzStateSchema.field? "size" = some _) hsrv
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_logAnd_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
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
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
    refine vcBinary_i32_ne ?_
    rw [gzra_toInt32 he1 he2, h5]
    refine gzra_vcBranch_ite (fun c2 => ?_) (fun c2 => ?_)
    · have c2' : err ≠ -5 := of_decide_eq_true c2
      refine vcBranch_int_ne_zero (by decide) ?_
      rw [vcExprR_unary_mk]
      refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)
        (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
      rw [gzrp_vcUnary_logNot_i32]
      refine ⟨trivial, ?_⟩
      by_cases c3 : ag = 0
      · subst c3
        refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
        rw [vcExprR_binary_mk]
        refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
          (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
        rw [vcExprR_lit_mk]
        refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) hszlt (by decide) rfl ?_
        by_cases c4 : sz = 0
        · subst c4
          refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
          exact HT c1' c2' rfl rfl
        · have hcmp : Sem.cmpOrd .eq (sz : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, c4]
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

end Zlib.Proof.GzreadPub

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd

/-- Named continuation (segment 3 on): after the error test. -/
def GzrpUngetcTail3Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (cv : Val) (gw : GzWitness) (k : ContPost) (m1 : Mem) (os1 : OSState) (gw1 : GzWitness),
    (∃ cb : BitVec 32, cv = .int .i32 cb) → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1 →
    (∀ sz, readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0) →
    (strict = true → os1.readBudget.isSome = true) →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzungetc (GzrpUPost prog gEnv m0 os0) m os [cv, .ptr gw.gzBid 0]).onReturn →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpURegs gw.gzBid cv, stack := [], mem := m1, os := os1 } ((gzrpUngetcTail strict).drop 2)

/-- Fields of a `GZ_READ` handle used by the early tests. -/
theorem gzrp_ungetc_fields {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw) :
    HeapRwBlock m gw.gzBid 248 8 ∧ readField? tags m (.ptr gw.gzBid 0) "gz_state" "path" = some (.ptr gw.pathBid 0) ∧
    (∃ e, readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "err" = some e) ∧
    (∃ a, readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "again" = some a) ∧
    (∃ s, readNatField? tags m (.ptr gw.gzBid 0) "gz_state" "size" = some s) := by
  obtain ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, size, _, _, again, _, _, _, _, err, _, _,
    _, _, f3, _, _, f6, _, _, _, _, f11, _⟩ := hinv
  exact ⟨hgz_blk, hpath_f, ⟨err, f11⟩, ⟨again, f6⟩, ⟨size, f3⟩⟩

theorem gzrp_ungetc_tail2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv}
    (H3 : GzrpUngetcTail3Hyp prog gEnv m0 os0 strict contracts) :
    GzrpUngetcTail2Hyp prog gEnv m0 os0 strict contracts := by
  intro m os cv gw k m1 os1 gw1 hcv hgw hmode St hszok hbud hk
  have hinv1 := St.2.2.1
  have hg1 := St.2.2.2.1
  obtain ⟨hblk, hpath, ⟨err, herr⟩, ⟨ag, hag⟩, ⟨sz, hsz⟩⟩ := gzrp_ungetc_fields hinv1
  rw [hg1] at hblk hpath herr hag hsz
  have H3' := H3 m os cv gw k m1 os1 gw1 hcv hgw hmode St
  unfold gzrpUngetcTail at H3' ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzungetc, gzrpUCfg] at H3' ⊢
  simp only [List.drop] at H3' ⊢
  rw [vcStmtListGen_cons_mk]
  refine gzrp_ungetc_if2 h hblk hpath herr hag hsz (fun _ _ _ hsz0 => ?_) (fun hn => H3' (fun s hs hs0 => by
    rw [hsz] at hs; cases hs; subst hs0
    obtain ⟨e, he, he1, he2⟩ := hszok hsz
    rw [herr] at he; cases he
    have hst1 := St.2.1.1
    have hm1 : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 := by
      rw [← hg1]; exact St.1.2.2.1
    have ha0 := (gzrp_inv_size0 (gw := gw1) hinv1 (by rw [hg1]; exact hm1) (by rw [hg1]; exact hsz)).2.2
    rw [hg1, hag] at ha0; cases ha0
    exact hn ⟨he1, he2, rfl, rfl⟩) hbud hk)
  rw [vcStmtGen_returnStmt_some_mk]
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
  simp only [SymState.exitFn_of_stack_nil]
  rw [hk]
  subst hsz0
  have hm1 : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 := by
    rw [← hg1]; exact St.1.2.2.1
  have hh0 := (gzrp_inv_size0 (gw := gw1) hinv1 (by rw [hg1]; exact hm1) (by rw [hg1]; exact hsz)).2.1
  rw [hg1] at hh0
  exact gzrp_ungetc_retSt hgw hmode St _ (fun _ _ _ _ => hh0)

end Zlib.Proof.GzreadPub
