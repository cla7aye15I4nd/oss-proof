import Zlib.Proof.GzreadPubGets2
import Zlib.Proof.GzreadLookVC7

/-! # `gzgets` tail, segment 1: `if (err != Z_OK && err != Z_BUF_ERROR && !again && x.have == 0) return NULL;`
(`Zlib.Proof.GzreadPubGets3`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi
set_option maxRecDepth 200000

/-- Named continuation (segment 2 on): after the error test. -/
def GzrpGetsTail2Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) (LA : LoopAnn) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (b : BlockId) (o : Int64) (bv : BitVec 32) (k : ContPost),
    LibGlobalsOk prog gEnv m0 os0 m os → GzStateInv prog.tags gEnv m gw →
    HeapBlocksFreshFromLib m0 os0 gw.ownedList → OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList) →
    GzStrmMsgSafe prog.tags m os gw.gzBid →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    1 ≤ bv.toInt → Writable m (.ptr b o) (Int32.ofBitVec bv).toNatClampNeg →
    (strict = true → os.readBudget.isSome = true) →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzgets (GzrpGetsPost prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, .ptr b o, .int .i32 bv]).onReturn →
    (∀ err ag xh, readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "err" = some err →
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "again" = some ag →
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some xh →
      ¬ (err ≠ 0 ∧ err ≠ -5 ∧ ag = 0 ∧ xh = 0)) →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr k
      { regs := gzrpGRegs gw.gzBid b o bv, stack := [], mem := m, os := os } ((gzrpGetsTail LA).drop 1)

theorem gzra_toInt32' {x : Int} (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  have hm : (2 ^ 32 : Nat) = 4294967296 := rfl
  rw [hm]
  exact Int.bmod_eq_of_le (by omega) (by omega)

abbrev gzrpGCond1 : CExpr :=
  (((CExpr.binary BinOp.ne ((CExpr.var "state").arrow "err") (CExpr.lit 0)).logAnd
          (CExpr.binary BinOp.ne ((CExpr.var "state").arrow "err")
            (CExpr.unary UnOp.neg (CExpr.lit 5)).paren)).logAnd
      (CExpr.unary UnOp.logNot ((CExpr.var "state").arrow "again"))).logAnd
    (CExpr.binary BinOp.eq (((CExpr.var "state").arrow "x").member "have") (CExpr.lit 0))

theorem gzrp_vcUnary_logNot_i32' (bv : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcUnary .logNot (.int .i32 bv) K = (True ∧ K (.int .i32 (if bv == 0 then 1 else 0)) (.int .i32)) :=
  rfl

theorem gzrp_gets_if1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {m : Mem} {os : OSState} {gz b : BlockId} {o : Int64}
    {bv : BitVec 32} {pv : Val} {err ag : Int} {xh : Nat} {thn : AnnStmt}
    (hblk : HeapRwBlock m gz 248 8) (hpath : readField? prog.tags m (.ptr gz 0) "gz_state" "path" = some pv)
    (herr : readIntField? prog.tags m (.ptr gz 0) "gz_state" "err" = some err)
    (hag : readIntField? prog.tags m (.ptr gz 0) "gz_state" "again" = some ag)
    (hhv : readNatField? prog.tags m (.ptr gz 0) "gzFile_s" "have" = some xh)
    (HT : err ≠ 0 → err ≠ -5 → ag = 0 → xh = 0 →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr K
        { regs := gzrpGRegs gz b o bv, stack := [], mem := m, os := os } thn)
    (HF : ¬ (err ≠ 0 ∧ err ≠ -5 ∧ ag = 0 ∧ xh = 0) →
      K.normal { regs := gzrpGRegs gz b o bv, stack := [], mem := m, os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr K
      { regs := gzrpGRegs gz b o bv, stack := [], mem := m, os := os } (.ifStmt gzrpGCond1 thn none) := by
  have hok_g := gzStateLayoutOK_of_init h
  have hok_x := gzFileLayoutOK_of_init h
  have hsat0 := gzState_to_structAt_empty h hblk hpath
  obtain ⟨he1, he2, herv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl herr
  obtain ⟨ha1, ha2, harv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hag
  have hsat := (hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) herv).withField
    (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) harv
  have hxlt : xh < 2 ^ 32 := readNatField?_u32_lt hok_x rfl (by gz_schema_field_tac) rfl hhv
  have hsx := (by simpa using gzState_x_member hsat0 hok_x : StructAt prog.tags m gz 0 gzFileSchema true FieldVals.empty).withField
    (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl hhv).2
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_logAnd_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_i32_ne ?_
  rw [gzra_toInt32' he1 he2]
  have h0 : (BitVec.ofInt 32 0).toInt = 0 := by decide
  have h5 : (BitVec.ofInt 32 (-5)).toInt = -5 := by decide
  rw [h0]
  refine gzrp_vcBranch_ite (fun c1 => ?_) (fun c1 => ?_)
  · have c1' : err ≠ 0 := of_decide_eq_true c1
    rw [vcExprR_binary_mk]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
    refine vcBinary_i32_ne ?_
    rw [gzra_toInt32' he1 he2, h5]
    refine gzrp_vcBranch_ite (fun c2 => ?_) (fun c2 => ?_)
    · have c2' : err ≠ -5 := of_decide_eq_true c2
      refine vcBranch_int_ne_zero (by decide) ?_
      rw [vcExprR_unary_mk]
      refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)
        (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
      rw [gzrp_vcUnary_logNot_i32']
      refine ⟨trivial, ?_⟩
      by_cases c3 : ag = 0
      · subst c3
        refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
        rw [vcExprR_binary_mk]
        refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
          (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
        rw [vcExprR_lit_mk]
        refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) hxlt (by decide) rfl ?_
        by_cases c4 : xh = 0
        · subst c4
          refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
          exact HT c1' c2' rfl rfl
        · have hcmp : Sem.cmpOrd .eq (xh : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, c4]
          rw [hcmp]
          exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (HF (fun ⟨_, _, _, h4⟩ => c4 h4)))
      · have hb : (BitVec.ofInt IntKind.i32.bits ag == 0) = false := by
          simp only [beq_eq_false_iff_ne]
          intro he; apply c3
          have := congrArg BitVec.toInt he
          have e2 : (BitVec.ofInt IntKind.i32.bits ag).toInt = ag := gzra_toInt32' ha1 ha2
          rw [e2] at this; simpa using this
        rw [hb]
        exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl
          (HF (fun ⟨_, _, h3, _⟩ => c3 h3))))
    · exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl
        (HF (fun ⟨_, h2, _⟩ => c2 (decide_eq_true h2)))))
  · exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl
      (HF (fun ⟨h1, _⟩ => c1 (decide_eq_true h1)))))

theorem gzrp_gets_tail1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {LA : LoopAnn}
    (H2 : GzrpGetsTail2Hyp prog gEnv m0 os0 strict contracts LA) :
    GzrpGetsTailHyp prog gEnv m0 os0 strict contracts LA := by
  intro m os gw b o bv k hlib hgw hfresh hsv hsafe hmode hlen hwr hbud hk
  obtain ⟨_, hblk, ⟨_, _, _, hpath⟩, _, _, _, _, _, _, again, _, _, _, _, err, xh, _,
    _, _, _, _, _, f6, _, _, _, _, f11, f12, _⟩ := id hgw
  have H2' := H2 m os gw b o bv k hlib hgw hfresh hsv hsafe hmode hlen hwr hbud hk
  unfold gzrpGetsTail at H2' ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg] at H2' ⊢
  simp only [List.drop] at H2' ⊢
  rw [vcStmtListGen_cons_mk]
  refine gzrp_gets_if1 h hblk hpath f11 f6 f12 (fun _ _ _ _ => ?_) (fun hn => H2' (fun e a x he ha hx => by
    rw [f11] at he; cases he; rw [f6] at ha; cases ha; rw [f12] at hx; cases hx; exact hn))
  rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
  refine gzrp_vcReturn_null rfl rfl ?_
  simp only [SymState.exitFn_of_stack_nil]
  rw [hk]
  exact ⟨Or.inl rfl, fun rb h => ⟨rb, h, Nat.le_refl _⟩, id, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩

/-- `H_gzgets` from the segment-2 continuation (both modes) and W10. -/
theorem gzrp_gzgets_safe2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → GzwaStrerrorApart v os)
    (specs : SafeSpecEnv prog zlibPointerConfig (zlibExt userExt)) (LAS LAT : LoopAnn)
    (HTS : GzrpGetsTail2Hyp prog gEnv m0 os0 false specs.toContracts LAS)
    (HTT : GzrpGetsTail2Hyp prog gEnv m0 os0 true specs.toTermSpecs.toContracts LAT) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzgets_contract :=
  gzrp_gzgets_safe h hW10 specs LAS LAT (gzrp_gets_tail1 h HTS) (gzrp_gets_tail1 h HTT)

end Zlib.Proof.GzreadPub
