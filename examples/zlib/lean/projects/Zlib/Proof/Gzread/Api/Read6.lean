import Zlib.Proof.Gzread.Api.Read5

/-! # `gzread`: `if (len == 0) { … } return (int)len;` (`Zlib.Proof.GzreadApiRead6`)

`gzra_read_zero` proves `GzraReadZeroHyp` from the narrow continuation `GzraReadAgainHyp`
(`{ gz_error(state, Z_ERRNO, zstrerror()); return -1; }`, reached only when `gz_read` returned 0 with
`state->again` set). -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzreadPub
set_option maxRecDepth 200000

/-- `{ gz_error(state, Z_ERRNO, zstrerror()); return -1; }` of `gzread`. -/
def gzraReadAgainBlk : AnnStmt :=
  match gzraReadZeroTail with
  | .ifStmt _ (.block [_, .ifStmt _ t _]) _ :: _ => t
  | _ => .block []

/-- Named continuation: the `again` block after `gz_read` returned 0, from a reached state. -/
def GzraReadAgainHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (buf : Val) (len : BitVec 32) (gw : GzWitness) (k : ContPost) (m2 : Mem)
    (os2 : OSState) (gw2 : GzWitness) (lv : BitVec 32),
    GzStateInv prog.tags gEnv m gw → GzraErrnoOk m os →
    DisjointFrom buf (fun b => b = os.errnoBlk ∨ os.strerrorBlk = some b) →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzraRdStR prog gEnv m0 os0 (gzraBufSet m [.ptr gw.gzBid 0, buf, .int .u32 len] 1) m os gw m2 os2 gw2 →
    (∃ ag, readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "again" = some ag ∧ ag ≠ 0) →
    (strict = true → os2.readBudget.isSome = true) →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzread (GzraPostWR gzraRetI32W 0 1 prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, buf, .int .u32 len]).onReturn →
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzraReadRegs gw.gzBid (.ptr gw.gzBid 0) buf lv, stack := [], mem := m2, os := os2 } gzraReadAgainBlk

theorem gzra_read_exitBlock4 (gz : BlockId) (file buf : Val) (lv : BitVec 32) (m : Mem) (os : OSState) :
    ({ regs := gzraReadRegs gz file buf lv, stack := [], mem := m, os := os } : SymState).exitBlock
      (gzraReadRegs gz file buf lv).length ([] : Env).length =
      { regs := gzraReadRegs gz file buf lv, stack := [], mem := m, os := os } := by
  simp [SymState.exitBlock]

theorem gzra_read_zero {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv}
    (HA : GzraReadAgainHyp prog gEnv m0 os0 strict contracts) :
    GzraReadZeroHyp prog gEnv m0 os0 strict contracts := by
  intro m os buf len gw k m2 os2 gw2 r lv hgw hEO hdjB hmode St _ _ _ hbud hk
  have HA' := HA m os buf len gw
  unfold gzraReadAgainBlk at HA'
  unfold gzraReadZeroTail gzraReadRest at HA' ⊢
  dsimp only [gzreadTU_fn_gzread, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.drop] at HA' ⊢
  have hg2 : gw2.gzBid = gw.gzBid := St.2.2.2.1
  obtain ⟨hblk, hpath, ⟨err, herr⟩, ⟨ag, hag⟩, _⟩ := gzrp_ungetc_fields St.2.2.1
  rw [hg2] at hblk hpath herr hag
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨he1, he2, herv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl herr
  obtain ⟨ha1, ha2, harv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hag
  have hsat := ((gzState_to_structAt_empty h hblk hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) herv).withField
    (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) harv
  -- the final `return (int)len;`
  have HRL : ∀ (K : ContPost), K.onReturn = k.onReturn →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzraReadRegs gw.gzBid (.ptr gw.gzBid 0) buf lv, stack := [], mem := m2, os := os2 }
        (.returnStmt (some (CExpr.cast (CTy.int IntKind.i32) (CExpr.var "len")))) := by
    intro K hK
    rw [vcStmtGen_returnStmt_some_mk, vcExprR_cast_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    refine vcCast_int rfl ?_
    refine vcReturn_int (k := .i32) rfl ?_
    rw [hK, hk]
    simp only [SymState.exitFn_of_stack_nil]
    exact gzra_rdSt_ret hgw hmode rfl St _
  obtain ⟨a', ha32, rfl⟩ : ∃ a, a < 2 ^ 32 ∧ lv = BitVec.ofNat 32 a := ⟨lv.toNat, lv.isLt, by simp⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) ha32 (by decide) rfl ?_
  by_cases hz : a' = 0
  · subst hz
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk,
      vcExprR_binary_mk]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    refine vcBinary_i32_ne ?_
    rw [gzra_toInt32 he1 he2]
    have h0 : (BitVec.ofInt 32 0).toInt = 0 := by decide
    have h5 : (BitVec.ofInt 32 (-5)).toInt = -5 := by decide
    rw [h0]
    refine gzra_vcBranch_ite (fun c1 => ?_) (fun c1 => ?_)
    · rw [vcExprR_binary_mk]
      refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
        (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
      refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
      refine vcBinary_i32_ne ?_
      rw [gzra_toInt32 he1 he2, h5]
      refine gzra_vcBranch_ite (fun c2 => ?_) (fun c2 => ?_)
      · exact vcBranch_int_ne_zero (by decide) (gzra_read_retNeg1 hgw hmode St hk)
      · exact vcBranch_int_eq_zero rfl (by
          dsimp only
          rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
          refine vcExprR_arrow_gzState h rfl (by decide) hsat
            (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)
            (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
          by_cases ha0 : ag = 0
          · subst ha0
            refine vcBranch_int_eq_zero rfl ?_
            dsimp only
            rw [gzra_read_exitBlock4, vcStmtListGen_singleton_mk]
            exact HRL _ rfl
          · refine vcBranch_int_ne_zero (fun he => ha0 ?_) ?_
            · have := congrArg BitVec.toInt he
              have e2 : (BitVec.ofInt IntKind.i32.bits ag).toInt = ag := gzra_toInt32 ha1 ha2
              rw [e2] at this; simpa using this
            exact HA' _ m2 os2 gw2 _ hgw hEO hdjB hmode St ⟨ag, hag, ha0⟩ hbud hk)
    · exact vcBranch_int_eq_zero rfl (by
          dsimp only
          rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
          refine vcExprR_arrow_gzState h rfl (by decide) hsat
            (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)
            (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
          by_cases ha0 : ag = 0
          · subst ha0
            refine vcBranch_int_eq_zero rfl ?_
            dsimp only
            rw [gzra_read_exitBlock4, vcStmtListGen_singleton_mk]
            exact HRL _ rfl
          · refine vcBranch_int_ne_zero (fun he => ha0 ?_) ?_
            · have := congrArg BitVec.toInt he
              have e2 : (BitVec.ofInt IntKind.i32.bits ag).toInt = ag := gzra_toInt32 ha1 ha2
              rw [e2] at this; simpa using this
            exact HA' _ m2 os2 gw2 _ hgw hEO hdjB hmode St ⟨ag, hag, ha0⟩ hbud hk)
  · have hcmp : Sem.cmpOrd .eq (a' : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, hz]
    rw [hcmp]
    refine vcBranch_int_eq_zero rfl ?_
    rw [vcStmtListGen_singleton_mk]
    exact HRL _ rfl

/-- `gzread` is safe, from the closed `gz_read` spec, W10 and the `again` continuation (both modes). -/
theorem gzra_gzread_safeA {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler} (h : InitLibzAllProps prog gEnv m0 os0)
    (hW10 : ∀ v owned m os, ZlibInv prog gEnv m0 os0 v owned m os → StreamsApartStrerror v os)
    (R : FrozenCallSafeSpec prog zlibPointerConfig (zlibExt userExt) gzreadTU_fn_gz_read
      (GzReadPre prog gEnv m0 os0) (FrozenGzReadPostCohSH prog gEnv m0 os0))
    (HAS : GzraReadAgainHyp prog gEnv m0 os0 false (gzraReadSpecs h userExt R).toContracts)
    (HAT : GzraReadAgainHyp prog gEnv m0 os0 true (gzraReadSpecs h userExt R).toTermSpecs.toContracts) :
    ContractSafe prog gEnv (zlibExt userExt) (ZlibInv prog gEnv m0 os0) userWrite gzread_contract := by
  have FE := gzra_safeFacts (gz_errorCoreSpec h userExt).toSafeSpec
  exact gzra_gzread_safeT h hW10 R
    (gzra_read_lenErr h rfl (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
      (fun m1 os1 args _ hp => FE m1 os1 args hp))
    (gzra_read_lenErr h (cE := (gz_errorCoreSpec h userExt).toSafeSpec.spec.toTermSpec.toCallContract) rfl
      (gz_errorCoreSpec h userExt).sym_eq (gz_errorCoreSpec h userExt).retTy_eq
      (gz_errorCoreSpec h userExt).paramTys_eq (gz_errorCoreSpec h userExt).variadic_eq
      (fun m1 os1 args hb hp => ⟨⟨hb rfl, (FE m1 os1 args hp).1⟩, (FE m1 os1 args hp).2⟩))
    (gzra_read_zero h HAS) (gzra_read_zero h HAT)

end Zlib.Proof.GzreadApi
