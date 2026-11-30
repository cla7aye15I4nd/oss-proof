import Zlib.Proof.Gzread.Load.VC15

/-! # `gz_load` error block, assembled (`Zlib.Proof.GzreadLoadVC16`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzLoad_errBlock {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {c2 c3 : CallContract}
    {gz bb : BlockId} {bo : Nat} {len : BitVec 32} {hb : BlockId} {hoff : Int64} {g r : Val} {mf : Mem} {osf : OSState}
    {e hv : BitVec 32}
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (hc3 : contracts "strerror" = some c3) (hsym3 : c3.sym = "strerror") (hret3 : c3.retTy = .ptr (.int .i8))
    (hpt3 : c3.paramTys = [.int .i32]) (hva3 : c3.variadic = false)
    (hpre3 : ∀ m, StrerrorPre m osf [.int .i32 e] → c3.pre m osf [.int .i32 e]) (hpost3 : c3.post = StrerrorPost)
    (hge : gz ≠ os0.errnoBlk)
    (herrb : (mf.blocks os0.errnoBlk).isSome = true)
    (herrv : Sem.readVal prog.tags mf os0.errnoBlk 0 (.int .i32) = some (.int .i32 e))
    (hold : ∀ old, osf.strerrorBlk = some old → ∃ sblk, mf.blocks old = some sblk ∧ sblk.kind ≠ .stack)
    (hagain : StructAt prog.tags mf gz 0 gzStateSchema true FieldVals.empty)
    (hhv4 : ∀ m4, Sem.writeVal mf gz (Int64.ofInt (Int64.toInt 0 + ((76 : Nat) : Int))) (.int .i32) (.int .i32 1) = some m4 →
      Sem.readVal prog.tags m4 hb hoff (.int .u32) = some (.int .u32 hv) ∧ (m4.blocks hb).isSome = true)
    (HA1 : e.toInt = 35 → hv.toNat ≠ 0 → ∀ m4,
      Sem.writeVal mf gz (Int64.ofInt (Int64.toInt 0 + ((76 : Nat) : Int))) (.int .i32) (.int .i32 1) = some m4 →
      K.onReturn (.int .i32 0) m4 osf)
    (HE : ∀ mX, (mX = mf ∨ (e.toInt = 35 ∧ hv.toNat = 0 ∧
        Sem.writeVal mf gz (Int64.ofInt (Int64.toInt 0 + ((76 : Nat) : Int))) (.int .i32) (.int .i32 1) = some mX)) →
      ∀ sb m' os', StrerrorPost mX osf [.int .i32 e] (.ptr sb 0) m' os' →
        c2.pre m' os' [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] ∧
        ∀ rv2 m'' os'', c2.post m' os' [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] rv2 m'' os'' →
          K.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m'' os'') :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      (SymState.mk (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff g r) [] mf osf)
      (gzLoadErrBlock (gzLoadInv6 prog.tags strict) (gzLoadMeas prog.tags)) := by
  simp only [gzLoadErrBlock, gzLoadBodyList, gzLoadCfg, gzreadTU_fn_gz_load, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.drop, List.head?, List.contains, List.elem, List.any, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_block_cons_mk]
  -- `gz_error(...); return -1;` from any memory `mX` allowed by `HE`
  have B23 : ∀ mX, (mX = mf ∨ (e.toInt = 35 ∧ hv.toNat = 0 ∧
        Sem.writeVal mf gz (Int64.ofInt (Int64.toInt 0 + ((76 : Nat) : Int))) (.int .i32) (.int .i32 1) = some mX)) →
      (mX.blocks os0.errnoBlk).isSome = true →
      Sem.readVal prog.tags mX os0.errnoBlk 0 (.int .i32) = some (.int .i32 e) →
      (∀ old, osf.strerrorBlk = some old → ∃ sblk, mX.blocks old = some sblk ∧ sblk.kind ≠ .stack) →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        { normal := fun s' => K.normal (s'.exitBlock (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff g r).length ([] : Env).length)
          onBreak := fun s' => K.onBreak (s'.exitBlock (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff g r).length ([] : Env).length)
          onContinue := fun s' => K.onContinue (s'.exitBlock (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff g r).length ([] : Env).length)
          onReturn := K.onReturn
          onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff g r).length ([] : Env).length) }
        (SymState.mk (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff g r) [] mX osf)
        [AnnStmt.expr ((CExpr.var "gz_error").call
            [CExpr.var "state", (CExpr.unary UnOp.neg (CExpr.lit 1)).paren, (CExpr.var "strerror").call [CExpr.var "errno"]]),
          AnnStmt.returnStmt (some (CExpr.unary UnOp.neg (CExpr.lit 1)))] := by
    intro mX hmX hb1 hr1 ho1
    rw [show (SymState.mk (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff g r) [] mX osf) =
      { regs := gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff g r, stack := [], mem := mX, os := osf } from rfl,
      vcStmtListGen_cons_mk]
    refine gzLoad_gz_error_stmt h hc2 hsym2 hret2 hpt2 hva2 hc3 hsym3 hret3 hpt3 hva3 (hpre3 _) hpost3 hb1 hr1 ho1
      (fun sb m' os' hpo => ⟨(HE mX hmX sb m' os' hpo).1, fun rv2 m'' os'' hp2 => ?_⟩)
    dsimp only
    rw [show (SymState.mk (gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff g r) [] m'' os'') =
      { regs := gzLoadRegsL gz (.ptr bb (Int64.ofNat bo)) len hb hoff g r, stack := [], mem := m'', os := os'' } from rfl,
      vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    refine vcReturn_i32 ?_
    rw [exitFn_nil]
    exact (HE mX hmX sb m' os' hpo).2 rv2 m'' os'' hp2
  -- `if (BLOCKED(errno)) { state->again = 1; if (*have != 0) return 0; }`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_gz_blocked h rfl rfl herrb herrv ?_
  by_cases hbl : e.toInt = 35
  · simp only [hbl, ↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_gzState h rfl (by simp) (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) rfl ?_
    rw [vcExprR_lit_mk]
    refine gzState_vc_write hagain (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)).1
      rfl rfl rfl (fun _ hp => by cases hp) (vcCast_i32 ⟨vst_int _, fun m4 hw4 _ _ => ?_⟩)
    obtain ⟨hhv', hhb'⟩ := hhv4 m4 hw4
    have heb4 : m4.blocks os0.errnoBlk = mf.blocks os0.errnoBlk := writeVal_blocks_ne hw4 (Ne.symm hge)
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
    unfold vcExprR; unfold vcExprR
    dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    dsimp only [CTy.decay, CTy.unqual]
    unfold vcReadDerefPlace
    dsimp only [CTy.unqual]
    refine ⟨rfl, Option.isSome_iff_exists.mp hhb', fun _ hp => (by cases hp), ?_⟩
    rw [hhv']
    dsimp only
    rw [vcExprR_lit_mk]
    simp only [Sem.ofIntCast, CTy.decay]
    refine vcBinary_u32_ne_zero_gr ?_
    by_cases hz : hv.toNat = 0
    · refine vcBranch_int_eq_zero (gzNeZeroVal_eq hz) ?_
      try dsimp only
      rw [exitBlock_same_len]
      exact B23 m4 (Or.inr ⟨hbl, hz, hw4⟩) (by rw [heb4]; exact herrb) (by rw [readVal_congr_block_gz prog.tags heb4]; exact herrv)
        (fun old hso => by
          obtain ⟨sblk, hsb, hsk⟩ := hold old hso
          obtain ⟨sblk', hsb', hm⟩ := blocks_meta_of_writeVal hw4 hsb
          exact ⟨sblk', hsb', by rw [hm.2.2.2.1]; exact hsk⟩)
    · refine vcBranch_int_ne_zero (gzNeZeroVal_ne hz) ?_
      exact gzLoad_return0 (HA1 hbl hz m4 hw4)
  · simp only [hbl, ↓reduceIte]
    refine vcBranch_int_eq_zero rfl ?_
    try dsimp only
    exact B23 mf (Or.inl rfl) herrb herrv hold

end Zlib.Proof
