import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc18
import Zlib.Proof.Gzread.Api.Read5

/-! # `gzungetc`: the full case `if (err == Z_OK || err == Z_BUF_ERROR)
gz_error(state, Z_DATA_ERROR, "out of room to push characters"); return -1;` (`Zlib.Proof.GzreadPubUngetc19`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzrp_coerce_gz_error_m3 {m : Mem} (gzBid sb : BlockId) {stateTy : CTy} :
    Sem.coerceCallArgs m (Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) false
      [(.ptr gzBid 0, stateTy), (.int .i32 (BitVec.ofInt 32 (-3)), .int .i32), (.ptr sb 0, .ptr (.const_ (.int .i8)))] =
      some [.ptr gzBid 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr sb 0] := by
  dsimp only [Zlib.Gzlib.gzlibTU_fn_gz_error, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum,
    Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl

/-- `gz_error` does not touch `skip` (its writes are in `[120, 136)`). -/
theorem gzrp_errCore_skip_eq {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {m' : Mem} {os' : OSState} {gz : BlockId} {ev : BitVec 32} {msgArg rv : Val}
    {blk : Block}
    (hpo : GzErrorCorePost prog gEnv m0 os0 m os [.ptr gz 0, .int .i32 ev, msgArg] rv m' os')
    (hb : m.blocks gz = some blk) (hne : gz ≠ os.errnoBlk)
    (hmsg : ∀ mb, readField? prog.tags m (.ptr gz 0) "gz_state" "msg" = some (.ptr mb 0) → mb ≠ gz) :
    readField? prog.tags m' (.ptr gz 0) "gz_state" "skip" = readField? prog.tags m (.ptr gz 0) "gz_state" "skip" := by
  obtain ⟨_, hos, sP, eV, mA, gzB, pB, mb?, mb'?, hargs, hst, _, heff, _, _, hfr, _⟩ := hpo
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨rfl, _, rfl⟩ := hargs
  injection hst with e
  subst e
  have hnf : ¬ (mb? = some gz) := fun e => hmsg gz (hfr gz e).1 rfl
  exact readField?_gz_of_osLocalEffect h heff hb hne hnf (fun _ => rfl)
    (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _)
    (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact Or.inr (Nat.le_refl 120))

/-- The message pointer of a handle is not the handle block. -/
theorem gzrp_msg_ne_gz {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw) :
    ∀ mb, readField? tags m (.ptr gw.gzBid 0) "gz_state" "msg" = some (.ptr mb 0) → mb ≠ gw.gzBid := by
  intro mb hmf he
  have hnd := hinv.1
  rcases hinv with ⟨_, _, _, hmsg, _⟩
  cases hm : gw.msg? with
  | none => rw [hm] at hmsg; rw [hmsg] at hmf; cases hmf
  | some mb' =>
    rw [hm] at hmsg
    obtain ⟨_, _, _, hmf'⟩ := hmsg
    rw [hmf'] at hmf; injection hmf with e; injection e with e; subst e; subst he
    simp only [GzWitness.ownedList, hm] at hnd
    exact (List.nodup_cons.mp hnd).1 (by simp)

/-- One more read step (no extra writes, same OS state) keeps a reached state. -/
theorem gzrp_USt_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {m2 : Mem} {gw2 : GzWitness}
    (hgw : GzStateInv prog.tags gEnv m gw) (St : GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1)
    (F : FrozenGzReadStepPost prog gEnv m0 os0 m1 os1 gw1 (fun _ => False) m2 os1 gw2)
    (hinv : GzStateInv prog.tags gEnv m2 gw2) :
    GzrpUSt prog gEnv m0 os0 m os gw m2 os1 gw2 := by
  obtain ⟨_, F1, _, hg, hb1, hb2⟩ := St
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hgw.owned_heap b hb; rw [h1]; rfl
  exact ⟨gzr_stepPre_of_post F.1, frozenGzReadStepPost_trans hown F1 F, hinv, F.1.2.2.1.trans hg, hb1, hb2⟩

theorem gzrp_ungetc_full {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cE : CallContract}
    (hcE : contracts "gz_error" = some cE) (hsymE : cE.sym = "gz_error") (hretE : cE.retTy = .void)
    (hptE : cE.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hvaE : cE.variadic = false)
    (HE : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 m1 os1 args →
      cE.pre m1 os1 args ∧ ∀ rv m2 os2, cE.post m1 os1 args rv m2 os2 → GzErrorCorePost prog gEnv m0 os0 m1 os1 args rv m2 os2) :
    GzrpUngetcFullHyp prog gEnv m0 os0 strict contracts := by
  intro m os cb gw K m1 os1 gw1 hc0 hgw hmode St hbud sz hsz hsz0 hhv hsk hk
  have hg1 : gw1.gzBid = gw.gzBid := St.2.2.2.1
  obtain ⟨hblk, hpath, ⟨err, herr⟩, _, _⟩ := gzrp_ungetc_fields St.2.2.1
  rw [hg1] at hblk hpath herr
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨he1, he2, herv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl herr
  have hsat := (gzState_to_structAt_empty h hblk hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) herv
  have HG : ∀ K' : ContPost, (∀ m'' gw3, GzrpUSt prog gEnv m0 os0 m os gw m'' os1 gw3 →
      readIntField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
      K'.normal { regs := gzrpURegs gw.gzBid (.int .i32 cb), stack := [], mem := m'', os := os1 }) →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K'
        { regs := gzrpURegs gw.gzBid (.int .i32 cb), stack := [], mem := m1, os := os1 }
        (.expr ((CExpr.var "gz_error").call [CExpr.var "state", (CExpr.unary UnOp.neg (CExpr.lit 3)).paren,
          CExpr.strLit "out of room to push characters"])) := by
    intro K' HK
    rw [vcStmtGen_expr_mk]
    unfold vcExprDiscard
    unfold vcExprR
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
    simp only [CTy.unqual]
    rw [hcE]
    refine ⟨hsymE, by rw [hretE]; rfl, by rw [hptE], by rw [hvaE]; rfl, ?_⟩
    unfold vcCallArgs
    unfold vcExprR; dsimp only [gzrpURegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
      ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    unfold vcCallArgs
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
    unfold vcCallArgs
    rw [vcExprR_strLit_mk]
    refine ⟨by decide, fun sb hle base => ?_⟩
    unfold vcCallArgs
    simp only [List.nil_append, List.cons_append, CTy.decay]
    rw [hptE, hvaE]; erw [gzrp_coerce_gz_error_m3]
    dsimp only
    obtain ⟨hro, hcs⟩ := gzra_strLit_alloc (s := "out of room to push characters") (by decide) (by decide)
      (base := base) hle (by decide)
    have hpreE := gzErrorCorePre_after_strLit
      (gzErrorCorePre_of_inv (BitVec.ofInt 32 (-3)) St.1.1 St.1.2.1 St.1.2.2.2.1) hro (m1.fresh sb hle) hcs
    rw [hg1] at hpreE
    obtain ⟨hp2, hk2⟩ := HE _ _ _ hbud hpreE
    refine ⟨hp2, fun rv2 m'' os'' hpo2 => ?_⟩
    try dsimp only
    have hpoE := hk2 rv2 m'' os'' hpo2
    rw [← hg1] at hpoE
    have hgzmem : gw1.gzBid ∈ gw1.ownedList := by simp [GzWitness.ownedList]
    obtain ⟨gzb, hgzb, _⟩ := St.2.2.1.owned_heap _ hgzmem
    have hS := hro.2.1 gw1.gzBid (lt_nextBlock_of_some hgzb)
    have hne : gw1.gzBid ≠ os1.errnoBlk := by
      rw [St.1.1.2.2.errnoBlkEq]; exact (St.1.2.2.2.1 _ hgzmem).2
    have e := gzrp_errCore_skip_eq h hpoE (hS.trans hgzb) hne
      (fun mb hmb => gzrp_msg_ne_gz St.2.2.1 mb ((readField?_congr_block prog.tags hS).symm.trans hmb))
    have hskm : readIntField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 := by
      have hsk' := hsk
      rw [← hg1] at hsk' ⊢
      unfold readIntField? at hsk' ⊢
      rw [e, readField?_congr_block prog.tags hS]; exact hsk'
    obtain ⟨gw3, hos, F, hp, hh⟩ := gzra_gzErrorStr_step h (s := "out of room to push characters") (by decide)
      (by decide) (ev := BitVec.ofInt 32 (-3)) (by decide) St.1 (by decide) sb hle base hpoE
    subst hos
    exact HK m'' gw3 (gzrp_USt_step hgw St F (GzStateInvBase.tighten St.2.2.1 F.1.2.2.2.2.1 hp hh)) hskm
  have HRet : ∀ (K' : ContPost) m'' gw3, GzrpUSt prog gEnv m0 os0 m os gw m'' os1 gw3 →
      readIntField? prog.tags m'' (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 → K'.onReturn = K.onReturn →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K'
        { regs := gzrpURegs gw.gzBid (.int .i32 cb), stack := [], mem := m'', os := os1 }
        [.returnStmt (some (CExpr.unary UnOp.neg (CExpr.lit 1)))] := fun K' m'' gw3 St3 hsk3 hK' => by
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    simp only [SymState.exitFn_of_stack_nil]
    rw [hK', hk]
    exact gzrp_ungetc_retSt hgw hmode St3 _ (fun _ => gzrp_rest_of_skip0 hsk3)
  unfold gzrpUThn7 gzrpUngetcTail
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzungetc, gzrpUCfg]
  simp only [List.drop]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_i32_eq ?_
  rw [gzra_toInt32 he1 he2]
  have h0 : (BitVec.ofInt 32 0).toInt = 0 := by decide
  have h5 : (BitVec.ofInt 32 (-5)).toInt = -5 := by decide
  rw [h0]
  refine gzra_vcBranch_ite (fun c1 => ?_) (fun c1 => ?_)
  · exact vcBranch_int_ne_zero (by decide) (HG _ (fun m'' gw3 St3 hs3 => by refine HRet _ m'' gw3 St3 hs3 ?_; rfl))
  · rw [vcExprR_binary_mk]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
    refine vcBinary_i32_eq ?_
    rw [gzra_toInt32 he1 he2, h5]
    refine gzra_vcBranch_ite (fun c2 => ?_) (fun c2 => ?_)
    · exact vcBranch_int_ne_zero (by decide) (HG _ (fun m'' gw3 St3 hs3 => by refine HRet _ m'' gw3 St3 hs3 ?_; rfl))
    · exact vcBranch_int_eq_zero rfl (by refine HRet _ m1 gw1 St hsk ?_; rfl)

end Zlib.Proof.GzreadPub
