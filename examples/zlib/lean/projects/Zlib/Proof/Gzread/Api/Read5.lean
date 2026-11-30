import Zlib.Proof.Gzread.Api.Read4

/-! # `gzread`: the `(int)len < 0` block (`Zlib.Proof.GzreadApiRead5`)

`{ if (state->err == Z_OK || state->err == Z_BUF_ERROR) gz_error(state, Z_STREAM_ERROR, "request does not fit in an
int"); return -1; }`: `gzra_read_lenErr` proves `GzraReadLenErrHyp`. -/

namespace Zlib.Proof.GzreadApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore Zlib.Proof.GzreadRd
  Zlib.Proof.GzreadPub
set_option maxRecDepth 200000

theorem gzra_coerce_gz_error_m2 {m : Mem} (gzBid sb : BlockId) {stateTy : CTy} :
    Sem.coerceCallArgs m (Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) false
      [(.ptr gzBid 0, stateTy), (.int .i32 (BitVec.ofInt 32 (-2)), .int .i32), (.ptr sb 0, .ptr (.const_ (.int .i8)))] =
      some [.ptr gzBid 0, .int .i32 (BitVec.ofInt 32 (-2)), .ptr sb 0] := by
  dsimp only [Zlib.Gzlib.gzlibTU_fn_gz_error, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum,
    Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl

/-- A `gz_error` call (on a memory agreeing with `m1` on the handle block) keeps the read-side rest clause. -/
theorem gzra_rest_gzErrorVia {tP cX cI : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0)
    {m1 mS m3 : Mem} {osS os3 : OSState} {gz : BlockId} {gw3 : GzWitness} {ev : BitVec 32} {msgArg rv : Val}
    (hb1 : (m1.blocks gz).isSome = true) (hSb : mS.blocks gz = m1.blocks gz) (hne : gz ≠ osS.errnoBlk)
    (hpo : GzErrorCorePost prog gEnv m0 os0 mS osS [.ptr gz 0, .int .i32 ev, msgArg] rv m3 os3)
    (hinv3 : GzStateInvBase tP cX cI prog.tags gEnv m3 gw3) (hg3 : gw3.gzBid = gz) :
    GzReadRest prog.tags m1 gz → GzReadRest prog.tags m3 gz := fun hr => by
  obtain ⟨blk, hb⟩ := Option.isSome_iff_exists.mp hb1
  obtain ⟨blk3, hb3, _⟩ := hinv3.owned_heap gw3.gzBid (by simp [GzWitness.ownedList])
  rw [hg3] at hb3
  exact gzra_rest_gzError h hpo (hSb.trans hb) hne (by rw [hb3]; rfl) (hr.congr_block hSb)

/-- One more step without extra writes keeps a reached state. -/
theorem gzra_rdSt_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {X : BlockSet}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness}
    {m2 : Mem} {os2 : OSState} {gw2 : GzWitness}
    (hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true)
    (St : GzraRdStR prog gEnv m0 os0 X m os gw m1 os1 gw1)
    (F : FrozenGzReadStepPost prog gEnv m0 os0 m1 os1 gw1 (fun _ => False) m2 os2 gw2)
    (hinv2 : GzStateInv prog.tags gEnv m2 gw2)
    (hb1 : ∀ rb, os1.readBudget = some rb → ∃ rb', os2.readBudget = some rb' ∧ rb' ≤ rb)
    (hb2 : os1.readBudget.isSome = true → os2.readBudget.isSome = true)
    (hR : GzReadRest prog.tags m1 gw.gzBid → GzReadRest prog.tags m2 gw.gzBid) :
    GzraRdStR prog gEnv m0 os0 X m os gw m2 os2 gw2 :=
  ⟨gzrd_stepPre_of_post F.1,
    gzrd_frozenStep_mono (fun _ hb => hb.elim id False.elim) (gzrd_frozenStep_trans hown St.2.1 F), hinv2,
    F.1.2.2.1.trans St.2.2.2.1,
    fun rb h => let ⟨rb1, h1, l1⟩ := St.2.2.2.2.1 rb h; let ⟨rb2, h2, l2⟩ := hb1 rb1 h1; ⟨rb2, h2, Nat.le_trans l2 l1⟩,
    fun h => hb2 (St.2.2.2.2.2.1 h), fun hr => hR (St.2.2.2.2.2.2 hr)⟩

/-- `return -1;` from a reached state of `gzread`. -/
theorem gzra_read_retNeg1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {strict : Bool} {contracts : ContractEnv} {k : ContPost} {r : RegEnv}
    {m : Mem} {os : OSState} {buf : Val} {len : BitVec 32} {gw : GzWitness} {m1 : Mem} {os1 : OSState}
    {gw1 : GzWitness}
    (hgw : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (St : GzraRdStR prog gEnv m0 os0 (gzraBufSet m [.ptr gw.gzBid 0, buf, .int .u32 len] 1) m os gw m1 os1 gw1)
    (hk : k.onReturn = (fnEntryPost gzreadTU_fn_gzread (GzraPostWR gzraRetI32W 0 1 prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, buf, .int .u32 len]).onReturn) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := r, stack := [], mem := m1, os := os1 } (.returnStmt (some (CExpr.unary UnOp.neg (CExpr.lit 1)))) := by
  rw [vcStmtGen_returnStmt_some_mk]
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  refine vcReturn_i32 ?_
  rw [hk]
  simp only [SymState.exitFn_of_stack_nil]
  exact gzra_rdSt_ret hgw hmode rfl St _

theorem gzra_read_lenErr {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cE : CallContract}
    (hcE : contracts "gz_error" = some cE) (hsymE : cE.sym = "gz_error") (hretE : cE.retTy = .void)
    (hptE : cE.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hvaE : cE.variadic = false)
    (HE : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 m1 os1 args →
      cE.pre m1 os1 args ∧ ∀ rv m2 os2, cE.post m1 os1 args rv m2 os2 → GzErrorCorePost prog gEnv m0 os0 m1 os1 args rv m2 os2) :
    GzraReadLenErrHyp prog gEnv m0 os0 strict contracts := by
  intro m os buf len gw k m1 gw1 hgw hmode St hR hbud hk
  have St0 : GzraRdStR prog gEnv m0 os0 (gzraBufSet m [.ptr gw.gzBid 0, buf, .int .u32 len] 1) m os gw m1 os gw1 :=
    gzra_rdStR_of_USt St hR
  have hg1 : gw1.gzBid = gw.gzBid := St.2.2.2.1
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hgw.owned_heap b hb; rw [h1]; rfl
  obtain ⟨hblk, hpath, ⟨err, herr⟩, _, _⟩ := gzrp_ungetc_fields St.2.2.1
  rw [hg1] at hblk hpath herr
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨he1, he2, herv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl herr
  have hsat := (gzState_to_structAt_empty h hblk hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) herv
  -- the `gz_error` call with the literal, from `m1`
  have HG : ∀ K' : ContPost, (∀ m'' gw3,
      GzraRdStR prog gEnv m0 os0 (gzraBufSet m [.ptr gw.gzBid 0, buf, .int .u32 len] 1) m os gw m'' os gw3 →
      K'.normal { regs := gzraReadRegs gw.gzBid (.ptr gw.gzBid 0) buf len, stack := [], mem := m'', os := os }) →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K'
        { regs := gzraReadRegs gw.gzBid (.ptr gw.gzBid 0) buf len, stack := [], mem := m1, os := os }
        (.expr ((CExpr.var "gz_error").call [CExpr.var "state", (CExpr.unary UnOp.neg (CExpr.lit 2)).paren,
          CExpr.strLit "request does not fit in an int"])) := by
    intro K' HK
    rw [vcStmtGen_expr_mk]
    unfold vcExprDiscard
    unfold vcExprR
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
    simp only [CTy.unqual]
    rw [hcE]
    refine ⟨hsymE, by rw [hretE]; rfl, by rw [hptE], by rw [hvaE]; rfl, ?_⟩
    unfold vcCallArgs
    unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    unfold vcCallArgs
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
    unfold vcCallArgs
    rw [vcExprR_strLit_mk]
    refine ⟨by decide, fun sb hle base => ?_⟩
    unfold vcCallArgs
    simp only [List.nil_append, List.cons_append, CTy.decay]
    rw [hptE, hvaE]; erw [gzra_coerce_gz_error_m2]
    dsimp only
    obtain ⟨hro, hcs⟩ := gzra_strLit_alloc (s := "request does not fit in an int") (by decide) (by decide)
      (base := base) hle (by decide)
    have hpreE := gzErrorCorePre_after_strLit
      (gzErrorCorePre_of_inv (BitVec.ofInt 32 (-2)) St.1.1 St.1.2.1 St.1.2.2.2.1) hro (m1.fresh sb hle) hcs
    rw [hg1] at hpreE
    obtain ⟨hp2, hk2⟩ := HE _ _ _ hbud hpreE
    refine ⟨hp2, fun rv2 m'' os'' hpo2 => ?_⟩
    try dsimp only
    have hpoE := hk2 rv2 m'' os'' hpo2
    rw [← hg1] at hpoE
    obtain ⟨gw3, hos, F, hp, hh⟩ := gzra_gzErrorStr_step h (s := "request does not fit in an int") (by decide)
      (by decide) (ev := BitVec.ofInt 32 (-2)) (by decide) St.1 (by decide) sb hle base hpoE
    subst hos
    have St3 := gzra_rdSt_step hown St0 F (GzStateInvBase.tighten St.2.2.1 F.1.2.2.2.2.1 hp hh)
      (fun rb h => ⟨rb, h, Nat.le_refl _⟩) id
      (by
        rw [← hg1]
        obtain ⟨gb1, hgb1, _⟩ := St.2.2.1.owned_heap gw1.gzBid (by simp [GzWitness.ownedList])
        exact gzra_rest_gzErrorVia h (by rw [hgb1]; rfl) (hro.2.1 _ (lt_nextBlock_of_some hgb1))
          (by rw [St.1.1.2.2.errnoBlkEq]; exact (St.1.2.2.2.1 gw1.gzBid (by simp [GzWitness.ownedList])).2)
          hpoE F.1.2.2.2.2.1 F.1.2.2.1)
    exact HK m'' gw3 St3
  unfold gzraReadLenErrBlock gzraReadRest
  dsimp only [gzreadTU_fn_gzread, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.drop]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logOr_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_i32_eq ?_
  rw [gzra_toInt32 he1 he2]
  have h0 : (BitVec.ofInt 32 0).toInt = 0 := by decide
  have h5 : (BitVec.ofInt 32 (-5)).toInt = -5 := by decide
  rw [h0]
  have HRet : ∀ m'' gw3,
      GzraRdStR prog gEnv m0 os0 (gzraBufSet m [.ptr gw.gzBid 0, buf, .int .u32 len] 1) m os gw m'' os gw3 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        { normal := fun s' => k.normal (s'.exitBlock (gzraReadRegs gw.gzBid (.ptr gw.gzBid 0) buf len).length 0),
          onBreak := fun s' => k.onBreak (s'.exitBlock (gzraReadRegs gw.gzBid (.ptr gw.gzBid 0) buf len).length 0),
          onContinue := fun s' => k.onContinue (s'.exitBlock (gzraReadRegs gw.gzBid (.ptr gw.gzBid 0) buf len).length 0),
          onReturn := k.onReturn,
          onGoto := fun lbl s' => k.onGoto lbl (s'.exitBlock (gzraReadRegs gw.gzBid (.ptr gw.gzBid 0) buf len).length 0) }
        { regs := gzraReadRegs gw.gzBid (.ptr gw.gzBid 0) buf len, stack := [], mem := m'', os := os }
        [.returnStmt (some (CExpr.unary UnOp.neg (CExpr.lit 1)))] := fun m'' gw3 St3 => by
    rw [vcStmtListGen_singleton_mk]
    exact gzra_read_retNeg1 hgw hmode St3 hk
  refine gzra_vcBranch_ite (fun c1 => ?_) (fun c1 => ?_)
  · exact vcBranch_int_ne_zero (by decide) (HG _ (fun m'' gw3 St3 => HRet m'' gw3 St3))
  · rw [vcExprR_binary_mk]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
    refine vcBinary_i32_eq ?_
    rw [gzra_toInt32 he1 he2, h5]
    refine gzra_vcBranch_ite (fun c2 => ?_) (fun c2 => ?_)
    · exact vcBranch_int_ne_zero (by decide) (HG _ (fun m'' gw3 St3 => HRet m'' gw3 St3))
    · exact vcBranch_int_eq_zero rfl (HRet m1 gw1 St0)

end Zlib.Proof.GzreadApi
