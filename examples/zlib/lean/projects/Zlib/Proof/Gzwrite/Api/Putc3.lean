import Zlib.Proof.Gzwrite.Api.Putc2

/-! # `gzputc` prefix proof (`Zlib.Proof.GzwriteApiPutc3`) -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzwaPutcBufTy : CTy := (CTy.int .u8).array (some 1)

abbrev gzwaPutcRegsH (gz : BlockId) (c : BitVec 32) (hv : Val) : RegEnv :=
  [("strm", .ptr gz 136, gzwStrmTy), ("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)),
    ("have", hv, .int .u32), ("c", .int .i32 c, .int .i32),
    ("file", .ptr gz 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))]

abbrev gzwaPutcRegs (gz : BlockId) (c : BitVec 32) : RegEnv := gzwaPutcRegsH gz c .undef

/-- Statements 10.. of the annotated `gzputc` body (the `size` block, `buf[0] = c`, `gz_write`, the returns). -/
def gzwaPutcTail : List AnnStmt :=
  match annotateCStmt gzwaPutcCfg gzwriteTU_fn_gzputc.body with
  | .block ss => ss.drop 10
  | _ => []

/-- Named continuation: `gzputc` after the `gz_zero` test, from a coherent write step of the allocated memory. -/
def GzwaPutcSzHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (c : BitVec 32) (k : ContPost) (bid : BlockId) (mA : Mem)
    (m4 : Mem) (os4 : OSState) (gw4 : GzWitness),
    GzwaPre prog gEnv m0 os0 0 GzwaExtraI32 m os [.ptr gw.gzBid 0, .int .i32 c] →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzputc (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [.ptr gw.gzBid 0, .int .i32 c]).onReturn →
    StackSlotExt [bid] m mA → GzStateInv prog.tags gEnv mA gw →
    (∃ blk, mA.blocks bid = some blk ∧ blk.kind = .stack ∧ blk.perm = .rw ∧ 1 ≤ blk.size) →
    FrozenGzWriteStepPost prog gEnv m0 os0 mA os gw m4 os4 gw4 →
    readIntField? prog.tags m4 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    GzwaRest prog.tags m4 gw.gzBid →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaPutcRegs gw.gzBid c, stack := [("buf", bid, gzwaPutcBufTy)], mem := m4, os := os4 } gzwaPutcTail

theorem gzwa_assign_state_stk {strict : Bool} {prog : Prog} {cfg : PointerConfig}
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

theorem gzwa_putc_rest {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    {contracts : ContractEnv}
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (hctr : contracts "gz_zero" = some Zc.spec.toCallContract) (HZr : GzwaZeroRestHyp prog gEnv m0 os0)
    (HS : GzwaPutcSzHyp prog gEnv m0 os0 contracts) :
    GzwaPutcRestHyp prog gEnv m0 os0 contracts := by
  intro m os file c k bid hle base hba hpre hk
  have hslotA := gzwa_stackSlotExt_allocAt (init := fun _ => .undef) hle (gzwa_putc_sz prog.tags)
    (gzwa_putc_al prog.tags) hba
  have hpreA := gzwaPre_mono (fun _ _ _ _ hx => hx) hslotA hpre
  have hfn_ne : file ≠ .undef := by
    obtain ⟨_, file', hfile, hcase⟩ := hpre
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hfile; subst hfile
    rcases hcase with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact Val.noConfusion
  dsimp only [gzwaPutcRest, gzwaPutcCfg, gzwriteTU_fn_gzputc, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  simp only [List.elem, List.contains, BEq.beq, String.reduceEq, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, contPost_normal_mk, vcExprR_binary_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
    decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
    vcVarCont_some, isScalarPlaceTy_typedef, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨hfn_ne, ?_⟩
  rw [vcExprR_lit_mk]
  obtain ⟨hlibA, file', hfile, hcase⟩ := hpreA
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hfile; subst hfile
  rcases hcase with ⟨rfl, _⟩ | ⟨gw, rfl, hinvA, hfreshA, hstrvA, _, _, hrestA⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_)
    unfold vcStmtGen
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    dsimp only [SymState.exitFn, List.map]
    exact gzwa_putc_ret hpre hk hslotA ⟨⟨_, rfl⟩, Or.inl ⟨OSLocalEffect.refl _ os, rfl⟩⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    refine gzwa_assign_state_stk rfl rfl ?_
    simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcDiscardAssignVarCont_some, vcExprR_addrOf_mk, vcExprL_paren_mk, vcExprL_arrow_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    dsimp only [CTy.decay, CTy.unqual]
    rw [fieldLayout?_gzStateAnon_of_field h (by gz_schema_field_tac : gzStateSchema.field? "strm" = some _)]
    dsimp only
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
      ite_bool_false, ↓reduceIte, Sem.assignOpToBin?]
    refine ⟨rfl, ?_⟩
    rw [vcCast_ptr]
    have hpc : vcPureCast? gzwStrmTy
        (Val.ptr gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) =
        some (Val.ptr gw.gzBid (Int64.ofInt (Int64.toInt 0 + ((136 : Nat) : Int)))) := rfl
    rw [hpc]
    dsimp only
    refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
    rw [vcBindVal_ptr]
    intro off' hoff'
    subst hoff'
    simp only [string_beq_eq_decide, decide_true, ↓reduceIte, RegEnv.set]
    rw [vcStmtListGen_cons_mk]
    refine gzwa_modeTest h rfl hinvA ?_ (fun hmode _ => ?_)
    · unfold vcStmtGen
      refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
      dsimp only [SymState.exitFn, List.map]
      exact gzwa_putc_ret hpre hk hslotA ⟨⟨_, rfl⟩, Or.inl ⟨OSLocalEffect.refl _ os, rfl⟩⟩
    · refine gzwa_errOk h userExt hlu_e rfl rfl hlibA hinvA hfreshA hstrvA hmode (fun m3 hlib3 F he _ hR3 => ?_)
      refine gzwa_zeroIf h Zc hctr HZr rfl rfl F (fun k' hk' m4 os4 gw4 F4 hR34 _ => ?_) (fun m4 os4 gw4 F4 _ hsk4 hR34 _ => ?_)
      · unfold vcStmtGen
        refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
        dsimp only [SymState.exitFn, List.map]
        rw [hk']
        exact gzwa_putc_ret hpre hk hslotA ⟨⟨_, rfl⟩, Or.inr ⟨gw.gzBid, rfl, fun gw0 hb0 hi0 => by
          cases gzWitness_eq_of_inv hb0 hi0 hinvA; exact ⟨_, F4, hR34 (hR3 hrestA)⟩⟩⟩
      · exact HS m os gw c k bid _ m4 os4 gw4 hpre hk hslotA hinvA
          ⟨_, allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _, rfl, rfl, Nat.le_max_left _ _⟩ F4 hsk4 (hR34 (hR3 hrestA))

end Zlib.Proof.GzwriteApi
