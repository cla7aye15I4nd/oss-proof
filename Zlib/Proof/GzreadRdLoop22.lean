import Zlib.Proof.GzreadRdLoop21

/-! # `gz_read` loop: the `eof && avail_in == 0` arm
`{ if (state->how == GZIP && state->err == Z_OK) gz_error(state, Z_BUF_ERROR, "unexpected end of file"); break; }`
(`Zlib.Proof.GzreadRdLoop22`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_exitBlock51 (gz : BlockId) (buf : Val) (len : BitVec 64) (got err : Val) (bid : BlockId) (m : Mem)
    (os : OSState) :
    ({ regs := gzrdReadRegs gz buf len got err, stack := [("n", bid, .int .u32)], mem := m, os := os } : SymState).exitBlock
      5 1 = { regs := gzrdReadRegs gz buf len got err, stack := [("n", bid, .int .u32)], mem := m, os := os } := by
  simp [SymState.exitBlock]

theorem gzrd_exitBlock51' (gz : BlockId) (buf : Val) (len : BitVec 64) (got err : Val) (bid : BlockId) (m : Mem)
    (os : OSState) :
    ({ regs := gzrdReadRegs gz buf len got err, stack := [("n", bid, .int .u32)], mem := m, os := os } : SymState).exitBlock
      (gzrdReadRegs gz buf len got err).length [("n", bid, CTy.int IntKind.u32)].length =
      { regs := gzrdReadRegs gz buf len got err, stack := [("n", bid, .int .u32)], mem := m, os := os } := by
  simp [SymState.exitBlock]

/-- A `break` out of the body at a state with exit facts. -/
theorem gzrd_break_exit {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {contracts : ContractEnv} (HX : GzrdReadExitObl strict prog contracts gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {bb : BlockId} {boff : Int64} {len : BitVec 64} {bid : BlockId}
    {mA m2 : Mem} {os2 : OSState} {gw2 : GzWitness}
    (E : GzrdReadEntry prog gEnv m0 os0 m os gw (.ptr bb boff) len bid mA m2 os2 gw2) {n : Nat}
    {gwX : GzWitness} {gotX lenX : BitVec 64} {boffX : Int64} {errX : BitVec 32} {mX : Mem} {osX : OSState}
    (HF : GzrdReadExitFacts prog gEnv m0 os0 bb boff len bid m2 os2 gw2 mX osX gwX gotX lenX boffX) :
    (gzrdBlk51 (gzrdReadLoopK strict prog contracts gEnv (gzrdReadInv strict prog gEnv m0 os0) (gzrdReadMeas prog)
        (gzrdKBlk5 (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCoh prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0, .ptr bb boff, .int .u64 len]))
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boff) len (.int .u64 0) (.int .i32 0),
          stack := [("n", bid, .int .u32)], mem := m2, os := os2 } n)).onBreak
      { regs := gzrdReadRegs gw.gzBid (.ptr bb boffX) lenX (.int .u64 gotX) (.int .i32 errX),
        stack := [("n", bid, .int .u32)], mem := mX, os := osX } := by
  dsimp only [gzrdBlk51, gzrdReadLoopK]
  rw [gzrd_exitBlock51]
  exact HX m os gw bb boff len bid mA m2 os2 gw2 E gwX gotX lenX boffX errX mX osX HF

theorem gzrd_read_eofArm {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {c3 : CallContract}
    (hc3 : contracts "gz_error" = some c3) (hsym3 : c3.sym = "gz_error") (hret3 : c3.retTy = .void)
    (hpt3 : c3.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva3 : c3.variadic = false)
    (HC3 : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 mS osS args →
      c3.pre mS osS args ∧ ∀ rv m'' os'', c3.post mS osS args rv m'' os'' →
        GzErrorCorePost prog gEnv m0 os0 mS osS args rv m'' os'')
    (HX : GzrdReadExitObl strict prog contracts gEnv m0 os0) :
    GzrdArmObl strict prog contracts gEnv m0 os0
      (fun mR gw1 _ => readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some 0 ∧
        (∃ e, readIntField? prog.tags mR (.ptr gw1.gzBid 0) "gz_state" "eof" = some e ∧ e ≠ 0) ∧
        readNatField? prog.tags mR (.ptr gw1.gzBid 136) "z_stream_s" "avail_in" = some 0) (gzrdEofArm :: gzrdAcct) := by
  intro m os gw bb boff len bid mA m2 os2 gw2 E hbud n gw1 got lenC boffC m1 os1 _ mR r hHR _ _ _ _ hgz hP
  have hb1 : strict = true → os1.readBudget.isSome = true := fun hs =>
    hHR.2.2.2.1 (E.2.2.2.2.2.2.2.2 (hbud hs))
  obtain ⟨hh0, _, _⟩ := hP
  have hown2 : ∀ b ∈ gw2.ownedList, (m2.blocks b).isSome = true := gzrd_own_isSome E.2.2.2.2.1
  have hT0 := gzrd_tight_of_have0 hHR.1 hHR.2.2.2.2.1 hh0
  -- the exit after `break`, from any state reached by the arm
  have HT : ∀ mX gwX, GzrdReadHead prog gEnv m0 os0 bb boff len bid m2 os2 gw2 mX os1 gwX got lenC boffC →
      (GzStateInv prog.tags gEnv m2 gw2 → GzStateInv prog.tags gEnv mX gwX) →
      (gzrdBlk51 (gzrdReadLoopK strict prog contracts gEnv (gzrdReadInv strict prog gEnv m0 os0) (gzrdReadMeas prog)
        (gzrdKBlk5 (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCoh prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0, .ptr bb boff, .int .u64 len]))
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boff) len (.int .u64 0) (.int .i32 0),
          stack := [("n", bid, .int .u32)], mem := m2, os := os2 } n)).onBreak
      { regs := gzrdReadRegs gw.gzBid (.ptr bb boffC) lenC (.int .u64 got) (.int .i32 0),
        stack := [("n", bid, .int .u32)], mem := mX, os := os1 } :=
    fun mX gwX HXh hT => gzrd_break_exit HX E (gzrd_exit_of_head HXh hT)
  have S1 := hHR.1
  obtain ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, _, _, _, _, _, _, _, _, err, _, _,
    f1, _, _, _, _, _, _, _, _, _, f11, _, _, _, _, _, _, _, _, _, _, _, _, hmr, _⟩ := S1.2.1
  rw [S1.2.2.1] at f1; cases f1
  obtain ⟨_, how, _, _, _, hhow, _⟩ := hmr rfl
  rw [hgz] at hgz_blk hpath_f hhow f11
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨hh1, hh2, hhrv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hhow
  obtain ⟨he1, he2, herv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11
  have hsat := ((gzState_to_structAt_empty h hgz_blk hpath_f).withField
      (by gz_schema_field_tac : gzStateSchema.field? "how" = some _) hhrv).withField
      (by gz_schema_field_tac : gzStateSchema.field? "err" = some _) herv
  have hhi : (BitVec.ofInt 32 how).toInt = how := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hei : (BitVec.ofInt 32 err).toInt = err := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [vcStmtListGen_cons_mk, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine vcStmt_if_logAnd_pure (P := decide (how = 2)) (Q := decide (err = 0)) ?_ (fun _ => ?_) (fun _ _ => ?_)
    (fun _ => ?_)
  · rw [vcExprR_binary_mk]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "how" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    refine vcBinary_i32_eq ?_
    rw [hhi, show (BitVec.ofInt 32 (Int.ofNat 2)).toInt = 2 by decide]; exact ⟨rfl, rfl⟩
  · rw [vcExprR_binary_mk]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    refine vcBinary_i32_eq ?_
    rw [hei, show (BitVec.ofInt 32 (Int.ofNat 0)).toInt = 0 by decide]; exact ⟨rfl, rfl⟩
  · rw [vcStmtGen_expr_mk]
    unfold vcExprDiscard
    unfold vcExprR
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
    simp only [CTy.unqual]
    rw [hc3]
    refine ⟨hsym3, by rw [hret3]; rfl, by rw [hpt3], by rw [hva3]; rfl, ?_⟩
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
    rw [hpt3, hva3]; erw [gzrd_coerceCallArgs_gz_error5]
    dsimp only
    obtain ⟨hro, hcs⟩ := gzrd_eofStr_alloc (base := base) hle (by decide)
    have hpreE := gzErrorCorePre_after_strLit
      (gzErrorCorePre_of_inv (BitVec.ofInt 32 (-5)) S1.1 S1.2.1 S1.2.2.2.1) hro (mR.fresh sb hle) hcs
    rw [hgz] at hpreE
    obtain ⟨hp2, hk2⟩ := HC3 _ _ _ hb1 hpreE
    refine ⟨hp2, fun rv2 m'' os'' hpo2 => ?_⟩
    try dsimp only
    have hpoE := hk2 rv2 m'' os'' hpo2
    rw [← hgz] at hpoE
    obtain ⟨gw3, hos, F, hp, hh⟩ := gzrd_gzError_step h S1 (by decide) sb hle base hpoE
    subst hos
    have hT3 : GzStateInv prog.tags gEnv m2 gw2 → GzStateInv prog.tags gEnv m'' gw3 := fun hi =>
      GzStateInvBase.tighten (hT0 hi) F.1.2.2.2.2.1 hp hh
    have H3 := gzrd_head_step hown2 hHR F (gzrd_stepPre_of_post F.1) (fun rb h => ⟨rb, h, Nat.le_refl _⟩) id
      (fun hi => Or.inl (hT3 hi))
    rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
    dsimp only
    rw [gzrd_exitBlock51']
    exact HT m'' gw3 H3 hT3
  · dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
    dsimp only
    rw [gzrd_exitBlock51']
    exact HT mR gw1 hHR hT0

end Zlib.Proof.GzreadRd
