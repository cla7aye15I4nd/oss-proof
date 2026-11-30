import Zlib.Proof.Gzread.Rd.Skip.Eof3

/-! # `gz_skip`, `eof` arm: the whole block (`Zlib.Proof.GzreadRdSkipEof4`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_coerceCallArgs_gz_error5 {m : Mem} (gzBid sb : BlockId) {stateTy : CTy} :
    Sem.coerceCallArgs m (Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) false
      [(.ptr gzBid 0, stateTy), (.int .i32 (BitVec.ofInt 32 (-5)), .int .i32), (.ptr sb 0, .ptr (.const_ (.int .i8)))] =
      some [.ptr gzBid 0, .int .i32 (BitVec.ofInt 32 (-5)), .ptr sb 0] := by
  dsimp only [Zlib.Gzlib.gzlibTU_fn_gz_error, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum,
    Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl

/-- The `eof && avail_in == 0` arm. -/
theorem gzrd_skip_eofArm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c3 : CallContract} {m : Mem} {os : OSState} {gw gw1 : GzWitness}
    {m1 : Mem} {os1 : OSState} {n : Nat}
    (hc3 : contracts "gz_error" = some c3) (hsym3 : c3.sym = "gz_error") (hret3 : c3.retTy = .void)
    (hpt3 : c3.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva3 : c3.variadic = false)
    (HC3 : ∀ mS args, GzErrorCorePre prog gEnv m0 os0 mS os1 args →
      c3.pre mS os1 args ∧ ∀ rv m'' os'', c3.post mS os1 args rv m'' os'' →
        GzErrorCorePost prog gEnv m0 os0 mS os1 args rv m'' os'')
    (hst0 : GzReadStepPre prog gEnv m0 os0 m os gw)
    (I : GzrdSkipInv prog gEnv m0 os0 m os gw m1 os1 gw1) (hgz : gw1.gzBid = gw.gzBid) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
      (gzrdSkipIterK strict prog contracts gEnv m0 os0
        (fnEntryPost gzreadTU_fn_gz_skip (FrozenGzSkipPostCohSz prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
        { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m, os := os } n)
      { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m1, os := os1 } gzrdSkipEofBlk := by
  have S1 := I.1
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
  have HT : ∀ mA gwA, GzrdSkipInv prog gEnv m0 os0 m os gw mA os1 gwA → gwA.gzBid = gw.gzBid →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
        { normal := fun s' => (gzrdSkipIterK strict prog contracts gEnv m0 os0
            (fnEntryPost gzreadTU_fn_gz_skip (FrozenGzSkipPostCohSz prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
            { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m, os := os } n).normal (s'.exitBlock 1 0)
          onBreak := fun s' => (gzrdSkipIterK strict prog contracts gEnv m0 os0
            (fnEntryPost gzreadTU_fn_gz_skip (FrozenGzSkipPostCohSz prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
            { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m, os := os } n).onBreak (s'.exitBlock 1 0)
          onContinue := fun s' => (gzrdSkipIterK strict prog contracts gEnv m0 os0
            (fnEntryPost gzreadTU_fn_gz_skip (FrozenGzSkipPostCohSz prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
            { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m, os := os } n).onContinue (s'.exitBlock 1 0)
          onReturn := (gzrdSkipIterK strict prog contracts gEnv m0 os0
            (fnEntryPost gzreadTU_fn_gz_skip (FrozenGzSkipPostCohSz prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
            { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m, os := os } n).onReturn
          onGoto := fun lbl s' => (gzrdSkipIterK strict prog contracts gEnv m0 os0
            (fnEntryPost gzreadTU_fn_gz_skip (FrozenGzSkipPostCohSz prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
            { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m, os := os } n).onGoto lbl (s'.exitBlock 1 0) }
        { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := mA, os := os1 } gzrdEofTail := by
    intro mA gwA IA hgA
    refine gzrd_skip_eofTail h hst0 IA hgA (fun mC IC hskC => ?_)
    show gzrdSkipAfter strict prog contracts gEnv _
      ((({ regs := gzrdSkipRegs gw.gzBid, stack := [], mem := mC, os := os1 } : SymState).exitBlock 1 0).exitBlock 1 0)
    rw [gzrd_exitBlock1, gzrd_exitBlock1]
    exact gzrd_skipAfter_ret0 (gzrd_skipPostSz_of_inv hst0 IC (Or.inl (by decide)) (fun _ => by rw [hgA]; exact hskC)
      (fun h => absurd h (by decide)))
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  refine vcStmt_if_logAnd_pure (P := decide (how = 2)) (Q := decide (err = 0)) ?_ (fun _ => ?_) (fun _ _ => ?_)
    (fun _ => HT m1 gw1 I hgz)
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
    unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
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
      (gzErrorCorePre_of_inv (BitVec.ofInt 32 (-5)) S1.1 S1.2.1 S1.2.2.2.1) hro (m1.fresh sb hle) hcs
    rw [hgz] at hpreE
    obtain ⟨hp2, hk2⟩ := HC3 _ _ hpreE
    refine ⟨hp2, fun rv2 m'' os'' hpo2 => ?_⟩
    try dsimp only
    have hpoE := hk2 rv2 m'' os'' hpo2
    rw [← hgz] at hpoE
    obtain ⟨gw3, hos, I3, hgz3⟩ := gzrd_skipInv_gzError h hst0 I (by decide) sb hle base hpoE
    subst hos
    exact HT m'' gw3 I3 (hgz3.trans hgz)

end Zlib.Proof.GzreadRd
