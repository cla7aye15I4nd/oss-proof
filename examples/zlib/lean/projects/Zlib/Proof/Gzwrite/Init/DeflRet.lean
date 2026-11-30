import Zlib.Proof.Gzwrite.Init.OutFail
import Zlib.Proof.Gzwrite.Init.DirWire
import Zlib.Proof.Gzwrite.Comp.FlushIf

/-! # `gz_init`: `if (ret != Z_OK) { free(state->out); free(state->in); gz_error(...); return -1; }`
(`Zlib.Proof.GzwriteInitDeflRet`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzInitRegsR (gz : BlockId) (rv : Val) : RegEnv :=
  [("strm", .ptr gz 136, gzwStrmTy), ("ret", rv, .int .i32), ("state", .ptr gz 0, gzwStateTy)]

theorem gzInitRegs_set_ret (gz : BlockId) (r : BitVec 32) :
    (gzInitRegs gz).set "ret" (.int .i32 r) (.int .i32) = gzInitRegsR gz (.int .i32 r) := by
  simp [RegEnv.set]

/-- `gz_error(state, Z_MEM_ERROR, "out of memory"); return -1;` for any `ret` register value. -/
theorem gzw_errRet_gen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler}
    {D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2PostW prog gEnv m0 os0)}
    {kk : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {rv0 : Val}
    (H : ∀ (sb : BlockId) (hle : m.nextBlock ≤ sb) (base : UInt64),
      GzErrorCorePre prog gEnv m0 os0 (gzwOomMem m sb hle base) os
        [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] ∧
      ∀ rv m2 os2, GzErrorCorePost prog gEnv m0 os0 (gzwOomMem m sb hle base) os
        [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] rv m2 os2 →
        kk.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m2 os2) :
    vcStmtListGen true prog zlibPointerConfig (gzInitSpecs h userExt D).toContracts gEnv (.int .i32) kk
      { regs := gzInitRegsR gz rv0, stack := [], mem := m, os := os } gzInitOutFailTail := by
  have hctr : (gzInitSpecs h userExt D).toContracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract := rfl
  dsimp only [gzInitOutFailTail, gzInitOutFail, gzInitDirList, gzInitDirBlock, gzInitBodyList, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, gzwriteTU_fn_gz_init]
  simp only [List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  dsimp only [CTy.unqual, fnDefSig]
  rw [hctr]
  dsimp only [CallSpec.toCallContract]
  refine ⟨(gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq.symm,
    by rw [(gz_errorCoreSpec h userExt).paramTys_eq], (gz_errorCoreSpec h userExt).variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzInitRegsR]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
  rw [vcCallArgs_cons_mk, vcExprR_strLit_mk]
  unfold vcStrLit
  refine ⟨by decide, fun sb hle base => ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [coerceCallArgs_gz_error_mem h userExt gz sb]
  dsimp only
  rw [(gz_errorCoreSpec h userExt).pre_eq]
  obtain ⟨Hpre, Hpost⟩ := H sb hle base
  refine ⟨Hpre, fun rv m2 os2 hpo => ?_⟩
  rw [(gz_errorCoreSpec h userExt).post_eq] at hpo
  try dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  refine vcReturn_int rfl ?_
  dsimp only [SymState.exitFn, freeStack_nil]
  exact Hpost rv m2 os2 hpo

end Zlib.Proof

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

theorem gzw_coerce_free (m : Mem) (b : BlockId) :
    Sem.coerceCallArgs m [.ptr .void] false [(.ptr b 0, (CTy.int IntKind.u8).ptr)] = some [.ptr b 0] := by
  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, guard]

/-- `if (ret != Z_OK) { free(state->out); free(state->in); gz_error(...); return -1; }` and the dir-block exit. -/
theorem gzInit_deflRet {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler}
    (D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (DeflateInit2PostW prog gEnv m0 os0))
    {kk : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {r : BitVec 32} {vals : FieldVals} {ob ib : BlockId}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals)
    (hvo : vals "out" = some (.ptr ob 0)) (hvi : vals "in" = some (.ptr ib 0))
    (H0 : r = 0 → kk.normal { regs := gzInitRegsR gz (.int .i32 r), stack := [], mem := m, os := os })
    (H1 : r ≠ 0 → (∃ bo, m.blocks ob = some bo ∧ bo.kind = .heap) ∧
      ∀ rv m7 os7, C99.Proof.VCGen.FreePost m os [.ptr ob 0] rv m7 os7 →
        (∃ bi, m7.blocks ib = some bi ∧ bi.kind = .heap) ∧ m7.blocks gz = m.blocks gz ∧
        ∀ rv' m8 os8, C99.Proof.VCGen.FreePost m7 os7 [.ptr ib 0] rv' m8 os8 →
          ∀ (sb : BlockId) (hle : m8.nextBlock ≤ sb) (base : UInt64),
            GzErrorCorePre prog gEnv m0 os0 (gzwOomMem m8 sb hle base) os8
              [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] ∧
            ∀ rv2 m2 os2, GzErrorCorePost prog gEnv m0 os0 (gzwOomMem m8 sb hle base) os8
              [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] rv2 m2 os2 →
              kk.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m2 os2) :
    vcStmtListGen true prog zlibPointerConfig (gzInitSpecs h userExt D).toContracts gEnv (.int .i32) (gzwDirK kk)
      { regs := gzInitRegsR gz (.int .i32 r), stack := [], mem := m, os := os } (gzInitDirList.drop 6) := by
  obtain ⟨cF, hcF, hsF, hrF, hpF, hvF, hpreF, hpostF⟩ : ∃ c : CallContract,
      (gzInitSpecs h userExt D).toContracts "free" = some c ∧ c.sym = "free" ∧ c.retTy = .void ∧
      c.paramTys = [.ptr .void] ∧ c.variadic = false ∧ c.pre = C99.Proof.VCGen.FreePre ∧ c.post = C99.Proof.VCGen.FreePost :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [gzInitDirList, gzInitDirBlock, gzInitBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    gzwriteTU_fn_gz_init]
  simp only [List.drop]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzInitRegsR]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  refine vcBinary_i32_cmpne_w (Or.inl rfl) ?_
  refine vcBranch_ite_i32 (fun hne => ?_) (fun hne => ?_)
  · have hr : r ≠ BitVec.ofInt 32 0 := (cmpOrd_ne_toInt _ _).mp hne
    obtain ⟨⟨bo, hbo, hbok⟩, Hf⟩ := H1 (by intro e; exact hr (by rw [e]; rfl))
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    unfold vcExprDiscard
    unfold vcExprR
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_free ?_
    simp only [CTy.unqual]; rw [hcF]
    refine ⟨hsF, hrF.symm, by rw [hpF], hvF.symm, ?_⟩
    rw [vcCallArgs_cons_mk]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
      (by decide) (fun _ hp => by cases hp) hvo ?_
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, CTy.decay]
    rw [hpF, hvF]
    erw [gzw_coerce_free]
    refine ⟨by rw [hpreF]; exact Or.inr ⟨ob, rfl, bo, hbo, hbok⟩, fun rv m7 os7 hpo7 => ?_⟩
    rw [hpostF] at hpo7
    obtain ⟨⟨bi, hbi, hbik⟩, hg7, Hf2⟩ := Hf rv m7 os7 hpo7
    have hsat7 := hsat.of_blocks_eq hg7
    try dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    unfold vcExprDiscard
    unfold vcExprR
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_free ?_
    simp only [CTy.unqual]; rw [hcF]
    refine ⟨hsF, hrF.symm, by rw [hpF], hvF.symm, ?_⟩
    rw [vcCallArgs_cons_mk]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat7 (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
      (by decide) (fun _ hp => by cases hp) hvi ?_
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, CTy.decay]
    rw [hpF, hvF]
    erw [gzw_coerce_free]
    refine ⟨by rw [hpreF]; exact Or.inr ⟨ib, rfl, bi, hbi, hbik⟩, fun rv' m8 os8 hpo8 => ?_⟩
    rw [hpostF] at hpo8
    try dsimp only
    exact gzw_errRet_gen h (D := D) (rv0 := .int .i32 r) (fun sb hle base => Hf2 rv' m8 os8 hpo8 sb hle base)
  · have hr : r = BitVec.ofInt 32 0 := Classical.byContradiction fun hc => hne ((cmpOrd_ne_toInt _ _).mpr hc)
    dsimp only [gzwDirK]
    simp only [symState_exitBlock_mk, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
    exact H0 (by rw [hr]; rfl)

end Zlib.Proof
