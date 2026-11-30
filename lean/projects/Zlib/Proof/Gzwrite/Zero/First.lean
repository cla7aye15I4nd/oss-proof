import Zlib.Proof.Gzwrite.Zero.N

/-! # `gz_zero`, loop body statement 2: `if (first) { memset(state->in, 0, n); first = 0; }`
(`Zlib.Proof.GzwriteZeroFirst`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem coerceCallArgs_memset_w (m : Mem) (b : BlockId) (off : Int64) (g : BitVec IntKind.u32.bits) (pty t2 t3 : CTy)
    (ht2 : t2 = .int .i32) (ht3 : t3 = .int .u32) :
    Sem.coerceCallArgs m [.ptr .void, .int .i32, .int .u64] false
      [(.ptr b off, pty), (Sem.ofIntCast .i32 0, t2), (.int .u32 g, t3)] =
      some [.ptr b off, .int .i32 (BitVec.ofInt 32 0), .int .u64 (BitVec.ofInt 64 (g.toNat : Int))] := by
  subst ht2 ht3
  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, Sem.ofIntCast,
    IntKind.signed, guard]
  try exact ⟨rfl, rfl⟩
  try rfl

theorem gzZero_first {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) (hgl : ∀ i, cfg.gotoLoops i = none)
    {A : LoopAnn} (hl0 : cfg.loops 0 = some A)
    {contracts : ContractEnv} {c : CallContract}
    (hc : contracts "memset" = some c) (hsym : c.sym = "memset") (hret : c.retTy = .ptr .void)
    (hpt : c.paramTys = [.ptr .void, .int .i32, .int .u64]) (hva : c.variadic = false)
    (hpre : c.pre = MemsetPre) (hpost : c.post = MemsetPost)
    {K : ContPost} {gz : BlockId} {m : Mem} {os : OSState} {nb : BitVec 32} {rv : Val} {f : BitVec 32}
    {vals : FieldVals} {ib : BlockId}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hvi : vals "in" = some (.ptr ib 0))
    (H0 : f = 0 → vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzZeroRegsV gz (.int .u32 nb) rv (.int .i32 f), stack := [], mem := m, os := os }
        ((gzZeroIterList cfg).drop 2))
    (H1 : f ≠ 0 →
      MemsetPre m os [.ptr ib 0, .int .i32 (BitVec.ofInt 32 0), .int .u64 (BitVec.ofInt 64 (nb.toNat : Int))] ∧
      ∀ rv' m' os', MemsetPost m os [.ptr ib 0, .int .i32 (BitVec.ofInt 32 0), .int .u64 (BitVec.ofInt 64 (nb.toNat : Int))]
          rv' m' os' →
        vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
          { regs := gzZeroRegsV gz (.int .u32 nb) rv (.int .i32 0), stack := [], mem := m', os := os' }
          ((gzZeroIterList cfg).drop 2)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzZeroRegsV gz (.int .u32 nb) rv (.int .i32 f), stack := [], mem := m, os := os }
      ((gzZeroIterList cfg).drop 1) := by
  unfold gzZeroIterList gzZeroIterBody gzZeroBodyList at H0 H1 ⊢
  dsimp only [gzwriteTU_fn_gz_zero, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at H0 H1 ⊢
  simp only [List.drop, hjoins, hgl, hl0] at H0 H1 ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzZeroRegsV]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  by_cases hf : f = 0
  · subst hf; exact vcBranch_int_eq_zero rfl (H0 rfl)
  refine vcBranch_int_ne_zero hf ?_
  obtain ⟨Hpre, Hpost⟩ := H1 hf
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_memset ?_
  simp only [CTy.unqual]
  rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  unfold vcCallArgs
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
    (by decide) (fun _ hp => by cases hp) hvi ?_
  unfold vcCallArgs
  rw [vcExprR_lit_mk]
  unfold vcCallArgs
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  simp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt, hva]; erw [coerceCallArgs_memset_w m ib 0 nb _ _ _ rfl rfl]
  dsimp only
  rw [hpre, hpost]
  refine ⟨Hpre, fun rv' m' os' hpo => ?_⟩
  try dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_lit_mk]
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte, Sem.assignOpToBin?, RegEnv.set]
  refine ⟨rfl, vcCast_int rfl ⟨vst_int _, fun bv hbv => ?_⟩⟩
  subst hbv
  try dsimp only
  simp only [symState_exitBlock_mk, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
  exact Hpost rv' m' os' hpo

end Zlib.Proof
