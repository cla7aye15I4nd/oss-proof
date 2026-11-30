import Zlib.Proof.Gzwrite.Comp.DirWrite
import Zlib.Proof.Gzwrite.Errno

/-! # `gz_comp`, segment 3g: the direct-mode `writ < 0` block (`Zlib.Proof.GzwriteCompDirErr`)

`if (BLOCKED(errno)) state->again = 1; gz_error(state, Z_ERRNO, zstrerror()); return -1;`, reduced to the
`strerror` / `gz_error` pre/post at the (possibly `again`-updated) state. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The `gz_error(...); return -1;` tail of the error block. -/
theorem gzComp_errnoTail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {kk : ContPost} {c2 c3 : CallContract} {r : RegEnv} {gz : BlockId} {m : Mem}
    {os : OSState} {e : BitVec 32}
    (hstate : r.lookup "state" = some (.ptr gz 0, gzwStateTy))
    (hrs : r.lookup "strerror" = none) (hre : r.lookup "errno" = none) (hrg : r.lookup "gz_error" = none)
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (hc3 : contracts "strerror" = some c3) (hsym3 : c3.sym = "strerror") (hret3 : c3.retTy = .ptr (.int .i8))
    (hpt3 : c3.paramTys = [.int .i32]) (hva3 : c3.variadic = false)
    (hpre3 : c3.pre = StrerrorPre) (hpost3 : c3.post = StrerrorPost)
    (hblk : (m.blocks os0.errnoBlk).isSome = true)
    (hrd : Sem.readVal prog.tags m os0.errnoBlk 0 (.int .i32) = some (.int .i32 e))
    (hold : ∀ old, os.strerrorBlk = some old → ∃ sblk, m.blocks old = some sblk ∧ sblk.kind ≠ .stack)
    (H : ∀ sb m' os', StrerrorPost m os [.int .i32 e] (.ptr sb 0) m' os' →
      c2.pre m' os' [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] ∧
      ∀ rv2 m'' os'', c2.post m' os' [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] rv2 m'' os'' →
        kk.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m'' os'') :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
      { regs := r, stack := [], mem := m, os := os }
      [.expr ((CExpr.var "gz_error").call
        [CExpr.var "state", (CExpr.unary UnOp.neg (CExpr.lit 1)).paren, (CExpr.var "strerror").call [CExpr.var "errno"]]),
       .returnStmt (some (CExpr.unary UnOp.neg (CExpr.lit 1)))] := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base hrg rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  simp only [CTy.unqual]
  rw [hc2]
  refine ⟨hsym2, by rw [hret2]; rfl, by rw [hpt2], by rw [hva2]; rfl, ?_⟩
  unfold vcCallArgs
  unfold vcExprR; rw [hstate]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
  unfold vcCallArgs
  refine vcExprR_call_strerror_errno_w h hc3 hsym3 hret3 hpt3 hva3 hpre3 hpost3 hrs rfl hre rfl hblk
    (fun _ hp => by cases hp) hrd hold fun rv m' os' hpo => ?_
  have hpo0 := hpo
  obtain ⟨_, sb, _, _, hrv, _⟩ := hpo
  subst hrv
  unfold vcCallArgs
  simp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt2, hva2]; erw [coerceCallArgs_gz_error_ptr_w]
  dsimp only
  obtain ⟨hp2, hk2⟩ := H sb m' os' hpo0
  refine ⟨hp2, fun rv2 m'' os'' hpo2 => ?_⟩
  try dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  refine vcReturn_int rfl ?_
  dsimp only [SymState.exitFn, freeStack_nil]
  exact hk2 rv2 m'' os'' hpo2

/-- The direct-mode `writ < 0` block. -/
theorem gzComp_dirErrBlock {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) {A : LoopAnn} (hl0 : cfg.loops 0 = some A)
    {contracts : ContractEnv} {kk : ContPost} {c2 c3 : CallContract} {gz : BlockId} {flush : BitVec 32}
    {m : Mem} {os : OSState} {pb wb : BitVec 32} {e : BitVec 32} {hv ret : Val}
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (hc3 : contracts "strerror" = some c3) (hsym3 : c3.sym = "strerror") (hret3 : c3.retTy = .ptr (.int .i8))
    (hpt3 : c3.paramTys = [.int .i32]) (hva3 : c3.variadic = false)
    (hpre3 : c3.pre = StrerrorPre) (hpost3 : c3.post = StrerrorPost)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true FieldVals.empty)
    (hblk : (m.blocks os0.errnoBlk).isSome = true)
    (hrd : Sem.readVal prog.tags m os0.errnoBlk 0 (.int .i32) = some (.int .i32 e))
    (H : ∀ m1, ((¬ e.toInt = 35 ∧ m1 = m) ∨ (e.toInt = 35 ∧ MemMutRange m m1 gz 76 80 ∧
        readIntField? prog.tags m1 (.ptr gz 0) "gz_state" "again" = some 1)) →
      (m1.blocks os0.errnoBlk).isSome = true ∧
      Sem.readVal prog.tags m1 os0.errnoBlk 0 (.int .i32) = some (.int .i32 e) ∧
      (∀ old, os.strerrorBlk = some old → ∃ sblk, m1.blocks old = some sblk ∧ sblk.kind ≠ .stack) ∧
      ∀ sb m' os', StrerrorPost m1 os [.int .i32 e] (.ptr sb 0) m' os' →
        c2.pre m' os' [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] ∧
        ∀ rv2 m'' os'', c2.post m' os' [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-1)), .ptr sb 0] rv2 m'' os'' →
          kk.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m'' os'') :
    vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
      { regs := (gzCompRegsV gz flush (.int .u32 pb) hv (.int .i32 wb) ret), stack := [], mem := m, os := os }
      (gzCompDirErrBlock cfg) := by
  unfold gzCompDirErrBlock gzCompDirList gzCompDirBody gzCompDirBlock gzCompBodyList
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
  simp only [List.drop, hjoins, hl0]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_gzw_blocked h rfl rfl hblk hrd ?_
  have tail := fun m1 (hm1 : (¬ e.toInt = 35 ∧ m1 = m) ∨ (e.toInt = 35 ∧ MemMutRange m m1 gz 76 80 ∧
        readIntField? prog.tags m1 (.ptr gz 0) "gz_state" "again" = some 1)) =>
    let ⟨hb1, hr1, ho1, H1⟩ := H m1 hm1
    gzComp_errnoTail (kk := gzwKBlk kk 8)
      (r := gzCompRegsV gz flush (.int .u32 pb) hv (.int .i32 wb) ret) (os := os)
      h rfl rfl rfl rfl hc2 hsym2 hret2 hpt2 hva2 hc3 hsym3 hret3 hpt3 hva3 hpre3 hpost3 hb1 hr1 ho1 H1
  by_cases he : e.toInt = 35
  · simp only [he, ↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_gzState h rfl (by decide)
      (by gz_schema_field_tac : gzStateSchema.field? "again" = some _) (by decide) ?_
    rw [vcExprR_lit_mk]
    refine gzState_vc_write hsat (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)).1
      rfl rfl (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_int rfl ⟨vst_int _, fun m2 _ hsat2 hmut2 => ?_⟩
    have hr2 : readIntField? prog.tags m2 (.ptr gz 0) "gz_state" "again" = some 1 :=
      hsat2.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide)
    exact tail m2 (Or.inr ⟨he, hmut2, hr2⟩)
  · simp only [he, ↓reduceIte]
    exact vcBranch_int_eq_zero rfl (tail m (Or.inl ⟨he, rfl⟩))

end Zlib.Proof
