import Zlib.Proof.Gzwrite.Comp.DirBody

/-! # `gz_comp`, segment 3d: `writ = (int)write(state->fd, strm->next_in, put); if (writ < 0) {...}`
(`Zlib.Proof.GzwriteCompDirWrite`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem coerceCallArgs_write_w (m : Mem) (fd : BitVec IntKind.i32.bits) (b : BlockId) (off : Int64)
    (g : BitVec IntKind.u32.bits) (t1 pty t3 : CTy) (ht1 : t1 = .int .i32) (ht3 : t3 = .int .u32) :
    Sem.coerceCallArgs m [.int .i32, .ptr (.const_ .void), .int .u64] false
      [(.int .i32 fd, t1), (.ptr b off, pty), (.int .u32 g, t3)] =
      some [.int .i32 fd, .ptr b off, .int .u64 (BitVec.ofInt 64 (g.toNat : Int))] := by
  subst ht1 ht3
  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, Sem.ofIntCast,
    IntKind.signed, guard]
  try rfl

theorem vcBranch_ite_i32 {c : Prop} [Decidable c] {T F : Prop} (ht : c → T) (hf : ¬ c → F) :
    vcBranch (.int .i32 (if c then (1 : BitVec IntKind.i32.bits) else 0)) T F := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact vcBranch_int_ne_zero (by decide) (ht hc)
  · simp only [hc, ↓reduceIte]; exact vcBranch_int_eq_zero rfl (hf hc)

theorem vcBinary_i32_lt0_w {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a : BitVec IntKind.i32.bits}
    {T F : Prop} (ht : a.toInt < 0 → T) (hf : ¬ a.toInt < 0 → F) :
    vcBinary cfg tags m .lt (.int .i32 a) (.int .i32) (Sem.ofIntCast .i32 0) (.int .i32)
      (fun v _ => vcBranch v T F) := by
  have hua : IntKind.i32.usualArith IntKind.i32 = .i32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, true_and]
  have h0 : (BitVec.ofInt 32 0).toInt = 0 := by decide
  have ha : (BitVec.ofInt 32 a.toInt).toInt = a.toInt := congrArg BitVec.toInt (BitVec.ofInt_toInt (x := a))
  have h0' : (BitVec.ofInt 32 (BitVec.ofInt 32 0).toInt).toInt = 0 := by decide
  simp only [Sem.cmpOrd, h0', decide_eq_true_eq]
  exact vcBranch_ite_i32 (fun hc => ht (by rw [← ha]; exact hc)) (fun hc => hf (by rw [← ha]; exact hc))

/-- The `writ < 0` error block. -/
def gzCompDirErrBlock (cfg : AnnConfig) : AnnStmt :=
  match (gzCompDirList cfg).drop 4 with
  | AnnStmt.ifStmt _ t _ :: _ => t
  | _ => .nop

theorem gzComp_dirWrite {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) {A : LoopAnn} (hl0 : cfg.loops 0 = some A)
    {contracts : ContractEnv} {c : CallContract}
    (hc : contracts "write" = some c) (hsym : c.sym = "write") (hret : c.retTy = .int .i64)
    (hpt : c.paramTys = [.int .i32, .ptr (.const_ .void), .int .u64]) (hva : c.variadic = false)
    (hpre : c.pre = WritePre) (hpost : c.post = WritePost)
    {K : ContPost} {gz : BlockId} {flush : BitVec 32} {m : Mem} {os : OSState}
    {pb : BitVec 32} (hpb30 : pb.toNat ≤ 2 ^ 30) {writ : Val} {vals vn : FieldVals} {fd : BitVec IntKind.i32.bits} {ib : BlockId} {io : Int64}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hvfd : vals "fd" = some (.int .i32 fd))
    (hstv : StructAt prog.tags m gz 136 zStreamSchema true vn) (hvn : vn "next_in" = some (.ptr ib io))
    (hwp : WritePre m os [.int .i32 fd, .ptr ib io, .int .u64 (BitVec.ofInt 64 (pb.toNat : Int))])
    (HE : ∀ m' os', WritePost m os [.int .i32 fd, .ptr ib io, .int .u64 (BitVec.ofInt 64 (pb.toNat : Int))]
        (.int .i64 (BitVec.ofInt 64 (-1))) m' os' →
      ∀ kk : ContPost, kk.onReturn = K.onReturn → ∀ wb : BitVec 32, wb.toInt = -1 →
      vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
        { regs := (gzCompRegsV gz flush (.int .u32 pb) .undef (.int .i32 wb) .undef), stack := [], mem := m', os := os' }
        (gzCompDirErrBlock cfg))
    (HN : ∀ m' os' (k : Nat), WritePost m os [.int .i32 fd, .ptr ib io, .int .u64 (BitVec.ofInt 64 (pb.toNat : Int))]
        (.int .i64 (BitVec.ofNat 64 k)) m' os' → k ≤ pb.toNat → ∀ wb : BitVec 32, wb.toInt = k →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := (gzCompRegsV gz flush (.int .u32 pb) .undef (.int .i32 wb) .undef), stack := [], mem := m', os := os' }
        ((gzCompDirList cfg).drop 5)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzCompRegsV gz flush (.int .u32 pb) .undef writ .undef, stack := [], mem := m, os := os }
      ((gzCompDirList cfg).drop 3) := by
  have hpb : pb.toNat < 2 ^ 32 := pb.isLt
  unfold gzCompDirErrBlock at HE
  unfold gzCompDirList gzCompDirBody gzCompDirBlock gzCompBodyList at HE HN ⊢
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at HE HN ⊢
  simp only [List.drop, hjoins, hl0] at HE HN ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzCompRegsV]
  rw [vcDiscardAssignVarCont_some, vcExprR_cast_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_write ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "fd" = some _)
    (by decide) (fun _ hp => by cases hp) hvfd ?_
  rw [vcCallArgs_cons_mk]
  refine sh_vcExprR_arrow hstv rfl rfl List.not_mem_nil rfl rfl (by gz_schema_field_tac) rfl
    (fun _ hp => by cases hp) hvn ?_
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt, hva]; erw [coerceCallArgs_write_w m fd ib io pb _ _ _ rfl rfl]
  dsimp only
  rw [hpre]
  refine ⟨hwp, fun rv m' os' hpo => ?_⟩
  rw [hpost] at hpo
  have hpo0 := hpo
  obtain ⟨_, fd', b', off', cnt', hargs, hrv⟩ := hpo
  simp only [List.cons.injEq, Val.ptr.injEq] at hargs
  obtain ⟨_, _, hcnt, -⟩ := hargs
  have hcnt' : cnt' = BitVec.ofInt 64 (pb.toNat : Int) := by cases hcnt; rfl
  rcases hrv with rfl | ⟨k, hk0, hk1, rfl⟩
  · refine vcCast_int rfl ?_
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
      ↓reduceIte, Sem.assignOpToBin?, RegEnv.set]
    refine ⟨rfl, vcCast_int rfl ⟨vst_int _, fun bv hbv => ?_⟩⟩
    subst hbv
    try dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    refine vcBinary_i32_lt0_w (fun _ => by refine HE m' os' hpo0 _ ?_ _ ?_ <;> first | rfl | decide)
      (fun hn => absurd (by decide) hn)
  · have hkle : k ≤ pb.toNat := by
      have h1 := hk1
      have h0 := hk0
      rw [hcnt'] at h1 h0
      have hc64 : (BitVec.ofInt 64 (pb.toNat : Int)).toNat = pb.toNat := by
        rw [BitVec.toNat_ofInt]; omega
      rw [hc64] at h1 h0
      by_cases hz : pb.toNat = 0
      · have := h0 hz; omega
      · exact Nat.le_trans (h1 (by omega)).2 (Nat.min_le_left _ _)
    refine vcCast_int rfl ?_
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
      ↓reduceIte, Sem.assignOpToBin?, RegEnv.set]
    refine ⟨rfl, vcCast_int rfl ⟨vst_int _, fun bv hbv => ?_⟩⟩
    subst hbv
    try dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    have hk30 : k ≤ 2 ^ 30 := Nat.le_trans hkle hpb30
    have e1 : (BitVec.ofNat 64 k).toInt = (k : Int) := by
      rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    have e2 : ∀ x : Int, -2 ^ 31 ≤ x → x < 2 ^ 31 → (BitVec.ofInt IntKind.i32.bits x).toInt = x := by
      intro x h1 h2
      have hp : (2 : Nat) ^ IntKind.i32.bits = 2 ^ 32 := rfl
      rw [BitVec.toInt_ofInt, hp]; exact Int.bmod_eq_of_le (by omega) (by omega)
    have ek : (BitVec.ofInt IntKind.i32.bits (k : Int)).toInt = (k : Int) := e2 _ (by omega) (by omega)
    refine vcBinary_i32_lt0_w (fun hlt => ?_) (fun _ => HN m' os' k hpo0 hkle _ ?_)
    · exfalso
      simp only [valIntNum, IntKind.signed, ↓reduceIte] at hlt
      erw [e1] at hlt; rw [ek, ek] at hlt; omega
    · simp only [valIntNum, IntKind.signed, ↓reduceIte]
      erw [e1]; rw [ek]; exact ek

end Zlib.Proof
