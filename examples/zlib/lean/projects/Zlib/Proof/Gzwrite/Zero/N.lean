import Zlib.Proof.Gzwrite.Zero.Loop
import Zlib.Proof.Gzwrite.Comp.FlushIf

/-! # `gz_zero`, loop body statement 1:
`n = GT_OFF(state->size) || (z_off64_t)state->size > state->skip ? (unsigned)state->skip : state->size;`
(`Zlib.Proof.GzwriteZeroN`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzZeroIterList (cfg : AnnConfig) : List AnnStmt :=
  match gzZeroIterBody cfg with
  | .block l => l
  | _ => []

theorem vcBinary_u64_eq_w {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 64} {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .eq (a.toNat : Int) (b.toNat : Int) then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .eq (.int .u64 a) (.int .u64) (.int .u64 b) (.int .u64) K := by
  have hua : IntKind.u64.usualArith IntKind.u64 = .u64 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨trivial, hk⟩

theorem vcExprR_sizeof_i32_eq_z_off64_w {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : K (.int .i32 0) (.int .i32) s mv mh) :
    vcExprR prog cfg contracts baseEnv s mv mh
      (.binary .eq (.sizeOfTy (.int .i32)) (.sizeOfTy (.typedef "z_off64_t" (.int .i64)))) K := by
  have hsz4 : sizeofTy prog.tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl
  have hsz8 : sizeofTy prog.tags (.typedef "z_off64_t" (.int .i64)) = 8 := by
    rw [← sizeofTy_unqual]; show sizeofTy prog.tags (.int .i64) = 8; rw [sizeofTy_int]; rfl
  unfold vcExprR; unfold vcExprR; rw [hsz4]; dsimp only; unfold vcExprR; rw [hsz8]; refine vcBinary_u64_eq_w ?_
  dsimp only [IntKind.bits]
  have hcmp : Sem.cmpOrd .eq ((4#64).toNat : Int) ((8#64).toNat : Int) = false := by decide
  simpa only [hcmp, Bool.false_eq_true, ↓reduceIte] using hk

theorem vcBinary_i64_gt_w {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {a b : BitVec 64} {t1 t2 : CTy}
    (ht1 : t1.intKind? = some .i64) (ht2 : t2.intKind? = some .i64) {K : Val → CTy → Prop}
    (hk : K (.int .i32 (if Sem.cmpOrd .gt a.toInt b.toInt = true then (1 : BitVec IntKind.i32.bits) else 0)) (.int .i32)) :
    vcBinary cfg tags m .gt (.int .i64 a) t1 (.int .i64 b) t2 K := by
  have hua : IntKind.i64.usualArith IntKind.i64 = .i64 := rfl
  unfold vcBinary; rw [ht1, ht2]; dsimp only [↓reduceDIte, vcIntBinOp, valIntNum, Sem.ofIntCast]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte]
  have e1 : (BitVec.ofInt 64 a.toInt).toInt = a.toInt := congrArg BitVec.toInt (BitVec.ofInt_toInt (x := a))
  have e2 : (BitVec.ofInt 64 b.toInt).toInt = b.toInt := congrArg BitVec.toInt (BitVec.ofInt_toInt (x := b))
  refine ⟨trivial, ?_⟩
  erw [e1, e2]; exact hk

theorem gzZero_nAssign {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) (hgl : ∀ i, cfg.gotoLoops i = none)
    {A : LoopAnn} (hl0 : cfg.loops 0 = some A)
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {m : Mem} {os : OSState} {nv rv fv : Val}
    {vals : FieldVals} {sz s : Nat}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals)
    (hvs : vals "size" = some (.int .u32 (BitVec.ofNat 32 sz))) (hvk : vals "skip" = some (.int .i64 (BitVec.ofInt 64 (s : Int))))
    (hsz : sz < 2 ^ 32) (hs : s < 2 ^ 63)
    (H : ∀ nb : BitVec 32, nb.toNat = min sz s →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzZeroRegsV gz (.int .u32 nb) rv fv, stack := [], mem := m, os := os } ((gzZeroIterList cfg).drop 1)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzZeroRegsV gz nv rv fv, stack := [], mem := m, os := os } (gzZeroIterList cfg) := by
  have e64s : (BitVec.ofInt 64 (s : Int)).toInt = (s : Int) := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have e64z : (BitVec.ofInt IntKind.i64.bits (valIntNum .u32 (BitVec.ofNat 32 sz))).toInt = (sz : Int) := by
    show (BitVec.ofInt 64 (((BitVec.ofNat 32 sz).toNat : Nat) : Int)).toInt = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold gzZeroIterList gzZeroIterBody gzZeroBodyList at H ⊢
  dsimp only [gzwriteTU_fn_gz_zero, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at H ⊢
  simp only [List.drop, hjoins, hgl, hl0] at H ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzZeroRegsV]
  rw [vcDiscardAssignVarCont_some, vcExprR_cond_mk, vcExprR_logOr_mk, vcExprR_paren_mk, vcExprR_logAnd_mk]
  refine vcExprR_sizeof_i32_eq_z_off64_w ?_
  refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
  rw [vcExprR_binary_mk, vcExprR_cast_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
    (by decide) (fun _ hp => by cases hp) hvs ?_
  refine vcCast_int rfl ?_
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _)
    (by decide) (fun _ hp => by cases hp) hvk ?_
  refine vcBinary_i64_gt_w rfl rfl ?_
  refine vcBranch_ite_i32 (fun hgt => ?_) (fun hgt => ?_)
  · erw [e64z, e64s] at hgt
    have hlt : s < sz := by simp [Sem.cmpOrd] at hgt; omega
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcExprR_cast_mk]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _)
      (by decide) (fun _ hp => by cases hp) hvk ?_
    refine vcCast_int rfl ?_
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
      ↓reduceIte, Sem.assignOpToBin?, RegEnv.set]
    refine ⟨rfl, vcCast_int rfl ⟨vst_int _, fun bv hbv => ?_⟩⟩
    subst hbv
    try dsimp only
    refine H _ ?_
    show (BitVec.ofInt 32 (((BitVec.ofInt 32 ((BitVec.ofInt 64 (s : Int)).toInt)).toNat : Nat) : Int)).toNat = _
    rw [e64s]
    simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    omega
  · erw [e64z, e64s] at hgt
    have hge : ¬ s < sz := by simp [Sem.cmpOrd] at hgt; omega
    refine vcBranch_int_eq_zero rfl ?_
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "size" = some _)
      (by decide) (fun _ hp => by cases hp) hvs ?_
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
      ↓reduceIte, Sem.assignOpToBin?, RegEnv.set]
    refine ⟨rfl, vcCast_int rfl ⟨vst_int _, fun bv hbv => ?_⟩⟩
    subst hbv
    try dsimp only
    refine H _ ?_
    show (BitVec.ofInt 32 (((BitVec.ofNat 32 sz).toNat : Nat) : Int)).toNat = _
    simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    omega

end Zlib.Proof
