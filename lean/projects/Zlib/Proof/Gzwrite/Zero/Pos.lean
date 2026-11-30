import Zlib.Proof.Gzwrite.Zero.Comp

/-! # `gz_zero`, loop body statements 7-8: `state->x.pos += n; state->skip -= n;` (`Zlib.Proof.GzwriteZeroPos`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem vcBinary_i64_add_u32_w {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {p : BitVec 64} {nb : BitVec 32}
    {t1 : CTy} (ht1 : t1.intKind? = some .i64) (hr : IntKind.i64.inRange (p.toInt + nb.toNat) = true)
    {K : Val → CTy → Prop} (hk : K (.int .i64 (p + BitVec.ofNat 64 nb.toNat)) (.int .i64)) :
    vcBinary cfg tags m .add (.int .i64 p) t1 (.int .u32 nb) (.int .u32) K := by
  have hua : IntKind.i64.usualArith IntKind.u32 = .i64 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true, BitVec.ofInt_toInt, BitVec.ofInt_natCast]
  have e2 : (BitVec.ofNat 64 nb.toNat).toInt = (nb.toNat : Int) := by
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]; have := nb.isLt; exact Int.bmod_eq_of_le (by omega) (by omega)
  refine ⟨fun _ => by rw [e2]; exact hr, hk⟩

theorem vcBinary_i64_sub_u32_w {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {p : BitVec 64} {nb : BitVec 32}
    {t1 : CTy} (ht1 : t1.intKind? = some .i64) (hr : IntKind.i64.inRange (p.toInt - nb.toNat) = true)
    {K : Val → CTy → Prop} (hk : K (.int .i64 (p - BitVec.ofNat 64 nb.toNat)) (.int .i64)) :
    vcBinary cfg tags m .sub (.int .i64 p) t1 (.int .u32 nb) (.int .u32) K := by
  have hua : IntKind.i64.usualArith IntKind.u32 = .i64 := rfl
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte, vcIntBinOp, valIntNum]; rw [hua]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, Bool.false_eq_true, BitVec.ofInt_toInt, BitVec.ofInt_natCast]
  have e2 : (BitVec.ofNat 64 nb.toNat).toInt = (nb.toNat : Int) := by
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]; have := nb.isLt; exact Int.bmod_eq_of_le (by omega) (by omega)
  refine ⟨fun _ => by rw [e2]; exact hr, hk⟩

end Zlib.Proof

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore

def gzwXPosFd : FieldDesc := { name := "pos", off := 16, ty := .typedef "z_off64_t" (.int .i64), sz := 8, align := 8 }
theorem gzw_field_x_pos : gzFileSchema.field? "pos" = some gzwXPosFd := by gz_schema_field_tac
def gzwSkipFd : FieldDesc := { name := "skip", off := 112, ty := .typedef "z_off64_t" (.int .i64), sz := 8, align := 8 }
theorem gzw_field_skip : gzStateSchema.field? "skip" = some gzwSkipFd := by gz_schema_field_tac

theorem gzZero_pos {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) (hgl : ∀ i, cfg.gotoLoops i = none)
    {A : LoopAnn} (hl0 : cfg.loops 0 = some A)
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {m : Mem} {os : OSState} {nb : BitVec 32} {rv fv : Val}
    {vx : FieldVals} {p : BitVec 64}
    (hsx : StructAt prog.tags m gz 0 gzFileSchema true vx) (hvp : vx "pos" = some (.int .i64 p))
    (hr : IntKind.i64.inRange (p.toInt + nb.toNat) = true)
    (H : ∀ m1, StructAt prog.tags m1 gz 0 gzFileSchema true
        (vx.set "pos" (Sem.ofIntCast .i64 (valIntNum .i64 (p + BitVec.ofNat 64 nb.toNat)))) →
      MemMutRange m m1 gz 16 24 →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzZeroRegsV gz (.int .u32 nb) rv fv, stack := [], mem := m1, os := os } ((gzZeroIterList cfg).drop 7)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzZeroRegsV gz (.int .u32 nb) rv fv, stack := [], mem := m, os := os } ((gzZeroIterList cfg).drop 6) := by
  unfold gzZeroIterList gzZeroIterBody gzZeroBodyList at H ⊢
  dsimp only [gzwriteTU_fn_gz_zero, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at H ⊢
  simp only [List.drop, hjoins, hgl, hl0] at H ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile (fd := gzwXPosFd) h rfl List.not_mem_nil gzw_field_x_pos rfl ?_
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzZeroRegsV]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine StructAt.vc_compound_write_match_at (fd := gzwXPosFd) (off := 0) rfl hsx gzw_field_x_pos rfl rfl hvp
    (fun _ hp => by cases hp) ?_
  refine vcBinary_i64_add_u32_w rfl hr ?_
  refine vcCast_int rfl ⟨@vst_int _ _ ⟨rfl⟩ _, fun m1 _ hs1 hmut1 => ?_⟩
  have e : (Int64.toInt 0).toNat = 0 := by decide
  rw [e] at hmut1
  exact H m1 hs1 hmut1

theorem gzZero_skip {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) (hgl : ∀ i, cfg.gotoLoops i = none)
    {A : LoopAnn} (hl0 : cfg.loops 0 = some A)
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {m : Mem} {os : OSState} {nb : BitVec 32} {rv fv : Val}
    {vals : FieldVals} {sk : BitVec 64}
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hvk : vals "skip" = some (.int .i64 sk))
    (hr : IntKind.i64.inRange (sk.toInt - nb.toNat) = true)
    (H : ∀ m1, StructAt prog.tags m1 gz 0 gzStateSchema true
        (vals.set "skip" (Sem.ofIntCast .i64 (valIntNum .i64 (sk - BitVec.ofNat 64 nb.toNat)))) →
      MemMutRange m m1 gz 112 120 →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzZeroRegsV gz (.int .u32 nb) rv fv, stack := [], mem := m1, os := os } ((gzZeroIterList cfg).drop 8)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzZeroRegsV gz (.int .u32 nb) rv fv, stack := [], mem := m, os := os } ((gzZeroIterList cfg).drop 7) := by
  unfold gzZeroIterList gzZeroIterBody gzZeroBodyList at H ⊢
  dsimp only [gzwriteTU_fn_gz_zero, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at H ⊢
  simp only [List.drop, hjoins, hgl, hl0] at H ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState (fd := gzwSkipFd) h rfl List.not_mem_nil gzw_field_skip rfl ?_
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzZeroRegsV]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine StructAt.vc_compound_write_match_at (fd := gzwSkipFd) (off := 0) rfl hsat gzw_field_skip rfl rfl hvk
    (fun _ hp => by cases hp) ?_
  refine vcBinary_i64_sub_u32_w rfl hr ?_
  refine vcCast_int rfl ⟨@vst_int _ _ ⟨rfl⟩ _, fun m1 _ hs1 hmut1 => ?_⟩
  have e : (Int64.toInt 0).toNat = 0 := by decide
  rw [e] at hmut1
  exact H m1 hs1 hmut1

end Zlib.Proof
