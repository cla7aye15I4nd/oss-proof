import Zlib.Proof.Gzwrite.StoreU32

/-! # `gz_comp`, segment 3e: `strm->avail_in -= (unsigned)writ;` (`Zlib.Proof.GzwriteCompDirAvail`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzwAvailInFd : FieldDesc :=
  { name := "avail_in", off := 8, ty := .typedef "uInt" (.int .u32), sz := 4, align := 4 }

theorem gzw_field_avail_in : zStreamSchema.field? "avail_in" = some gzwAvailInFd := by gz_schema_field_tac

theorem gzComp_dirAvail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (_h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) {A : LoopAnn} (hl0 : cfg.loops 0 = some A)
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {flush : BitVec 32} {m : Mem} {os : OSState}
    {pb wb : BitVec 32} {vn : FieldVals} {a : Nat}
    (hst : StructAt prog.tags m gz 136 zStreamSchema true vn)
    (hva : vn "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)))
    (H : ∀ m', StructAt prog.tags m' gz 136 zStreamSchema true
        (vn.set "avail_in" (.int .u32 (BitVec.ofNat 32 a - BitVec.ofInt 32 wb.toInt))) →
      MemMutRange m m' gz 144 148 →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := (gzCompRegsV gz flush (.int .u32 pb) .undef (.int .i32 wb) .undef), stack := [], mem := m', os := os }
        ((gzCompDirList cfg).drop 6)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := (gzCompRegsV gz flush (.int .u32 pb) .undef (.int .i32 wb) .undef), stack := [], mem := m, os := os }
      ((gzCompDirList cfg).drop 5) := by
  unfold gzCompDirList gzCompDirBody gzCompDirBlock gzCompBodyList at H ⊢
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux] at H ⊢
  simp only [List.drop, hjoins, hl0] at H ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt rfl rfl List.not_mem_nil rfl rfl hst
    (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) rfl ?_
  rw [vcExprR_cast_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzCompRegsV]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcCast_int rfl ?_
  dsimp only [Sem.ofIntCast, valIntNum, IntKind.signed, ↓reduceIte]
  refine vcAssignPlaceFinish_u32_subEq (fd := gzwAvailInFd) (off := 136) (old := BitVec.ofNat 32 a)
    (x := BitVec.ofInt 32 wb.toInt) hst gzw_field_avail_in rfl rfl rfl hva (fun m' _ hs' hmut' => ?_)
  have e : (Int64.toInt 136).toNat = 136 := by decide
  rw [e] at hmut'
  exact H m' hs' hmut'

end Zlib.Proof
