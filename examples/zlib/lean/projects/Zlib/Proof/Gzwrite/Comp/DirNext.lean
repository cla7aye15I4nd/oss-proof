import Zlib.Proof.Gzwrite.Comp.DirAvail
import Zlib.Proof.Gzwrite.StorePtr

/-! # `gz_comp`, segment 3f: `strm->next_in += writ;` (`Zlib.Proof.GzwriteCompDirNext`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzwNextInFd : FieldDesc :=
  { name := "next_in", off := 0, ty := .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8)))), sz := 8, align := 8 }

theorem gzw_field_next_in : zStreamSchema.field? "next_in" = some gzwNextInFd := by gz_schema_field_tac

theorem gzComp_dirNext {prog : Prog} {gEnv : Env}
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none) {A : LoopAnn} (hl0 : cfg.loops 0 = some A)
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {flush : BitVec 32} {m : Mem} {os : OSState}
    {pb wb : BitVec 32} {vn : FieldVals} {ib : BlockId} {iblk : Block} {xo k : Nat}
    (hst : StructAt prog.tags m gz 136 zStreamSchema true vn)
    (hvn : vn "next_in" = some (.ptr ib (Int64.ofNat xo)))
    (hib : m.blocks ib = some iblk) (hle : xo + k ≤ iblk.size) (hwb : wb.toInt = (k : Int))
    (H : ∀ m', StructAt prog.tags m' gz 136 zStreamSchema true (vn.set "next_in" (.ptr ib (Int64.ofNat (xo + k)))) →
      MemMutRange m m' gz 136 144 →
      K.normal { regs := (gzCompRegsV gz flush (.int .u32 pb) .undef (.int .i32 wb) .undef), stack := [],
                 mem := m', os := os }) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := (gzCompRegsV gz flush (.int .u32 pb) .undef (.int .i32 wb) .undef), stack := [], mem := m, os := os }
      ((gzCompDirList cfg).drop 6) := by
  unfold gzCompDirList gzCompDirBody gzCompDirBlock gzCompBodyList
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
  simp only [List.drop, hjoins, hl0]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_var_structAt (fd := gzwNextInFd) rfl rfl List.not_mem_nil rfl rfl hst
    gzw_field_next_in rfl ?_
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzCompRegsV]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine StructAt.vc_compound_write_match_at (fd := gzwNextInFd) (off := 136) rfl hst gzw_field_next_in rfl rfl hvn
    (fun _ hp => by cases hp) ?_
  have hel_in : max 1 (sizeofTy prog.tags (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) = 1 := by
    rw [← sizeofTy_unqual]; show max 1 (sizeofTy prog.tags (.int .u8)) = 1; rw [sizeofTy_int]; rfl
  refine vcBinary_ptr_add_byte_i32 hwb hel_in hib hle ?_
  rw [vcCast_ptr]
  have hpc : vcPureCast? gzwNextInFd.ty (Val.ptr ib (Int64.ofNat (xo + k))) =
      some (Val.ptr ib (Int64.ofNat (xo + k))) := rfl
  rw [hpc]
  dsimp only
  refine ⟨by simp [ValScalarTyped, gzwNextInFd, CTy.unqual], fun m' _ hs' hmut' => ?_⟩
  have e : (Int64.toInt 136).toNat = 136 := by decide
  rw [e] at hmut'
  exact H m' hs' hmut'

end Zlib.Proof
