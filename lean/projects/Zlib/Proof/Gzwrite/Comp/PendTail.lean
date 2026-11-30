import Zlib.Proof.Gzwrite.Comp.PendWrite
import Zlib.Proof.Gzwrite.Comp.DirErr
import Zlib.Proof.Gzwrite.StorePtr

/-! # `gz_comp`, segment 5h: the pending-output error block and `state->x.next += writ;`
(`Zlib.Proof.GzwriteCompPendTail`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The pending-output error block is the same statement as the direct-mode one. -/
theorem gzCompPendErrBlock_eq {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    (hgl : ∀ i, cfg.gotoLoops i = none) {A0 A1 A2 : LoopAnn} (hl0 : cfg.loops 0 = some A0)
    (hl1 : cfg.loops 1 = some A1) (hl2 : cfg.loops 2 = some A2) :
    gzCompPendErrBlock cfg = gzCompDirErrBlock cfg := by
  unfold gzCompPendErrBlock gzCompDirErrBlock gzCompPendList gzCompDirList gzCompPendBody gzCompDirBody
    gzCompFlushBlock gzCompDirBlock gzCompFlushStmt gzCompIterList gzCompIterBody gzCompBodyList
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
  simp only [List.drop, hjoins, hgl, hl0, hl1, hl2]

def gzwXNextFd : FieldDesc := { name := "next", off := 8, ty := .ptr (.int .u8), sz := 8, align := 8 }

theorem gzw_field_x_next : gzFileSchema.field? "next" = some gzwXNextFd := by gz_schema_field_tac

theorem gzComp_pendNext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    (hgl : ∀ i, cfg.gotoLoops i = none) {A : LoopAnn} (hl1 : cfg.loops 1 = some A) {A2 : LoopAnn}
    (hl2 : cfg.loops 2 = some A2)
    {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {flush r : BitVec 32} {m : Mem} {os : OSState}
    {pb wb : BitVec 32} {hv : Val} {vx : FieldVals} {ob : BlockId} {oblk : Block} {xo k : Nat}
    (hsx : StructAt prog.tags m gz 0 gzFileSchema true vx)
    (hvx : vx "next" = some (.ptr ob (Int64.ofNat xo)))
    (hob : m.blocks ob = some oblk) (hle : xo + k ≤ oblk.size) (hwb : wb.toInt = (k : Int))
    (H : ∀ m', StructAt prog.tags m' gz 0 gzFileSchema true (vx.set "next" (.ptr ob (Int64.ofNat (xo + k)))) →
      MemMutRange m m' gz 8 16 →
      K.normal { regs := (gzCompRegsV gz flush (.int .u32 pb) hv (.int .i32 wb) (.int .i32 r)), stack := [],
                 mem := m', os := os }) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := (gzCompRegsV gz flush (.int .u32 pb) hv (.int .i32 wb) (.int .i32 r)), stack := [], mem := m, os := os }
      ((gzCompPendList cfg).drop 5) := by
  unfold gzCompPendList gzCompPendBody gzCompFlushBlock gzCompFlushStmt gzCompIterList gzCompIterBody gzCompBodyList
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
  simp only [List.drop, hjoins, hgl, hl1, hl2]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile (fd := gzwXNextFd) h rfl List.not_mem_nil gzw_field_x_next rfl ?_
  rw [vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzCompRegsV]
  rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine StructAt.vc_compound_write_match_at (fd := gzwXNextFd) (off := 0) rfl hsx gzw_field_x_next rfl rfl hvx
    (fun _ hp => by cases hp) ?_
  have hel : max 1 (sizeofTy prog.tags (.int .u8)) = 1 := by rw [sizeofTy_int]; rfl
  refine vcBinary_ptr_add_byte_i32 hwb hel hob hle ?_
  rw [vcCast_ptr]
  have hpc : vcPureCast? gzwXNextFd.ty (Val.ptr ob (Int64.ofNat (xo + k))) =
      some (Val.ptr ob (Int64.ofNat (xo + k))) := rfl
  rw [hpc]
  dsimp only
  refine ⟨by simp [ValScalarTyped, gzwXNextFd, CTy.unqual], fun m' _ hs' hmut' => ?_⟩
  have e : (Int64.toInt 0).toNat = 0 := by decide
  rw [e] at hmut'
  exact H m' hs' hmut'

end Zlib.Proof
