import Zlib.Proof.Gzread.Dc.Tail1

/-! # `gz_decomp` tail (2): `state->x.next = strm->next_out - state->x.have;` (`Zlib.Proof.GzreadDcTail2`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_sizeof_bytef (tags : TypeEnv) :
    sizeofTy tags (CTy.typedef "Bytef" (CTy.typedef "Byte" (CTy.int IntKind.u8))) = 1 := by
  rw [← sizeofTy_unqual]; simp only [CTy.unqual, sizeofTy_int]; rfl

/-- T2. -/
theorem gzd_tailNext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {had : Val} {ret : Val}
    {m : Mem} {os : OSState} {fvals : FieldVals} {ob : BlockId} {o2 : Int64} {w : Nat} {blk : Block}
    (hno : readField? prog.tags m (.ptr gz gzdZ) "z_stream_s" "next_out" = some (.ptr ob o2))
    (hfs : StructAt prog.tags m gz 0 gzFileSchema true fvals)
    (hvh : fvals "have" = some (.int .u32 (BitVec.ofNat 32 w))) (hw : w < 2 ^ 32)
    (hblk : m.blocks ob = some blk) (hlo : 0 ≤ o2.toInt - w) (hhi : o2.toInt - w ≤ blk.size)
    (H : ∀ m3, StructAt prog.tags m3 gz 0 gzFileSchema true
        (fvals.set "next" (.ptr ob (Int64.ofInt (o2.toInt - w)))) → MemMutRange m m3 gz 8 16 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzrDecompRegs gz had ret, stack := [], mem := m3, os := os } (gzdTailList.drop 2)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os } (gzdTailList.drop 1) := by
  dsimp only [gzdTailList, gzrDecompBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzrDecompCfg,
    gzreadTU_fn_gz_decomp] at H ⊢
  simp only [List.drop] at H ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile h rfl (by decide)
    (by gz_schema_field_tac : gzFileSchema.field? "next" = some _) rfl ?_
  unfold vcExprR
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "next_out") (stTag := "z_stream_s")
    (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gz) (off := gzdZ) (v := .ptr ob o2) (zStreamLayoutOK_of_init h) rfl (hrf := hno) (hk := ?_)
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hfs (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (by decide) (fun _ hp => by cases hp) hvh ?_
  dsimp only [CTy.decay]
  erw [vcBinary_ptr_sub_int]
  erw [gzd_applyBinary_sub (w := w) (bv := BitVec.ofNat 32 w) (by show w % 2 ^ 32 = w; exact Nat.mod_eq_of_lt hw) (gzd_sizeof_bytef _) rfl hblk
    hlo hhi]
  dsimp only
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := [], mem := m, os := os }) hfs
    (StructSchema.field?_mem (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) ?_
  refine vcCast_ptr_ptr ⟨vst_ptr _ _, fun m3 _ hfs3 hmm => ?_⟩
  try dsimp only
  exact H m3 hfs3 hmm

end Zlib.Proof.GzreadDc
