import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc12

/-! # `gzungetc`: the byte store `state->x.next[0] = (unsigned char)c;` (`Zlib.Proof.GzreadPubUngetc13`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd Zlib.Proof.Gzread
set_option maxRecDepth 200000

abbrev gzrpUStoreC : CExpr :=
  CExpr.assign AssignOp.eq ((((CExpr.var "state").arrow "x").member "next").index (CExpr.lit 0))
    (CExpr.cast (CTy.int IntKind.u8) (CExpr.var "c"))

theorem gzrp_store_next0 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {contracts : ContractEnv} {baseEnv : Env} {stk : Env} {m : Mem} {os : OSState}
    {gz ob : BlockId} {o : Nat} {blk : Block} {vals : FieldVals} {cb : BitVec 32}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (hs : StructAt prog.tags m gz 0 gzFileSchema true vals) (hv : vals "next" = some (.ptr ob (Int64.ofNat o)))
    (hob : m.blocks ob = some blk) (hrw : blk.perm = .rw) (hlt : o < blk.size)
    (H : ∀ (u : BitVec 8) m' mh', Sem.writeVal m ob (Int64.ofNat o) (.int .u8) (.int .u8 u) = some m' →
      K { regs := gzrpURegs gz (.int .i32 cb), stack := stk, mem := m', os := os } [] mh') :
    vcExprDiscard prog zlibPointerConfig contracts baseEnv
      { regs := gzrpURegs gz (.int .i32 cb), stack := stk, mem := m, os := os } [] [] gzrpUStoreC K := by
  have hxo : (Int64.ofNat o).toInt = (o : Int) :=
    gzrp_i64_ofNat_toInt (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt (gzrp_blk_size_lt blk)))
  rw [vcExprDiscard_assign_index_mk, vcExprL_index_mk]
  refine vcExprR_member_arrow_gzFile h rfl List.not_mem_nil hs (by gz_schema_field_tac : gzFileSchema.field? "next" = some _)
    (by decide) (fun _ hp => absurd hp List.not_mem_nil) hv ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, CTy.unqual, Sem.valAsInt?, Sem.ofIntCast, Sem.evalPtrAdd, zlibPointerConfig]
  simp only [show ((if IntKind.i32.signed = true then (BitVec.ofInt IntKind.i32.bits 0).toInt
      else ↑(BitVec.ofInt IntKind.i32.bits 0).toNat) == 0 && true) = true from by decide, ↓reduceIte]
  try dsimp only
  try simp only [isAggTy]
  rw [vcExprR_cast_mk]
  unfold vcExprR; try dsimp only [gzrpURegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  refine vcCast_int rfl ?_
  unfold vcAssignPlaceFinish
  refine ⟨⟨blk, hob⟩, fun _ hp => absurd hp List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?, Sem.ofIntCast]
  refine vcCast_int rfl ?_
  dsimp only [Sem.ofIntCast]
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
  obtain ⟨m', hwr, _, _⟩ := writeVal_scalar_some (tags := prog.tags) (ty := .int .u8)
    (v := .int .u8 (BitVec.ofInt IntKind.u8.bits (valIntNum IntKind.u8 (BitVec.ofInt IntKind.u8.bits (valIntNum IntKind.i32 cb)))))
    rfl hob hrw (by rw [inBounds_iff, hxo, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)
    (by simp [Mem.isAligned, hxo, IntKind.align, IntKind.bytes, IntKind.bits, Nat.mod_one])
    (by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩)
  rw [hwr]
  exact H _ m' _ hwr

end Zlib.Proof.GzreadPub
