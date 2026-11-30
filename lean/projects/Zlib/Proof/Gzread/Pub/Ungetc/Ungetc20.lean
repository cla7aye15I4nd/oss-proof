import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc19

/-! # `gzungetc`: one step `*--dest = *--src;` of the move-to-end loop (`Zlib.Proof.GzreadPubUngetc20`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd Zlib.Proof.Gzread
set_option maxRecDepth 200000

abbrev gzrpUCopyBody : AnnStmt :=
  .expr (.assign .eq (.deref (.incDec .preDec (.var "dest"))) (.deref (.incDec .preDec (.var "src"))))

theorem gzrp_copy_body {strict : Bool} {prog : Prog} {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy}
    {K : ContPost} {r0 : RegEnv} {stk : Env} {m : Mem} {os : OSState} {ob : BlockId} {blk : Block} {D i : Nat}
    (hob : m.blocks ob = some blk) (hrw : blk.perm = .rw) (hD1 : 1 ≤ D) (hDle : D ≤ blk.size) (hi1 : 1 ≤ i)
    (hiD : i ≤ D) (hby : ∃ u : UInt8, blk.bytes (i - 1) = .byte u)
    (H : ∀ m', MemMutRange m m' ob (D - 1) D →
      (∀ blk', m'.blocks ob = some blk' → ∃ u : UInt8, blk'.bytes (D - 1) = .byte u) →
      K.normal { regs := ("dest", .ptr ob (Int64.ofNat (D - 1)), gzrpUPtrU8) ::
          ("src", .ptr ob (Int64.ofNat (i - 1)), gzrpUPtrU8) :: r0, stack := stk, mem := m', os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts baseEnv retTy K
      { regs := ("dest", .ptr ob (Int64.ofNat D), gzrpUPtrU8) :: ("src", .ptr ob (Int64.ofNat i), gzrpUPtrU8) :: r0,
        stack := stk, mem := m, os := os } gzrpUCopyBody := by
  have hbl := gzrp_blk_size_lt blk
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_deref_mk, vcExprL_deref_mk, vcExprR_incDec_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, decide_true, ↓reduceIte]
  rw [vcIncDecVarCont_some]
  dsimp only
  refine ⟨List.not_mem_nil, Val.noConfusion, rfl, ?_⟩
  refine gzrp_vcBinary_ptr_add_m1 hob hD1 hDle ?_
  refine vcCast_ptr_ptr ⟨vst_ptr _ _, fun off' hoff' => ?_⟩
  subst hoff'
  simp only [RegEnv.set_cons, string_beq_eq_decide, decide_true, ↓reduceIte]
  dsimp only [CTy.unqual, gzrpUPtrU8]
  simp only [isAggTy]
  rw [vcExprR_deref_mk, vcExprR_incDec_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_false, decide_true,
    Bool.false_eq_true, ↓reduceIte]
  rw [vcIncDecVarCont_some]
  dsimp only
  refine ⟨by simp, Val.noConfusion, rfl, ?_⟩
  refine gzrp_vcBinary_ptr_add_m1 hob hi1 (by omega) ?_
  refine vcCast_ptr_ptr ⟨vst_ptr _ _, fun off2 hoff2 => ?_⟩
  subst hoff2
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_false, decide_true,
    Bool.false_eq_true, ↓reduceIte]
  dsimp only [CTy.unqual]
  have hro : ROByteBuf m ob (i - 1) i := ⟨blk, hob, by omega, by omega, fun j h1 h2 => by
    rw [show j = i - 1 by omega]; exact hby⟩
  obtain ⟨u, hread⟩ := hro.readByte (tags := prog.tags) (el := .int .u8)
    (gzrp_i64_ofNat_toInt (by omega)) (Nat.le_refl _) (by omega) rfl
  dsimp only [vcReadDerefPlace, isNonAggRvalTy, CTy.unqual]
  refine ⟨rfl, ⟨blk, hob⟩, (fun _ h => by cases h), ?_⟩
  rw [hread]
  unfold vcAssignPlaceFinish
  refine ⟨⟨blk, hob⟩, ?_⟩
  dsimp only
  refine ⟨fun _ hp => absurd hp List.not_mem_nil, ?_⟩
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  refine vcCast_int rfl ?_
  dsimp only [Sem.ofIntCast]
  refine ⟨by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩, ?_⟩
  have hxo : (Int64.ofNat (D - 1)).toInt = ((D - 1 : Nat) : Int) := gzrp_i64_ofNat_toInt (by omega)
  obtain ⟨m', hwr, _, _⟩ := writeVal_scalar_some (tags := prog.tags) (ty := .int .u8)
    (v := .int .u8 (BitVec.ofInt IntKind.u8.bits (valIntNum IntKind.u8 u.toBitVec)))
    rfl hob hrw (by rw [inBounds_iff, hxo, sizeofTy_int]; simp [IntKind.bytes, IntKind.bits]; omega)
    (by simp [Mem.isAligned, hxo, IntKind.align, IntKind.bytes, IntKind.bits, Nat.mod_one])
    (by simp only [ValScalarTyped, CTy.unqual]; exact ⟨_, rfl⟩)
  rw [hwr]
  have hmut := memMutRange_of_writeVal_int hob hwr
  have hxn : (Int64.ofNat (D - 1)).toInt.toNat = D - 1 := by rw [hxo]; rfl
  rw [hxn] at hmut
  have hwb := writeVal_int_writeBytes hob hwr
  have hb' := writeBytes_blocks_eq hob hwb
  refine H m' (by simpa [IntKind.bytes, IntKind.bits, show D - 1 + 1 = D by omega] using hmut) (fun blk' hb2 => ?_)
  rw [hb'] at hb2; cases hb2
  dsimp only
  rw [hxn]
  simp [Mem.encodeInt, IntKind.bytes, IntKind.bits]

end Zlib.Proof.GzreadPub
