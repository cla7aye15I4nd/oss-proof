import Zlib.Proof.Gzwrite.Init.VC1

/-! # `gz_init`, segment 2: `state->in = (unsigned char *)malloc(state->want << 1);`
(`Zlib.Proof.GzwriteInitVC2`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem coerceCallArgs_malloc_u32_w (m : Mem) (w : BitVec IntKind.u32.bits) (t : CTy) :
    Sem.coerceCallArgs m [.int .u64] false [(.int .u32 w, t)] =
      some [.int .u64 (BitVec.ofInt 64 (w.toNat : Int))] := by
  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, Sem.ofIntCast, IntKind.signed, guard]
  rfl

theorem vcBinary_u32_shl1 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {t1 : CTy}
    (ht1 : t1.intKind? = some .u32) {w : BitVec 32} {K : Val → CTy → Prop}
    (hk : ∀ bv : BitVec 32, bv.toNat = 2 * w.toNat % 2 ^ 32 → K (.int .u32 bv) (.int .u32)) :
    vcBinary cfg tags m .shl (.int .u32 w) t1 (Sem.ofIntCast .i32 1) (.int .i32) K := by
  unfold vcBinary; rw [ht1]; dsimp only [CTy.intKind?, CTy.unqual, ↓reduceDIte]
  unfold vcIntBinOp
  have hp : IntKind.u32.promote = .u32 := rfl
  simp only [valIntNum, Sem.ofIntCast, hp, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by decide, hk _ ?_⟩
  show (BitVec.ofInt 32 (w.toNat : Int) <<< (1 : Nat)).toNat = 2 * w.toNat % 2 ^ 32
  have := w.isLt
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofInt]
  omega

abbrev gzwOffIn : Int64 := Int64.ofInt (Int64.toInt 0 + ((48 : Nat) : Int))

theorem gzInit_malloc_in {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {c : CallContract} {K : ContPost} {m : Mem} {os : OSState}
    {gz : BlockId} {vals : FieldVals} {w : BitVec 32}
    (hc : contracts "malloc" = some c) (hsym : c.sym = "malloc") (hret : c.retTy = .ptr .void)
    (hpt : c.paramTys = [.int .u64]) (hva : c.variadic = false)
    (hpre_c : ∀ n, c.pre m os [.int .u64 n]) (hpost_c : c.post = MallocPost)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hvw : vals "want" = some (.int .u32 w))
    (Hw : ∀ n rv m' os', MallocPost m os [.int .u64 n] rv m' os' →
      ∃ gblk', m'.blocks gz = some gblk' ∧ ∃ m'', Sem.writeVal m' gz gzwOffIn (CTy.int IntKind.u8).ptr rv = some m'')
    (H : ∀ bv : BitVec 32, bv.toNat = 2 * w.toNat % 2 ^ 32 → ∀ rv m' os' m'', MallocPost m os
        [.int .u64 (BitVec.ofInt 64 (bv.toNat : Int))] rv m' os' →
      Sem.writeVal m' gz gzwOffIn (CTy.int IntKind.u8).ptr rv = some m'' →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzInitRegs gz, stack := [], mem := m'', os := os' } (gzInitBodyList.drop 3)) :
    vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzInitRegs gz, stack := [], mem := m, os := os } (gzInitBodyList.drop 2) := by
  dsimp only [gzInitBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzwriteTU_fn_gz_init] at H ⊢
  simp only [List.drop] at H ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide) (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
    (by decide) ?_
  rw [vcExprR_cast_mk]
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_malloc ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "want" = some _)
    (by decide) (fun _ hp => by cases hp) hvw ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_shl1 rfl (fun bv hbv => ?_)
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt, hva]; erw [coerceCallArgs_malloc_u32_w]
  dsimp only
  refine ⟨hpre_c _, fun rv m' os' hpo => ?_⟩
  rw [hpost_c] at hpo
  obtain ⟨gblk', hgb', m'', hw''⟩ := Hw _ rv m' os' hpo
  have hrv : rv = .null ∨ ∃ bid, rv = .ptr bid 0 := by
    rcases hpo.2.2 with ⟨hr, _⟩ | ⟨_, bid, _, _, hr, _⟩
    · exact Or.inl hr
    · exact Or.inr ⟨bid, hr⟩
  rcases hrv with rfl | ⟨bid, rfl⟩
  · rw [vcCast_null]
    dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    dsimp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
    refine ⟨⟨gblk', hgb'⟩, fun p hp => absurd hp List.not_mem_nil, ?_⟩
    rw [vcCast_null]
    dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
    erw [hw'']
    exact H bv hbv _ m' os' m'' hpo hw''
  · rw [vcCast_ptr]
    dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    dsimp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
    refine ⟨⟨gblk', hgb'⟩, fun p hp => absurd hp List.not_mem_nil, ?_⟩
    rw [vcCast_ptr]
    dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
    erw [hw'']
    exact H bv hbv _ m' os' m'' hpo hw''

end Zlib.Proof
