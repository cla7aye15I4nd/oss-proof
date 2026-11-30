import Zlib.Proof.Gzread.Look.VC.VC4

/-! # `gz_look`, allocation segment: `state->in = (unsigned char *)malloc(state->want);`
(`Zlib.Proof.GzreadLookVC8`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem coerceCallArgs_malloc_u32 (m : Mem) (w : BitVec IntKind.u32.bits) (t : CTy) :
    Sem.coerceCallArgs m [.int .u64] false [(.int .u32 w, t)] =
      some [.int .u64 (BitVec.ofInt 64 (w.toNat : Int))] := by
  simp [Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, Sem.ofIntCast, IntKind.signed, guard]
  rfl

abbrev gzLookOffIn : Int64 := Int64.ofInt (Int64.toInt 0 + ((48 : Nat) : Int))

theorem gzLook_malloc_in {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {m : Mem} {os : OSState}
    {gz : BlockId} {vals : FieldVals} {w : BitVec 32}
    (hc : contracts "malloc" = some c) (hsym : c.sym = "malloc") (hret : c.retTy = .ptr .void)
    (hpt : c.paramTys = [.int .u64]) (hva : c.variadic = false)
    (hpre_c : c.pre m os [.int .u64 (BitVec.ofInt 64 (w.toNat : Int))]) (hpost_c : c.post = MallocPost)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hvw : vals "want" = some (.int .u32 w))
    (Hw : ∀ rv m' os', MallocPost m os [.int .u64 (BitVec.ofInt 64 (w.toNat : Int))] rv m' os' →
      ∃ gblk', m'.blocks gz = some gblk' ∧ ∃ m'', Sem.writeVal m' gz gzLookOffIn (CTy.int IntKind.u8).ptr rv = some m'')
    (H : ∀ rv m' os' m'', MallocPost m os [.int .u64 (BitVec.ofInt 64 (w.toNat : Int))] rv m' os' →
      Sem.writeVal m' gz gzLookOffIn (CTy.int IntKind.u8).ptr rv = some m'' →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
            ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m'', os := os' } (gzLookAllocList.drop 1)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } gzLookAllocList := by
  dsimp only [gzLookAllocList, gzLookInitBlock, gzLookBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzreadTU_fn_gz_look] at H ⊢
  simp only [List.drop, List.take] at H ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide) (by gz_schema_field_tac : gzStateSchema.field? "in" = some _)
    (by decide) ?_
  rw [vcExprR_cast_mk]
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_malloc ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "want" = some _)
    (by decide) (fun _ hp => by cases hp) hvw ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt, hva]; erw [coerceCallArgs_malloc_u32]
  dsimp only
  refine ⟨hpre_c, fun rv m' os' hpo => ?_⟩
  rw [hpost_c] at hpo
  obtain ⟨gblk', hgb', m'', hw''⟩ := Hw rv m' os' hpo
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
    exact H _ m' os' m'' hpo hw''
  · rw [vcCast_ptr]
    dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    dsimp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
    refine ⟨⟨gblk', hgb'⟩, fun p hp => absurd hp List.not_mem_nil, ?_⟩
    rw [vcCast_ptr]
    dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
    erw [hw'']
    exact H _ m' os' m'' hpo hw''

end Zlib.Proof
