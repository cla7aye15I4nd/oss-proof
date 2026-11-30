import Zlib.Proof.Gzwrite.Init.VC4

/-! # `gz_init`, segment 6: inside the compressed-mode block (`Zlib.Proof.GzwriteInitDir`)

`state->out = (unsigned char *)malloc(state->want); if (state->out == NULL) { … return -1; }` proved for all
`malloc` outcomes; the failure branch and the rest of the block (allocator fields, `deflateInit2`, its
failure branch) are named continuation hypotheses. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The statements of the compressed-mode block. -/
def gzInitDirList : List AnnStmt :=
  match gzInitDirBlock with
  | .block l => l
  | _ => []

/-- The `out`-allocation failure branch `{ free(state->in); gz_error(...); return -1; }`. -/
def gzInitOutFail : AnnStmt :=
  match gzInitDirList.drop 1 with
  | AnnStmt.ifStmt _ t _ :: _ => t
  | _ => .nop

abbrev gzwOffOut : Int64 := Int64.ofInt (Int64.toInt 0 + ((56 : Nat) : Int))

/-- Continuation of the compressed-mode block. -/
def gzwDirK (kk : ContPost) : ContPost :=
  { normal := fun s' => kk.normal (s'.exitBlock 3 0)
    onBreak := fun s' => kk.onBreak (s'.exitBlock 3 0)
    onContinue := fun s' => kk.onContinue (s'.exitBlock 3 0)
    onReturn := kk.onReturn
    onGoto := fun lbl s' => kk.onGoto lbl (s'.exitBlock 3 0) }

theorem gzInit_dir_out {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {c : CallContract} {kk : ContPost} {m : Mem} {os : OSState}
    {gz : BlockId} {vals : FieldVals} {w : BitVec 32}
    (hc : contracts "malloc" = some c) (hsym : c.sym = "malloc") (hret : c.retTy = .ptr .void)
    (hpt : c.paramTys = [.int .u64]) (hva : c.variadic = false)
    (hpre_c : ∀ n, c.pre m os [.int .u64 n]) (hpost_c : c.post = MallocPost)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hvw : vals "want" = some (.int .u32 w))
    (HFo : ∀ rv m' os' m'', MallocPost m os [.int .u64 (BitVec.ofInt 64 (w.toNat : Int))] rv m' os' →
      Sem.writeVal m' gz gzwOffOut (CTy.int IntKind.u8).ptr rv = some m'' → rv = .null →
      ∀ k2 : ContPost, k2.onReturn = kk.onReturn →
        vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) k2
          { regs := gzInitRegs gz, stack := [], mem := m'', os := os' } gzInitOutFail)
    (HR : ∀ ob m' os' m'', MallocPost m os [.int .u64 (BitVec.ofInt 64 (w.toNat : Int))] (.ptr ob 0) m' os' →
      Sem.writeVal m' gz gzwOffOut (CTy.int IntKind.u8).ptr (.ptr ob 0) = some m'' →
      vcStmtListGen true prog zlibPointerConfig contracts gEnv (.int .i32) (gzwDirK kk)
        { regs := gzInitRegs gz, stack := [], mem := m'', os := os' } (gzInitDirList.drop 2)) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
      { regs := gzInitRegs gz, stack := [], mem := m, os := os } gzInitDirBlock := by
  have hgzb : ∀ n rv m' os', MallocPost m os [.int .u64 n] rv m' os' → m'.blocks gz = m.blocks gz := by
    intro n rv m' os' hpo
    obtain ⟨gzb, hgzb, _⟩ := hsat.cell
    rcases hpo.2.2 with ⟨_, hall⟩ | ⟨_, bid, _, _, _, _, _, _, hnone, _, _, _, _, _, _, hoth⟩
    · exact hall _
    · exact hoth _ (fun e => by rw [e, hnone] at hgzb; cases hgzb)
  dsimp only [gzInitOutFail, gzInitDirList, gzInitDirBlock, gzInitBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzwriteTU_fn_gz_init] at HFo HR ⊢
  simp only [List.drop] at HFo HR ⊢
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide) (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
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
  rw [hpt, hva]
  erw [coerceCallArgs_malloc_u32_w]
  dsimp only
  refine ⟨hpre_c _, fun rv m' os' hpo => ?_⟩
  rw [hpost_c] at hpo
  have hsat' := hsat.of_blocks_eq (hgzb _ rv m' os' hpo)
  have hvi : rv = .null ∨ ∃ b, rv = .ptr b 0 := by
    rcases hpo.2.2 with ⟨hr, _⟩ | ⟨_, bid, _, _, hr, _⟩
    · exact Or.inl hr
    · exact Or.inr ⟨bid, hr⟩
  obtain ⟨gblk', hgb', _⟩ := hsat'.cell
  rcases hvi with rfl | ⟨b, rfl⟩
  · obtain ⟨m'', hw'', hsat'', _⟩ := hsat'.writeField_some
      (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) rfl (vst_null (ty := (CTy.int IntKind.u8).ptr))
    rw [vcCast_null]
    dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    dsimp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
    refine ⟨⟨gblk', hgb'⟩, fun p hp => absurd hp List.not_mem_nil, ?_⟩
    rw [vcCast_null]
    dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
    erw [hw'']
    try dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat'' (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    exact vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) (HFo .null m' os' m'' hpo hw'' rfl _ rfl))
  · obtain ⟨m'', hw'', hsat'', _⟩ := hsat'.writeField_some
      (by gz_schema_field_tac : gzStateSchema.field? "out" = some _) rfl (vst_ptr (ty := (CTy.int IntKind.u8).ptr) b 0)
    rw [vcCast_ptr]
    dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    dsimp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
    refine ⟨⟨gblk', hgb'⟩, fun p hp => absurd hp List.not_mem_nil, ?_⟩
    rw [vcCast_ptr]
    dsimp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
    refine ⟨by simp [ValScalarTyped, CTy.unqual], ?_⟩
    erw [hw'']
    try dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat'' (by gz_schema_field_tac : gzStateSchema.field? "out" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    exact vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl (HR b m' os' m'' hpo hw''))

end Zlib.Proof
