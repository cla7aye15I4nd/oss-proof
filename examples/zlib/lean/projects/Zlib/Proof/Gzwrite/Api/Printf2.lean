import Zlib.Proof.Gzwrite.Api.Printf

/-! # `gzprintf` body (`Zlib.Proof.GzwriteApiPrintf2`) -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

def gzwaPrintfCfg : AnnConfig := { stkVars := ["va"] }

/-- `gzprintf(file, format, ...)` arguments. -/
def GzwaExtraPf (file : Val) (own : BlockSet) (m : Mem) (os : OSState) (args : List Val) : Prop :=
  ∃ fmtPtr rest, args = file :: fmtPtr :: rest ∧ ValScalarTyped ((CTy.int .i8).const_.ptr) fmtPtr ∧
    (file = .null ∨ (SafeFmtString m fmtPtr ∧
      DisjointFrom fmtPtr (fun b => own b ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b)))

theorem gzwa_stackSlotExt_write {m mA mB : Mem} {bid : BlockId} {off : Int64} {bs : List MemByte}
    (h : StackSlotExt [bid] m mA) (hw : mA.writeBytes bid off bs = some mB) : StackSlotExt [bid] m mB where
  next_le := by rw [writeBytes_nextBlock hw]; exact h.next_le
  abs_clean := h.abs_clean
  agree := fun b hb => by
    rw [writeBytes_blocks_ne hw (fun he => hb (by simp [he]))]; exact h.agree b hb
  lt_next := fun b hb => by rw [writeBytes_nextBlock hw]; exact h.lt_next b hb
  is_stack := fun b hb => by
    simp only [List.mem_singleton] at hb; subst b
    obtain ⟨blk, hb1, hk⟩ := h.is_stack bid (.head _)
    exact ⟨_, writeBytes_blocks_eq hb1 hw, hk⟩

theorem gzwaPost_args {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {retOk : Val → Prop}
    {m : Mem} {os : OSState} {args args' : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (h0 : args'[0]? = args[0]?) (hpo : GzwaPost prog gEnv m0 os0 0 retOk m os args rv m' os') :
    GzwaPost prog gEnv m0 os0 0 retOk m os args' rv m' os' := by
  rcases hpo with ⟨hr, h1 | ⟨gb, hgb, hall⟩⟩
  · exact ⟨hr, Or.inl h1⟩
  · exact ⟨hr, Or.inr ⟨gb, by rw [h0]; exact hgb, hall⟩⟩

theorem gzwa_vpPre_of_pfPre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {file fmtPtr : Val} {rest : List Val}
    (hp : GzwaPre prog gEnv m0 os0 0 GzwaExtraPf m os (file :: fmtPtr :: rest)) :
    GzwaPre prog gEnv m0 os0 0 GzwaExtraVp m os [file, fmtPtr, .vaList true] := by
  obtain ⟨hlib, f, hf, hc⟩ := hp
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
  subst hf
  refine ⟨hlib, _, rfl, ?_⟩
  rcases hc with ⟨h0, ⟨f', r, ha, -, hx⟩⟩ | ⟨gw, hgw, hinv, hfr, hstrv, hms, ⟨f', r, ha, -, hx⟩, hrest⟩
  · simp only [List.cons.injEq] at ha; obtain ⟨-, rfl, -⟩ := ha
    exact Or.inl ⟨h0, _, rfl, hx⟩
  · simp only [List.cons.injEq] at ha; obtain ⟨-, rfl, -⟩ := ha
    exact Or.inr ⟨gw, hgw, hinv, hfr, hstrv, hms, ⟨_, rfl, hx⟩, hrest⟩

theorem gzwa_printf_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (V : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gzvprintf
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraVp) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32))
    (hctr : specs.toContracts "gzvprintf" = some V.spec.toCallContract) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gzprintf (annotateCStmt gzwaPrintfCfg gzwriteTU_fn_gzprintf.body)
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraPf) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) := by
  intro m os args hty _ hpre
  have hpre0 := hpre
  obtain ⟨hlib, file, hfile, hcase⟩ := hpre
  obtain ⟨fmtPtr, rest, rfl⟩ : ∃ fmtPtr rest, args = file :: fmtPtr :: rest := by
    rcases hcase with ⟨_, ⟨f, r, hx, _⟩⟩ | ⟨_, _, _, _, _, _, ⟨f, r, hx, _⟩, _⟩ <;> exact ⟨f, r, hx⟩
  have hty' := hty
  simp only [gzwriteTU_fn_gzprintf, List.length, List.take, List.zip, List.zipWith, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hty'
  obtain ⟨htf, htm⟩ := hty'
  have hfn_ne : file ≠ .undef := by
    rcases hcase with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact Val.noConfusion
  have hfm_ne : fmtPtr ≠ .undef := fun he => by
    subst he; simp [ValScalarTyped, CTy.unqual] at htm
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  change vcStmt prog zlibPointerConfig _ (prog.fnStatics "gzprintf" ++ prog.globalEnv) _ _ _ _
  rw [h.prog_fnStatics_gzprintf, List.nil_append]
  dsimp only [gzwriteTU_fn_gzprintf, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost,
    gzwaPrintfCfg]
  simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map, List.take, List.length]
  have e1 : ["va"].contains "va" = true := by decide
  have e2 : ["va"].contains "ret" = false := by decide
  simp only [e1, e2, ↓reduceIte, Bool.false_eq_true]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk]
  rw [vcStmtListGen_cons_mk, vcStmtGen_stackDecl_mk, vcDeclList_stk_none_mk]
  refine ⟨by rw [sizeofTy_vaList, ptrDiffLimit_val]; decide, by rw [alignofTy_vaList]; decide, rfl,
    fun bid hle base hba => ?_⟩
  dsimp only
  simp only [vcDeclList_nil_mk]
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk]
  simp only [vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  refine ⟨by gz_decls, by gz_decls, rfl, ?_⟩
  -- va_start(va, format);
  have hslotA := gzwa_stackSlotExt_allocAt (m := m) (init := fun _ => MemByte.undef) hle
    (by rw [sizeofTy_vaList, ptrDiffLimit_val]; decide : max 1 (sizeofTy prog.tags CTy.vaList) < ptrDiffLimit)
    (by rw [alignofTy_vaList]; decide : 0 < max 1 (alignofTy prog.tags CTy.vaList)) hba
  have hbA := allocAt_blocks_eq m bid hle (max 1 (sizeofTy prog.tags CTy.vaList))
    (max 1 (alignofTy prog.tags CTy.vaList)) .rw .stack base (fun _ => MemByte.undef)
    (by rw [sizeofTy_vaList, ptrDiffLimit_val]; decide) (by rw [alignofTy_vaList]; decide) hba
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_vaStart_mk, vcExprR_vaStart_mk]
  refine ⟨rfl, ?_⟩
  dsimp only [List.lookup, String.reduceBEq, ↓reduceIte]
  refine ⟨rfl, ?_⟩
  rw [show List.replicate (sizeofTy prog.tags CTy.vaList) (MemByte.byte 1) = List.replicate 24 (.byte 1) by
    rw [sizeofTy_vaList]]
  obtain ⟨mB, hw⟩ := writeBytes_eq_some (off := 0) (bs := List.replicate 24 (.byte 1)) hbA rfl (by rw [inBounds_iff]; exact ⟨by decide, by simp [sizeofTy_vaList]⟩)
  rw [hw]
  dsimp only
  have hslotB := gzwa_stackSlotExt_write hslotA hw
  have hbB := writeBytes_blocks_eq hbA hw
  have hrdB : mB.readBytes bid 0 24 = some (List.replicate 24 (.byte 1)) := by
    have := readBytes_writeBytes_same hbA hw; simpa using this
  have hread : Sem.readVal prog.tags mB bid 0 .vaList = some (.vaList true) := by
    unfold Sem.readVal; simp only [CTy.unqual, sizeofTy_vaList, hrdB]; decide
  -- ret = gzvprintf(file, format, va);
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_call_mk]
  unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gzvprintf ?_
  (try dsimp only [CTy.unqual]); rw [hctr]
  refine ⟨V.sym_eq, V.retTy_eq.symm, by rw [V.paramTys_eq], V.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, hfn_ne, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, hfm_ne, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_none]
  dsimp only [List.lookup, String.reduceBEq, ↓reduceIte]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual]
  refine ⟨rfl, ⟨_, hbB⟩, ⟨fun p hp => absurd hp List.not_mem_nil, ?_⟩⟩
  rw [hread]
  dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hco : ∀ t1 t2 t3 : CTy, Sem.coerceCallArgs mB V.spec.paramTys V.spec.variadic
      [(file, t1), (fmtPtr, t2), (.vaList true, t3)] = some [file, fmtPtr, .vaList true] := by
    intro t1 t2 t3
    have hc1 := htf.castVal_self mB
    have hc2 := htm.castVal_self mB
    have hc3 : Sem.castVal mB CTy.vaList (.vaList true) = some (.vaList true) := by
      first | rfl | decide | (unfold Sem.castVal; simp [CTy.unqual, CTy.isVoid, CTy.intKind?])
    rw [V.paramTys_eq, V.variadic_eq]
    simp only [gzwriteTU_fn_gzvprintf, List.map, Sem.coerceCallArgs, Bool.false_eq_true, ↓reduceIte, List.length,
      beq_self_eq_true, guard, List.zip, List.zipWith, List.mapM, List.mapM.loop, hc1, hc2, hc3]
    rfl
  rw [hco]
  dsimp only
  rw [V.pre_eq]
  have hpreV := gzwa_vpPre_of_pfPre hpre0
  refine ⟨gzwaPre_mono (fun file own args hslot hx => gzwa_extraVp_mono file own args hslot hx) hslotB hpreV,
    fun rv m5 os5 hpo => ?_⟩
  rw [V.post_eq] at hpo
  obtain ⟨r, rfl⟩ := hpo.1
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, ?_⟩
  refine vcCast_int rfl ⟨vst_int _, vcBindVal_int_intro ?_⟩
  dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  -- va_end(va);
  have hst5 := (gzwaPost_stack hslotB hpreV hpo).2.1 bid (.head _) _ hbB rfl
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_vaEnd_mk, vcExprR_vaEnd_mk]
  refine ⟨rfl, ?_⟩
  dsimp only [List.lookup, String.reduceBEq, ↓reduceIte]
  refine ⟨rfl, ?_⟩
  rw [show List.replicate (sizeofTy prog.tags CTy.vaList) MemByte.undef = List.replicate 24 .undef by
    rw [sizeofTy_vaList]]
  obtain ⟨m6, hw6⟩ := writeBytes_eq_some (off := 0) (bs := List.replicate 24 .undef) hst5 rfl (by rw [inBounds_iff]; exact ⟨by decide, by simp [sizeofTy_vaList]⟩)
  rw [hw6]
  dsimp only
  -- return ret;
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcReturn_int rfl ?_
  dsimp only [SymState.exitFn, List.map]
  have hstk6 : ∃ blk, m6.blocks bid = some blk ∧ blk.kind = .stack := ⟨_, writeBytes_blocks_eq hst5 hw6, rfl⟩
  rw [gzwa_freeStack_singleton hstk6]
  have hd := gzwaPost_drop hslotB hpreV hpo
  have hv : Sem.ofIntCast IntKind.i32 (valIntNum IntKind.i32 (BitVec.ofInt IntKind.i32.bits (valIntNum IntKind.i32 r))) =
      .int .i32 r := by
    simp [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits, BitVec.ofInt_toInt]
  rw [hv]
  refine gzwaPost_args rfl (gzwaPost_ext ?_ ?_ hd)
  · show m5.nextBlock ≤ m6.nextBlock
    rw [writeBytes_nextBlock hw6]; exact Nat.le_refl _
  · intro b
    show (if b ∈ [bid] then none else m6.blocks b) = (if b ∈ [bid] then none else m5.blocks b)
    split
    · rfl
    · rename_i hb; exact writeBytes_blocks_ne hw6 (fun he => hb (by simp [he]))

end Zlib.Proof.GzwriteApi
