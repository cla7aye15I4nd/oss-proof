import Zlib.Proof.Trees.Flush.Block.Dyn

/-!
# `_tr_flush_block`, `level > 0`: dynamic-arm calls (`Zlib.Proof.TreesFlushBlockDyn2`)
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild Zlib.Proof.TreesBitlenSetup

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- The `compress_block(s, s->dyn_ltree, s->dyn_dtree)` call. -/
theorem tfb_dyn_call {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J : SymState → Prop)
    {m6 : Mem} {os : OSState} {st : BlockId} {bufPtr : Val} {storedLen : BV64} {last bvx : BV32}
    {olb slb : BV64} {sblk : Block} (hsb : m6.blocks st = some sblk)
    (hpre : TreesCompress.CompressBlockPre prog gEnv m0 os0 m6 os
      [.ptr st 0, .ptr st (Int64.ofNat 212), .ptr st (Int64.ofNat 2504)])
    (hk : ∀ m7, TreesCompress.CompressBlockPost prog gEnv m0 os0 m6 os
      [.ptr st 0, .ptr st (Int64.ofNat 212), .ptr st (Int64.ofNat 2504)] .void m7 os →
      J { regs := tfbRegsMin st bufPtr storedLen last bvx olb slb, stack := [], mem := m7, os := os }) :
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ J) { regs := tfbRegsMin st bufPtr storedLen last bvx olb slb, stack := [], mem := m6, os := os }
      tfbCallD := by
  let fcb := TreesCompress.compressBlockSpec h userExt
  rw [tfbCallD_eq, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_compress_block ?_
  dsimp only [CTy.unqual]; rw [tfb_ctr_compress h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fcb.sym_eq.symm, fcb.retTy_eq.symm, by rw [fcb.paramTys_eq], fcb.variadic_eq.symm, ?_⟩
  dsimp only [tfbRegsMin, tfbParamRegs]
  vc_steps
  refine vcExprR_arrow_array h.prog_tags_eq rfl hsb fd_dyn_ltree rfl (by decide) ?_
  rw [vcCast_ptr]; dsimp only [vcPureCast?]
  vc_steps
  refine vcExprR_arrow_array h.prog_tags_eq rfl hsb fd_dyn_dtree rfl (by decide) ?_
  rw [vcCast_ptr]; dsimp only [vcPureCast?]
  vc_steps
  have hco : Sem.coerceCallArgs m6 fcb.spec.paramTys fcb.spec.variadic
      [(Val.ptr st 0, (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr),
        (Val.ptr st (Int64.ofNat 212), ctDataConstTy.ptr), (Val.ptr st (Int64.ofNat 2504), ctDataConstTy.ptr)] =
      some [.ptr st 0, .ptr st (Int64.ofNat 212), .ptr st (Int64.ofNat 2504)] := by
    rw [fcb.paramTys_eq, fcb.variadic_eq]
    simp [treesTU_fn_compress_block, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid,
      CTy.intKind?, Sem.ofIntCast, IntKind.signed, ctDataConstTy, ctDataCTy]
  rw [hco]; dsimp only; rw [fcb.pre_eq]
  refine ⟨hpre, fun rv m' os' hpost => ?_⟩
  rw [fcb.post_eq] at hpost
  have hpost' := hpost
  obtain ⟨hrv, hos, _⟩ := hpost'
  subst hrv hos
  exact hk m' hpost

theorem tfb_ctr_sat {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (trFlushBlockSpecEnv h userExt).toContracts "send_all_trees" =
      some (TreesSend.sendAllTreesSpec h userExt).spec.toCallContract := by
  have e1 : (biWindupSpec h userExt).spec.sym = "bi_windup" := (biWindupSpec h userExt).sym_eq
  have e2 : (initBlockSpec h userExt).spec.sym = "init_block" := (initBlockSpec h userExt).sym_eq
  have e3 : (TreesSend.sendAllTreesSpec h userExt).spec.sym = "send_all_trees" := (TreesSend.sendAllTreesSpec h userExt).sym_eq
  have e4 : (TreesCompress.compressBlockSpec h userExt).spec.sym = "compress_block" := (TreesCompress.compressBlockSpec h userExt).sym_eq
  have e5 : (trStoredBlockRawSpec h userExt).spec.sym = "_tr_stored_block" := (trStoredBlockRawSpec h userExt).sym_eq
  rw [SpecEnv.toContracts_apply]; dsimp only [trFlushBlockSpecEnv, Zlib.Proof.SpecEnv.insert, insertSpec]
  rw [e1, e2, e3, e4, e5]
  simp

/-- The `send_all_trees(s, lcodes, dcodes, blcodes)` call. -/
theorem tfb_sat_call {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (J : SymState → Prop)
    {m5 : Mem} {os : OSState} {st : BlockId} {bufPtr : Val} {storedLen : BV64} {last bvx : BV32}
    {olb slb : BV64} {sblk : Block} {maxL maxD mbi : Nat}
    (hbvx : bvx = BitVec.ofInt IntKind.i32.bits (mbi : Int)) (hsb : m5.blocks st = some sblk)
    (hmL : Sem.readVal prog.tags m5 st (Int64.ofNat 2912) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (maxL : Int))))
    (hmD : Sem.readVal prog.tags m5 st (Int64.ofNat 2936) (.int .i32) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (maxD : Int))))
    (hL : maxL < 2 ^ 30) (hD : maxD < 2 ^ 30) (hB : mbi < 2 ^ 30)
    (hpre : TreesSend.SendAllTreesPre prog gEnv m0 os0 m5 os
      [.ptr st 0, .int .i32 (BitVec.ofInt IntKind.i32.bits ((maxL : Int) + 1)),
        .int .i32 (BitVec.ofInt IntKind.i32.bits ((maxD : Int) + 1)),
        .int .i32 (BitVec.ofInt IntKind.i32.bits ((mbi : Int) + 1))])
    (hk : ∀ m6, TreesSend.SendAllTreesPost prog gEnv m0 os0 m5 os
      [.ptr st 0, .int .i32 (BitVec.ofInt IntKind.i32.bits ((maxL : Int) + 1)),
        .int .i32 (BitVec.ofInt IntKind.i32.bits ((maxD : Int) + 1)),
        .int .i32 (BitVec.ofInt IntKind.i32.bits ((mbi : Int) + 1))] .void m6 os →
      J { regs := tfbRegsMin st bufPtr storedLen last bvx olb slb, stack := [], mem := m6, os := os }) :
    vcStmtGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (kJ J) { regs := tfbRegsMin st bufPtr storedLen last bvx olb slb, stack := [], mem := m5, os := os }
      tfbSAT := by
  subst hbvx
  let fsa := TreesSend.sendAllTreesSpec h userExt
  rw [tfbSAT_eq, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_send_all_trees ?_
  dsimp only [CTy.unqual]; rw [tfb_ctr_sat h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fsa.sym_eq.symm, fsa.retTy_eq.symm, by rw [fsa.paramTys_eq], fsa.variadic_eq.symm, ?_⟩
  dsimp only [tfbRegsMin, tfbParamRegs] at hk ⊢
  rw [vcCallArgs_cons_mk]; refine vcR_var rfl (by decide) Val.noConfusion ?_
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
  refine TreesBlTree.vcExprR_stDesc_maxCode h.prog_tags_eq rfl hsb fd_l_desc rfl (by decide) hmL ?_
  rw [vcExprR_lit_mk]
  refine vcBin_i32_arith (a := maxL) (b := 1) (res := (maxL : Int) + 1) (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl
    (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) (by omega) ?_
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
  refine TreesBlTree.vcExprR_stDesc_maxCode h.prog_tags_eq rfl hsb fd_d_desc rfl (by decide) hmD ?_
  rw [vcExprR_lit_mk]
  refine vcBin_i32_arith (a := maxD) (b := 1) (res := (maxD : Int) + 1) (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl
    (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) (by omega) ?_
  rw [vcCallArgs_cons_mk, vcExprR_binary_mk]
  refine vcR_var rfl (by decide) Val.noConfusion ?_
  rw [vcExprR_lit_mk]
  refine vcBin_i32_arith (a := mbi) (b := 1) (res := (mbi : Int) + 1) (Or.inl ⟨rfl, rfl⟩) rfl rfl rfl
    (bv32_valIntNum (by omega) (by omega)) (by decide) (by omega) (by decide) (by omega) ?_
  rw [vcCallArgs_nil_mk]; dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hco : Sem.coerceCallArgs m5 fsa.spec.paramTys fsa.spec.variadic
      [(.ptr st 0, .ptr (.typedef "deflate_state" (.structTy "internal_state"))),
       (.int .i32 (BitVec.ofInt IntKind.i32.bits ((maxL : Int) + 1)), .int .i32),
       (.int .i32 (BitVec.ofInt IntKind.i32.bits ((maxD : Int) + 1)), .int .i32),
       (.int .i32 (BitVec.ofInt IntKind.i32.bits ((mbi : Int) + 1)), .int .i32)] =
      some [.ptr st 0, .int .i32 (BitVec.ofInt IntKind.i32.bits ((maxL : Int) + 1)),
        .int .i32 (BitVec.ofInt IntKind.i32.bits ((maxD : Int) + 1)),
        .int .i32 (BitVec.ofInt IntKind.i32.bits ((mbi : Int) + 1))] := by
    rw [fsa.paramTys_eq, fsa.variadic_eq]
    simp [treesTU_fn_send_all_trees, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid,
      CTy.intKind?, Sem.ofIntCast, IntKind.signed]
    refine ⟨?_, ?_, ?_⟩ <;> rw [Int.bmod_eq_of_le (by omega) (by omega)]
  rw [hco]; dsimp only; rw [fsa.pre_eq]
  refine ⟨hpre, fun rv m' os' hpost => ?_⟩
  rw [fsa.post_eq] at hpost
  have hpost' := hpost
  obtain ⟨hrv, hos, _⟩ := hpost'
  subst hrv hos
  exact hk m' hpost

end Zlib.Proof.TreesFlushBlock
