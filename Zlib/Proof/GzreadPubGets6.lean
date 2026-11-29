import Zlib.Proof.GzreadPubGets5

/-! # `gzgets` tail, segment 4: `str = buf; left = (unsigned)len - 1;`; continuation `GzrpGetsTail5Hyp`
(the `if (left) do … while (…)` loop and the final `buf[0] = 0; return str;`) (`Zlib.Proof.GzreadPubGets6`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

abbrev gzrpGRegs5 (gz b : BlockId) (o : Int64) (bv : BitVec 32) (left : Nat) : RegEnv :=
  [("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("eol", .undef, (CTy.int IntKind.u8).ptr),
    ("str", .ptr b o, (CTy.int IntKind.i8).ptr), ("n", .undef, CTy.int IntKind.u32),
    ("left", .int .u32 (BitVec.ofNat 32 left), CTy.int IntKind.u32), ("len", .int .i32 bv, CTy.int IntKind.i32),
    ("buf", .ptr b o, (CTy.int IntKind.i8).ptr), ("file", .ptr gz 0, CTy.typedef "gzFile" (CTy.structTy "gzFile_s").ptr)]

/-- Named continuation (segment 5 on): the loop and the final store, with `str = buf` and
`left = len - 1`. -/
def GzrpGetsTail5Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) (LA : LoopAnn) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (b : BlockId) (o : Int64) (bv : BitVec 32) (k : ContPost)
    (m1 : Mem) (os1 : OSState) (gw1 : GzWitness),
    GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1 →
    GzrpGetsBuf m os gw b o bv →
    (strict = true → os1.readBudget.isSome = true) →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzgets (GzrpGetsPost prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, .ptr b o, .int .i32 bv]).onReturn →
    readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr k
      { regs := gzrpGRegs5 gw.gzBid b o bv (bv.toInt.toNat - 1), stack := [], mem := m1, os := os1 }
      ((gzrpGetsTail LA).drop 5)

theorem gzrp_vcBinary_u32_sub_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {a b : BitVec 32} {K : Val → CTy → Prop}
    (hk : K (.int .u32 (a - BitVec.ofInt 32 b.toInt)) (.int .u32)) :
    vcBinary cfg tags m .sub (.int .u32 a) (.int .u32) (.int .i32 b) (.int .i32) K := by
  have hua : IntKind.u32.usualArith IntKind.i32 = .u32 := rfl
  unfold vcBinary; dsimp only [CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum, Sem.ofIntCast]
  rw [hua]; simp only [IntKind.signed, IntKind.bits, Bool.false_eq_true, false_implies, ↓reduceIte, true_and]
  exact (show BitVec.ofInt 32 (↑a.toNat) - BitVec.ofInt 32 b.toInt = a - BitVec.ofInt 32 b.toInt by simp) ▸ hk

theorem gzrp_left_eq {bv : BitVec 32} (h1 : 1 ≤ bv.toInt) :
    bv - BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt = BitVec.ofNat 32 (bv.toInt.toNat - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hb := bv.isLt
  have hti : bv.toInt = (bv.toNat : Int) := by
    have := BitVec.toInt_eq_toNat_cond bv
    split at this <;> omega
  have h1' : (BitVec.ofInt 32 (BitVec.ofInt 32 1).toInt) = 1#32 := by decide
  rw [h1', BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [hti] at h1 ⊢
  simp only [Int.toNat_natCast]
  omega

theorem gzrp_gets_tail4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {strict : Bool} {contracts : ContractEnv} {LA : LoopAnn}
    (H5 : GzrpGetsTail5Hyp prog gEnv m0 os0 strict contracts LA) :
    GzrpGetsTail4Hyp prog gEnv m0 os0 strict contracts LA := by
  intro m os gw b o bv k m1 os1 gw1 hgw hmode St hbf hbud hk hsk
  have H5' := H5 m os gw b o bv k m1 os1 gw1 hgw hmode St hbf hbud hk hsk
  unfold gzrpGetsTail at H5' ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg] at H5' ⊢
  simp only [List.drop] at H5' ⊢
  -- str = buf;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, vcVarCont_some, isScalarPlaceTy_ptr, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨Val.noConfusion, rfl, ?_⟩
  try simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  refine vcCast_ptr_ptr ⟨vst_ptr _ _, fun o' ho' => ?_⟩
  subst ho'
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  -- left = (unsigned)len - 1;
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, vcVarCont_some, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  refine vcCast_i32_to_u32 ?_
  rw [vcExprR_lit_mk]
  refine gzrp_vcBinary_u32_sub_i32 ?_
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  try simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  refine vcCast_u32 ⟨vst_int _, fun bv' hbv' => ?_⟩
  subst hbv'
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  erw [gzrp_left_eq hbf.1]
  exact H5'

end Zlib.Proof.GzreadPub
