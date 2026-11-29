import Zlib.Proof.GzreadPubGets17

/-! # `gzgets` loop body, statements 8–13 (VC part): `memcpy(buf, state->x.next, n); state->x.have -= n;
state->x.next += n; state->x.pos += n; left -= n; buf += n;` (`Zlib.Proof.GzreadPubGets18`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

abbrev gzrpCopyL : List AnnStmt :=
  [.expr ((CExpr.var "memcpy").call [CExpr.var "buf", ((CExpr.var "state").arrow "x").member "next", CExpr.var "n"]),
    .expr (CExpr.assign AssignOp.subEq (((CExpr.var "state").arrow "x").member "have") (CExpr.var "n")),
    .expr (CExpr.assign AssignOp.addEq (((CExpr.var "state").arrow "x").member "next") (CExpr.var "n")),
    .expr (CExpr.assign AssignOp.addEq (((CExpr.var "state").arrow "x").member "pos") (CExpr.var "n")),
    .expr (CExpr.assign AssignOp.subEq (CExpr.var "left") (CExpr.var "n")),
    .expr (CExpr.assign AssignOp.addEq (CExpr.var "buf") (CExpr.var "n"))]

abbrev gzrpGStO (gz b : BlockId) (o : Int64) (bv : BitVec 32) (eolV nV leftV : Val) (boff : Int64) (mm : Mem)
    (oss : OSState) : SymState :=
  { regs := gzrpGRegsF gz b o bv eolV nV leftV boff, stack := [], mem := mm, os := oss }

theorem gzrp_gets_drop7 (LA : LoopAnn) : (gzrpGBL LA).drop 7 = gzrpCopyL := by
  unfold gzrpGBL gzrpGBody gzrpGLoop gzrpGetsTail
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg]
  simp only [List.drop]

theorem gzrp_copy_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cm : CallContract} {K : ContPost} {gz b ob : BlockId} {o : Int64}
    {bv : BitVec 32} {eolV : Val} {j k xh xOff : Nat} {mm : Mem} {oss : OSState} {vx : FieldVals} {p : BitVec 64}
    {oblk bblk : Block}
    (hcm : contracts "memcpy" = some cm) (hsym : cm.sym = "memcpy") (hret : cm.retTy = .ptr .void)
    (hpt : cm.paramTys = [.ptr .void, .ptr (.const_ .void), .int .u64]) (hva : cm.variadic = false)
    (hsx : StructAt prog.tags mm gz 0 gzFileSchema true vx)
    (hvn : vx "next" = some (.ptr ob (Int64.ofNat xOff))) (hvh : vx "have" = some (.int .u32 (BitVec.ofNat 32 xh)))
    (hvp : vx "pos" = some (.int .i64 p)) (hr : IntKind.i64.inRange (p.toInt + k) = true)
    (hbgz : b ≠ gz) (hbob : b ≠ ob) (hobgz : ob ≠ gz) (hob : mm.blocks ob = some oblk) (hxle : xOff + k ≤ oblk.size)
    (hble : ((o.toInt.toNat + j : Nat) : Int) + k ≤ bblk.size) (hk32 : k < 2 ^ 32)
    (hkl : k ≤ bv.toInt.toNat - 1 - j) (hL : bv.toInt.toNat - 1 - j < 2 ^ 32)
    (Hpre : cm.pre mm oss [.ptr b (Int64.ofNat (o.toInt.toNat + j)), .ptr ob (Int64.ofNat xOff),
      .int .u64 (BitVec.setWidth IntKind.u64.bits (BitVec.ofNat 32 k))])
    (HM : ∀ rv mM osM, cm.post mm oss [.ptr b (Int64.ofNat (o.toInt.toNat + j)), .ptr ob (Int64.ofNat xOff),
        .int .u64 (BitVec.setWidth IntKind.u64.bits (BitVec.ofNat 32 k))] rv mM osM →
      osM = oss ∧ (∀ x, x ≠ b → mM.blocks x = mm.blocks x) ∧
        ∃ bblkM : Block, mM.blocks b = some bblkM ∧ bblkM.size = bblk.size)
    (H : ∀ rv mM mN mH m4 (off' : Int64),
      cm.post mm oss [.ptr b (Int64.ofNat (o.toInt.toNat + j)), .ptr ob (Int64.ofNat xOff),
        .int .u64 (BitVec.setWidth IntKind.u64.bits (BitVec.ofNat 32 k))] rv mM oss →
      MemMutRange mM mN gz 0 4 → MemMutRange mN mH gz 8 16 → MemMutRange mH m4 gz 16 24 →
      StructAt prog.tags m4 gz 0 gzFileSchema true
        (((vx.set "have" (.int .u32 (BitVec.ofNat 32 xh - BitVec.ofNat 32 k))).set "next"
          (.ptr ob (Int64.ofNat (xOff + k)))).set "pos"
          (Sem.ofIntCast .i64 (valIntNum .i64 (p + BitVec.ofNat 64 k)))) →
      off'.toInt = ((o.toInt.toNat + j : Nat) : Int) + k →
      K.normal (gzrpGStO gz b o bv eolV (.int .u32 (BitVec.ofNat 32 k))
          (.int .u32 (BitVec.ofNat 32 (bv.toInt.toNat - 1 - j - k))) off' m4 oss)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr K
      (gzrpGSt gz b o bv eolV (.int .u32 (BitVec.ofNat 32 k)) j [] mm oss) gzrpCopyL := by
  -- memcpy
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_memcpy ?_
  simp only [CTy.unqual]; rw [hcm]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [gzrpGRegsF, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx gzrd_field_x_next (by decide) (fun _ hp => by cases hp)
    hvn ?_
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [gzrpGRegsF, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt, hva]; erw [gzrd_coerceCallArgs_memcpy]
  dsimp only
  refine ⟨Hpre, fun rv mM osM hpo => ?_⟩
  obtain ⟨hos, hother, bblkM, hbM, hbsz⟩ := HM rv mM osM hpo
  subst osM
  have hk' : (BitVec.ofNat 32 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32]
  have hsxM := hsx.of_blocks_eq (hother gz (Ne.symm hbgz))
  try dsimp only
  -- `state->x.have -= n;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile (fd := gzrdXHaveFd) h rfl List.not_mem_nil gzrd_field_x_have rfl ?_
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, vcVarCont_some, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  refine StructAt.vc_compound_write_match_at (fd := gzrdXHaveFd) (off := 0)
    (oldV := Val.int .u32 (BitVec.ofNat 32 xh)) rfl hsxM gzrd_field_x_have rfl rfl hvh (fun _ hp => by cases hp) ?_
  refine vcBinary_u32_sub_gr ?_
  refine vcCast_u32 ⟨vst_int _, fun mN _ hsN hmutN => ?_⟩
  change MemMutRange mM mN gz 0 4 at hmutN
  try dsimp only
  -- `state->x.next += n;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile (fd := gzrdXNextFd) h rfl List.not_mem_nil gzrd_field_x_next rfl ?_
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, vcVarCont_some, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  have hobN : mN.blocks ob = some oblk := by
    rw [hmutN.2.1 ob hobgz, hother ob (Ne.symm hbob)]; exact hob
  refine StructAt.vc_compound_write_match_at (fd := gzrdXNextFd) (off := 0)
    (oldV := .ptr ob (Int64.ofNat xOff)) rfl hsN gzrd_field_x_next rfl rfl
    (by simp [FieldVals.set, hvn]) (fun _ hp => by cases hp) ?_
  refine vcBinary_ptr_add_u8_u32_gr hobN (by rw [hk']; exact hxle) ?_
  refine vcCast_ptr_ptr ⟨vst_ptr _ _, fun mH _ hsH hmutH => ?_⟩
  change MemMutRange mN mH gz 8 16 at hmutH
  try dsimp only
  -- `state->x.pos += n;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile (fd := gzrdXPosFd) h rfl List.not_mem_nil gzrd_field_x_pos rfl ?_
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, vcVarCont_some, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  refine StructAt.vc_compound_write_match_at (fd := gzrdXPosFd) (off := 0)
    (oldV := .int .i64 p) rfl hsH gzrd_field_x_pos rfl rfl
    (by simp [FieldVals.set, hvp]) (fun _ hp => by cases hp) ?_
  refine gzrd_vcBinary_i64_add_u32 rfl (by rw [hk']; exact hr) ?_
  refine vcCast_int rfl ⟨@vst_int _ _ ⟨rfl⟩ _, fun m4 _ hs4 hmut4 => ?_⟩
  have e : (Int64.toInt 0).toNat = 0 := by decide
  rw [e] at hmut4
  try dsimp only
  -- `left -= n;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, vcVarCont_some, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨rfl, Val.noConfusion, rfl, ?_⟩
  rw [vcDiscardAssignStepCont_some]
  try refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  refine ⟨Val.noConfusion, (Zlib.Proof.GzreadDc.gzd_vcBinary_u32_sub_u32 hkl hL).mpr ?_⟩
  refine vcCast_u32 ⟨vst_int _, fun bv' hbv' => ?_⟩
  subst bv'
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  -- `buf += n;`
  have hb4 : m4.blocks b = some bblkM := by
    rw [hmut4.2.1 b hbgz, hmutH.2.1 b hbgz, hmutN.2.1 b hbgz]; exact hbM
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, vcVarCont_some, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨rfl, Val.noConfusion, rfl, ?_⟩
  rw [vcDiscardAssignStepCont_some]
  try refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?, CTy.decay]
  have hbl := block_size_lt_2_63 bblkM
  have hxo : (Int64.ofNat (o.toInt.toNat + j)).toInt = ((o.toInt.toNat + j : Nat) : Int) :=
    gzrp_i64_ofNat_toInt (by omega)
  refine ⟨Val.noConfusion, gzrd_vcBinary_ptr_add_i8 hb4 (by rw [hxo]; omega) (by rw [hxo, hk']; omega)
    (fun off' hoff' => ?_)⟩
  refine vcCast_ptr_ptr ⟨vst_ptr _ _, vcBindVal_ptr_intro ?_⟩
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [hk'] at hs4
  exact H rv mM mN mH m4 off' hpo hmutN hmutH hmut4 hs4 (by rw [hoff', hxo, hk'])

end Zlib.Proof.GzreadPub
