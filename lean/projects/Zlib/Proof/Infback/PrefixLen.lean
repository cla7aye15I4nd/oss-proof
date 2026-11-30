import Zlib.Proof.Infback.PrefixSub

/-!
# `Zlib.Proof.InfbackPrefixLen` — Subtable Switch, Loop 8 Completeness, & Statement `[11]`

Proves `p_stage3_subtable_switch`, `p_stage3_hcomp_l8`, and `p_stage3_after_len_upd`
preserving `RootSlotExact`, `SubSlotExact`, and `SubtableBitsPrefix` across Loop 7.
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inftrees Zlib.Proof
open Zlib.Proof.Math.Inftrees Zlib.Proof.InftreesStage3

local macro "vc_split" : tactic => `(tactic| (
  try simp only [vcBranch_i32_one, vcBranch_i32_zero]
  try simp only [vcBranch_ite_decide, vcBranch_ite_bool, vcBranch_bool_not, vcBranch_ite_int,
    vcBranch_int, vcBranch_ptr, vcBranch_null, vcBranch_fnPtr,
    bv32_ite_decide_ne_zero, bv32_ite_decide_eq_zero,
    ite_one_zero_ne_zero, bv32_ne_zero_iff, beq_iff_eq, Int.ofNat_inj,
    decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  constructor))

local macro "by_contra " h:ident : tactic =>
  `(tactic| refine Classical.byContradiction fun $h => ?_)

/-! ## 1. Subtable Switch (`p_stage3_subtable_switch`) -/

private theorem p_stage3_subtable_after_guard {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init m : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (fr : TableFrame ctx) (k : ContPost)
    {rv : TableRegVals} {mx root used huffNext symNext : Nat} {leftOut : Int}
    (hv_root : rv.v_root = .int .u32 (BitVec.ofNat IntKind.u32.bits root))
    (hv_huff : rv.v_huff = .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext))
    (hv_mask : rv.v_mask = .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root - 1)))
    (heff : fr.eff m)
    (h1r : 1 ≤ root) (hmx15 : mx ≤ 15) (h2r_used : 2 ^ root ≤ used)
    (hhuff_lt : huffNext < 2 ^ 16)
    (htp : Sem.readVal prog.tags m ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (hco1 : 1 ≤ currOf ctx.f ctx.codesVal.toNat root symNext)
    (hco_le : currOf ctx.f ctx.codesVal.toNat root symNext + root ≤ mx)
    (hcodes_ok : ctx.typeCode.toNat = 0 → used + 2 ^ currOf ctx.f ctx.codesVal.toNat root symNext ≤ 128)
    (hu1 : ctx.typeCode.toNat = 1 → used + 2 ^ currOf ctx.f ctx.codesVal.toNat root symNext ≤ 1332)
    (hu2 : ctx.typeCode.toNat = 2 → used + 2 ^ currOf ctx.f ctx.codesVal.toNat root symNext ≤ 400)
    (hk_norm : ∀ (m' : Mem),
      let currOut := currOf ctx.f ctx.codesVal.toNat root symNext
      let used' := used + 2 ^ currOut
      let low' := huffNext % 2 ^ root
      MemMutRange m m' ctx.tb (ctx.toff.toInt.toNat + 4 * low') (ctx.toff.toInt.toNat + 4 * (low' + 1)) →
      SlotValid prog.tags m' ctx.tb ctx.toff root used' (decide (ctx.typeCode.toNat = 2)) low' →
      Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low')) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 currOut)) →
      Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low' + 1)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 root)) →
      Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low' + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 used)) →
      k.normal ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { rv with
          v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
          v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * used)),
          v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits currOut),
          v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits leftOut),
          v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits used'),
          v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits low') },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m', os⟩) :
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { rv with
          v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
          v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * used)),
          v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits (currOf ctx.f ctx.codesVal.toNat root symNext)),
          v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits leftOut),
          v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits (used + 2 ^ currOf ctx.f ctx.codesVal.toNat root symNext)) },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
      ((subtableBlockList prog).drop 7) := by
  let currOut := currOf ctx.f ctx.codesVal.toNat root symNext
  let used' := used + 2 ^ currOut
  let low' := huffNext % 2 ^ root
  have hpow_r_le : 2 ^ root ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_co_pos : 1 ≤ 2 ^ currOut := Nat.two_pow_pos currOut
  have hmask_and := mask_and_mod_lt huffNext root
  have htbl0 := fr.arraySlice_tb heff
  have hu_cap' : used + 2 ^ currOut ≤ ctx.cap := by
    have hle := ctx.htc_le; have hmin := ctx.hcap_min
    rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with h0 | h1 | h2
    · have := hcodes_ok h0; rw [h0] at hmin; simp only [inflateTableMinCap] at hmin; dsimp only [currOut]; omega
    · have := hu1 h1; rw [h1] at hmin; simp only [inflateTableMinCap] at hmin; dsimp only [currOut]; omega
    · have := hu2 h2; rw [h2] at hmin; simp only [inflateTableMinCap] at hmin; dsimp only [currOut]; omega
  have hused_1332 : used ≤ 1332 := by
    have hle := ctx.htc_le
    rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with
      h0 | h1 | h2
    · have h0' : used + 2 ^ currOut ≤ 128 := hcodes_ok h0; omega
    · have h1' : used + 2 ^ currOut ≤ 1332 := hu1 h1; omega
    · have h2' : used + 2 ^ currOut ≤ 400 := hu2 h2; omega
  have hlow_cap : low' < ctx.cap := by have := hmask_and.2; dsimp only [low']; omega
  have hbin := inBounds_iff.mp ctx.htb_inB
  have hszlt := ctx.tblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have ho_base : (Int64.ofInt (ctx.toff.toInt + 4 * (low' : Int))).toInt = ctx.toff.toInt + 4 * (low' : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hoff0 : Int64.ofInt ((Int64.ofInt (ctx.toff.toInt + 4 * (low' : Int))).toInt + (0 : Nat)) =
      Int64.ofInt (ctx.toff.toInt + 4 * (low' : Int) + (0 : Nat)) := by rw [ho_base]
  have hoff1 : Int64.ofInt ((Int64.ofInt (ctx.toff.toInt + 4 * (low' : Int))).toInt + (1 : Nat)) =
      Int64.ofInt (ctx.toff.toInt + 4 * (low' : Int) + (1 : Nat)) := by rw [ho_base]
  have hoff2 : Int64.ofInt ((Int64.ofInt (ctx.toff.toInt + 4 * (low' : Int))).toInt + (2 : Nat)) =
      Int64.ofInt (ctx.toff.toInt + 4 * (low' : Int) + 2) := by rw [ho_base]; rfl
  obtain ⟨m1, hwr_op, htbl1, hmut_op, hrd_op⟩ :=
    arraySlice_write_code_u8 htbl0 hlow_cap (Or.inl rfl) (BitVec.ofNat 8 currOut)
  obtain ⟨m2, hwr_bi, htbl2, hmut_bi, hrd_bi⟩ :=
    arraySlice_write_code_u8 htbl1 hlow_cap (Or.inr rfl) (BitVec.ofNat 8 root)
  obtain ⟨m3, hwr_va, _, hmut_va, hrd_va⟩ :=
    arraySlice_write_code_u16 htbl2 hlow_cap (BitVec.ofNat 16 used)
  have hmut_all : MemMutRange m m3 ctx.tb
      (ctx.toff.toInt.toNat + 4 * low') (ctx.toff.toInt.toNat + 4 * (low' + 1)) :=
    ((hmut_op.widen (by omega) (by omega)).trans (hmut_bi.widen (by omega) (by omega))).trans
      (hmut_va.widen (by omega) (by omega))
  have heff1 : fr.eff m1 := heff.step_memMutRange_gen hmut_op
    (by rcases htbl0.blkProps with ⟨bk, hb, _⟩; simp [hb]) (Or.inr (mem_mutRanges_tb (by omega) (by omega)))
  have heff2 : fr.eff m2 := heff1.step_memMutRange_gen hmut_bi
    (by rcases htbl1.blkProps with ⟨bk, hb, _⟩; simp [hb]) (Or.inr (mem_mutRanges_tb (by omega) (by omega)))
  have hsz8c : sizeofTy prog.tags codeCTy.ptr = 8 := sizeofTy_ptr prog.tags codeCTy
  have htp_m1 : Sem.readVal prog.tags m1 ctx.tpb ctx.tpo codeCTy.ptr = some (.ptr ctx.tb ctx.toff) := by
    rcases (fr.typedCell_tpb heff) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
    injection hpt with h1 h2; subst h1 h2
    have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
    rw [hsz8] at htpin; have htpinB := inBounds_iff.mp htpin
    exact (readVal_eq_of_memMutRange_disj_bytes hmut_op htpbk ctx.hdisj_tp_tb htpinB.1 hbin.1
      (by omega) (by omega) htpinB.1 (Nat.le_refl _) (by rw [hsz8c]; exact Nat.le_refl _) htpinB.2).trans htp
  have htp_m2 : Sem.readVal prog.tags m2 ctx.tpb ctx.tpo codeCTy.ptr = some (.ptr ctx.tb ctx.toff) := by
    rcases (fr.typedCell_tpb heff1) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
    injection hpt with h1 h2; subst h1 h2
    have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
    rw [hsz8] at htpin; have htpinB := inBounds_iff.mp htpin
    exact (readVal_eq_of_memMutRange_disj_bytes hmut_bi htpbk ctx.hdisj_tp_tb htpinB.1 hbin.1
      (by omega) (by omega) htpinB.1 (Nat.le_refl _) (by rw [hsz8c]; exact Nat.le_refl _) htpinB.2).trans htp_m1
  have hadd_low0 := evalPtrAdd_codeCTy (cfg := zlibPointerConfig) htbl0 (show low' ≤ ctx.cap by omega)
  have hadd_low1 := evalPtrAdd_codeCTy (cfg := zlibPointerConfig) htbl1 (show low' ≤ ctx.cap by omega)
  have hadd_low2 := evalPtrAdd_codeCTy (cfg := zlibPointerConfig) htbl2 (show low' ≤ ctx.cap by omega)
  have hdiff2 := evalPtrDiff_codeCTy (cfg := zlibPointerConfig) htbl2 (show used ≤ ctx.cap by omega)
  have hfl_op : fieldLayout? prog.tags codeCTy "op" = some (0, .int .u8) :=
    (codeCTyLayoutOK_of_init ctx.h).fieldLayoutSome ⟨"op", 0, .int .u8, 1, 1⟩ (by simp [codeCTySchema, codeSchema])
  have hfl_bi : fieldLayout? prog.tags codeCTy "bits" = some (1, .int .u8) :=
    (codeCTyLayoutOK_of_init ctx.h).fieldLayoutSome ⟨"bits", 1, .int .u8, 1, 1⟩ (by simp [codeCTySchema, codeSchema])
  have hfl_va : fieldLayout? prog.tags codeCTy "val" = some (2, .int .u16) :=
    (codeCTyLayoutOK_of_init ctx.h).fieldLayoutSome ⟨"val", 2, .int .u16, 2, 2⟩ (by simp [codeCTySchema, codeSchema])
  have htp_blk0 : ∃ blk, m.blocks ctx.tpb = some blk := by
    rcases (fr.typedCell_tpb heff) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; exact ⟨bk, hb⟩
  have htp_blk1 : ∃ blk, m1.blocks ctx.tpb = some blk := by
    rcases (fr.typedCell_tpb heff1) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; exact ⟨bk, hb⟩
  have htp_blk2 : ∃ blk, m2.blocks ctx.tpb = some blk := by
    rcases (fr.typedCell_tpb heff2) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; exact ⟨bk, hb⟩
  have htb_blk0 : ∃ blk, m.blocks ctx.tb = some blk := by rcases htbl0.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have htb_blk1 : ∃ blk, m1.blocks ctx.tb = some blk := by rcases htbl1.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have htb_blk2 : ∃ blk, m2.blocks ctx.tb = some blk := by rcases htbl2.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have htp0' : Sem.readVal prog.tags m ctx.tpb ctx.tpo codeCTy.ptr = some (.ptr ctx.tb ctx.toff) := htp
  have ho1 : (Int64.ofInt (ctx.toff.toInt + 4 * (low' : Int) + 1)).toInt = ctx.toff.toInt + 4 * (low' : Int) + 1 :=
    int64_ofInt_toInt (by omega) (by omega)
  have h0_eq : Int64.ofInt (ctx.toff.toInt + 4 * (low' : Int) + (0 : Nat)) =
      Int64.ofInt (ctx.toff.toInt + 4 * (low' : Int)) := by congr 1; omega
  have h1_eq : Int64.ofInt (ctx.toff.toInt + 4 * (low' : Int) + (1 : Nat)) =
      Int64.ofInt (ctx.toff.toInt + 4 * (low' : Int) + 1) := by congr 1
  have hrd_m3 :
      Sem.readVal prog.tags m3 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low')) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 currOut)) ∧
      Sem.readVal prog.tags m3 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low' + 1)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 root)) := by
    rcases htbl1.blkProps with ⟨tbk1, htbk1, _, htin1, _⟩
    rcases htbl2.blkProps with ⟨tbk2, htbk2, _, htin2, _⟩
    rw [sizeofTy_codeCTy, Nat.mul_comm] at htin1 htin2
    have hin1B := inBounds_iff.mp htin1
    have hin2B := inBounds_iff.mp htin2
    have hrd_op_m2 : Sem.readVal prog.tags m2 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low')) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 currOut)) := by
      rw [readVal_eq_of_memMutRange_disj_u hmut_bi htbk1 (by rw [ho_base]; have := hin1B.1; omega)
        (by rw [ho_base]; simp only [IntKind.bytes, IntKind.bits]; omega)
        (by rw [ho_base]; simp only [IntKind.bytes, IntKind.bits]; omega)]
      rwa [h0_eq] at hrd_op
    refine ⟨?_, ?_⟩
    · rw [readVal_eq_of_memMutRange_disj_u hmut_va htbk2 (by rw [ho_base]; have := hin2B.1; omega)
        (by rw [ho_base]; simp only [IntKind.bytes, IntKind.bits]; omega)
        (by rw [ho_base]; simp only [IntKind.bytes, IntKind.bits]; omega)]
      exact hrd_op_m2
    · rw [readVal_eq_of_memMutRange_disj_u hmut_va htbk2 (by rw [ho1]; omega)
        (by rw [ho1]; simp only [IntKind.bytes, IntKind.bits]; omega)
        (by rw [ho1]; simp only [IntKind.bytes, IntKind.bits]; omega)]
      rwa [h1_eq] at hrd_bi
  have hslot_low : SlotValid prog.tags m3 ctx.tb ctx.toff root used' (decide (ctx.typeCode.toNat = 2)) low' := by
    refine ⟨currOut, root, used, hrd_m3.1, hrd_m3.2, hrd_va, by omega, by omega, by omega, ?_⟩
    rw [decide_eq_true hmask_and.2]
    exact codeSlotEntryValid_subtable h1r hco1 (by omega) h2r_used (Nat.le_refl _)
  simp only [val_u8_ofNat_eq] at hwr_op hwr_bi
  simp only [val_u16_ofNat_eq] at hwr_va
  dsimp only [subtableBlockList_eq, rawSubtableStmts, rawLoop7Stmts, rawInflateTableStmts,
    inftreesTU_fn_inflate_table, inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux,
    List.append, List.contains, List.elem, List.any, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [vcExprR_binary_mk, vcExprR_var_mk, vcVarCont_some,
    vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some, hv_huff, hv_mask,
    RegEnv.lookup, mkTableRegs_set_low, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    Sem.assignOpToBin?,
    vcBinary_u32_bitAnd_u32 (show huffNext < 2 ^ 32 by omega) (show 2 ^ root - 1 < 2 ^ 32 by omega),
    hmask_and.1, vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
  vc_bind
  dsimp only [low', currOut] at hadd_low0 hadd_low1 hadd_low2 hoff0 hoff1 hoff2 hwr_op hwr_bi hwr_va
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
  simp only [vcExprL_member_mk, vcExprL_index_mk, vcExprR_paren_mk, vcExprR_deref_mk,
    vcExprR_var_mk, vcExprR_cast_mk, vcVarCont_some,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay, isAggTy, isNonAggRvalTy,
    List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
    vcReadDerefPlace, htp_blk0, htp0', valAsInt_u32_bits (huffNext % 2 ^ root) (by omega), hadd_low0,
    hfl_op, hoff0, vcCast_int, vcPureCast_u8_of_u32 (n := currOf ctx.f ctx.codesVal.toNat root symNext) (by omega), vcPureCast_u8_of_u8,
    vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, htb_blk0, hwr_op]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
  simp only [vcExprL_member_mk, vcExprL_index_mk, vcExprR_paren_mk, vcExprR_deref_mk,
    vcExprR_var_mk, vcExprR_cast_mk, vcVarCont_some, hv_root,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay, isAggTy, isNonAggRvalTy,
    List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
    vcReadDerefPlace, htp_blk1, htp_m1, valAsInt_u32_bits (huffNext % 2 ^ root) (by omega), hadd_low1,
    hfl_bi, hoff1, vcCast_int, vcPureCast_u8_of_u32 (n := root) (by omega), vcPureCast_u8_of_u8,
    vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, htb_blk1, hwr_bi]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
  simp only [vcExprL_member_mk, vcExprL_index_mk, vcExprR_paren_mk, vcExprR_deref_mk,
    vcExprR_binary_mk, vcExprR_var_mk, vcExprR_cast_mk, vcVarCont_some,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay, isAggTy, isNonAggRvalTy,
    List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
    vcReadDerefPlace, htp_blk2, htp_m2, valAsInt_u32_bits (huffNext % 2 ^ root) (by omega), hadd_low2,
    hfl_va, hoff2, vcBinary_ptr_sub_ptr hdiff2,
    vcCast_int, vcPureCast_u16_of_i64 (n := used) (by omega), vcPureCast_u16_of_u16,
    vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u16_eq, htb_blk2, hwr_va]
  have hdone := hk_norm m3 hmut_all hslot_low hrd_m3.1 hrd_m3.2 hrd_va
  rwa [hv_root, hv_huff, hv_mask] at hdone

private theorem p_stage3_subtable_post_loop10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init m : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx) (k : ContPost)
    (hk_ret : ∀ rv m_ret os_ret,
      InfbackTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    {mx root lenNext curr used huffNext nextOff symNext : Nat}
    {v_left0 v_incr0 v_fill0 v_low0 v_base0 v_extra0 v_match0 : Val}
    (heff : fr.eff m) (h1r : 1 ≤ root) (hmx15 : mx ≤ 15) (h2r_used : 2 ^ root ≤ used)
    (hused_1332 : used ≤ 1332) (hlen_at : lenNext = lenAt ctx.f ctx.codesVal.toNat symNext)
    (hmx_eq : mx = mxl ctx.f ctx.codesVal.toNat) (hhuff_lt : huffNext < 2 ^ 16)
    (htp : Sem.readVal prog.tags m ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (hbp : Sem.readVal prog.tags m ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0)))
    (hcodes_ok : ctx.typeCode.toNat = 0 → used + 2 ^ currOf ctx.f ctx.codesVal.toNat root symNext ≤ 128)
    (currOut : Nat) (leftOut : Int) (hco1 : 1 ≤ currOut) (hco_le : currOut + root ≤ mx)
    (hco_sl : currOut = (SL (rem ctx.f ctx.codesVal.toNat symNext) root mx (lenNext - root) ((2 ^ (lenNext - root) : Nat) : Int)).1)
    (hk_norm : ∀ (leftOut : Int) (m' : Mem),
      let currOut := currOf ctx.f ctx.codesVal.toNat root symNext
      let used' := used + 2 ^ currOut
      let low' := huffNext % 2 ^ root
      (ctx.typeCode.toNat = 0 → used' ≤ 128) → (ctx.typeCode.toNat = 1 → used' ≤ 1332) →
      (ctx.typeCode.toNat = 2 → used' ≤ 400) →
      MemMutRange m m' ctx.tb (ctx.toff.toInt.toNat + 4 * low') (ctx.toff.toInt.toNat + 4 * (low' + 1)) →
      SlotValid prog.tags m' ctx.tb ctx.toff root used' (decide (ctx.typeCode.toNat = 2)) low' →
      Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low')) (.int .u8) = some (.int .u8 (BitVec.ofNat 8 currOut)) →
      Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low' + 1)) (.int .u8) = some (.int .u8 (BitVec.ofNat 8 root)) →
      Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low' + 2)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 used)) →
      k.normal ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenNext),
          v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits symNext),
          v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ curr)),
          v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
          v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
          v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits currOut),
          v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
          v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits leftOut),
          v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits used'),
          v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext),
          v_incr := v_incr0, v_fill := v_fill0,
          v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits low'),
          v_mask := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root - 1)),
          v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * used)),
          v_base := v_base0, v_extra := v_extra0, v_match := v_match0 },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m', os⟩) :
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenNext),
          v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits symNext),
          v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ curr)),
          v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
          v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
          v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits currOut),
          v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
          v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits leftOut),
          v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits used),
          v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext),
          v_incr := v_incr0, v_fill := v_fill0, v_low := v_low0,
          v_mask := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root - 1)),
          v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * used)),
          v_base := v_base0, v_extra := v_extra0, v_match := v_match0 },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
      ((subtableBlockList prog).drop 5) := by
  let rv : TableRegVals :=
    { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenNext),
      v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits symNext),
      v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ curr)),
      v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
      v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
      v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits curr),
      v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
      v_left := v_left0,
      v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits used),
      v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext),
      v_incr := v_incr0, v_fill := v_fill0, v_low := v_low0,
      v_mask := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root - 1)),
      v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * nextOff)),
      v_base := v_base0, v_extra := v_extra0, v_match := v_match0 }
  have hco_eq : currOut = currOf ctx.f ctx.codesVal.toNat root symNext := by
    unfold currOf; rw [← hlen_at, ← hmx_eq]; exact hco_sl
  subst hco_eq
  let currOut := currOf ctx.f ctx.codesVal.toNat root symNext
  have hno_ov := used_step_no_overflow (used := used) (curr := currOut)
    (by unfold ENOUGH_LENS; omega) (by unfold MAXBITS; omega)
  have ret_pos1 : k.onReturn (.int .i32 (BitVec.ofInt 32 1))
      (m.freeStack [fr.offsBid, fr.countBid, fr.hereBid]) os := by
    apply hk_ret
    apply infbackTablePost_of_nonzero (by decide)
    have hexit_eff := fr.to_exit_eff heff
    have hfree_eq := freeStack_three_eq_dropBlks fr heff
    have htp_ret : Sem.readVal prog.tags (m.freeStack [fr.offsBid, fr.countBid, fr.hereBid])
        ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) := by
      rw [hfree_eq, readVal_eq_of_blocks_eq prog.tags
        (dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.htpb_blk))]; exact htp
    have hbp_ret : Sem.readVal prog.tags (m.freeStack [fr.offsBid, fr.countBid, fr.hereBid])
        ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0)) := by
      rw [hfree_eq, readVal_eq_of_blocks_eq prog.tags
        (dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.hbpb_blk))]; exact hbp
    exact ctx.post_err_of_exit (r := BitVec.ofInt 32 1) (Or.inr (by decide)) hexit_eff htp_ret hbp_ret
  let rest7 := (subtableBlockList prog).drop 7
  have hdrop5 : (subtableBlockList prog).drop 5 =
      ((subtableBlockList prog).drop 5).take 2 ++ rest7 := rfl
  rw [hdrop5]
  dsimp only [append_eq, subtableBlockList_eq, rawSubtableStmts, rawLoop7Stmts, rawInflateTableStmts,
    inftreesTU_fn_inflate_table, inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux,
    List.append, List.contains, List.elem, List.any, List.drop, List.take]
  rw [← append_eq]
  dsimp only [currOut] at hno_ov
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_var_mk, vcVarCont_some,
    vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
    RegEnv.lookup, mkTableRegs_set_used, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    Sem.ofIntCast, Sem.assignOpToBin?,
    vcBinary_u32_shl_one (k := currOf ctx.f ctx.codesVal.toNat root symNext) (by omega),
    vcBinary_u32_add_u32 (a := used) (b := 2 ^ currOf ctx.f ctx.codesVal.toNat root symNext) hno_ov.2.2,
    vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
  vc_bind
  rw [vcStmtListGen_cons_of_ne_nil (drop_subtable_ne_nil prog (by omega)), vcStmtGen_ifStmt_none_mk]
  have hlens_lu := fnStatics_lookup_enum_none ctx (name := "LENS")
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hdists_lu := fnStatics_lookup_enum_none ctx (name := "DISTS")
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlens_en : Sem.enumConst? prog.tags "LENS" = some 1 := ctx.h.prog_tags_eq ▸ enumConst_LENS
  have hdists_en : Sem.enumConst? prog.tags "DISTS" = some 2 := ctx.h.prog_tags_eq ▸ enumConst_DISTS
  have hsc_ct : isScalarPlaceTy codetypeTy = true := by decide
  have hdec_ct : codetypeTy.decay = .int .u32 := rfl
  rw [vcExprR_logOr_mk, vcExprR_paren_mk, vcExprR_logAnd_mk, vcExprR_binary_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
  rw [vcVarCont_some]
  simp only [hsc_ct, hdec_ct, List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and]
  rw [vcExprR_var_mk]
  simp only [RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [vcVarCont_none]
  simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_false,
    hlens_lu, hlens_en, Sem.ofIntCast]
  apply (vcBinary_u32_eq_i32 (b := 1) (by omega) (by omega)).mpr
  vc_split
  · intro htc1
    simp only [vcExprR_binary_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some,
      isScalarPlaceTy, CTy.unqual, CTy.decay,
      RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
      Sem.ofIntCast,
      vcBinary_u32_gt_i32 (a := used + 2 ^ currOf ctx.f ctx.codesVal.toNat root symNext) (b := 1332) hno_ov.2.2 (by omega) (by omega)]
    vc_split
    · intro _
      rw [vcStmtGen_returnStmt_some_mk]
      simp only [vcExprR_lit_mk, Sem.ofIntCast, vcCast_int, vcPureCast_i32_of_i32]
      exact ret_pos1
    · intro hle_1332
      rw [vcExprR_paren_mk, vcExprR_logAnd_mk, vcExprR_binary_mk, vcExprR_var_mk]
      simp only [RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
      rw [vcVarCont_some]
      simp only [hsc_ct, hdec_ct, List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and]
      rw [vcExprR_var_mk]
      simp only [RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [vcVarCont_none]
      simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_false,
        hdists_lu, hdists_en, Sem.ofIntCast]
      apply (vcBinary_u32_eq_i32 (b := 2) (by omega) (by omega)).mpr
      vc_split
      · intro htc2; omega
      · intro _
        exact p_stage3_subtable_after_guard userExt ctx fr k (rv := rv) rfl rfl rfl heff
          h1r hmx15 h2r_used hhuff_lt htp hco1 hco_le hcodes_ok
          (fun _ => by omega) (fun h => by omega)
          (fun m' hm hs r0 r1 r2 => hk_norm leftOut m' hcodes_ok (fun _ => by omega) (fun h => by omega) hm hs r0 r1 r2)
  · intro htc_ne1
    rw [vcExprR_paren_mk, vcExprR_logAnd_mk, vcExprR_binary_mk, vcExprR_var_mk]
    simp only [RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
    rw [vcVarCont_some]
    simp only [hsc_ct, hdec_ct, List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and]
    rw [vcExprR_var_mk]
    simp only [RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [vcVarCont_none]
    simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_false,
      hdists_lu, hdists_en, Sem.ofIntCast]
    apply (vcBinary_u32_eq_i32 (b := 2) (by omega) (by omega)).mpr
    vc_split
    · intro htc2
      simp only [vcExprR_binary_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some,
        isScalarPlaceTy, CTy.unqual, CTy.decay,
        RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
        Sem.ofIntCast,
        vcBinary_u32_gt_i32 (a := used + 2 ^ currOf ctx.f ctx.codesVal.toNat root symNext) (b := 400) hno_ov.2.2 (by omega) (by omega)]
      vc_split
      · intro _
        rw [vcStmtGen_returnStmt_some_mk]
        simp only [vcExprR_lit_mk, Sem.ofIntCast, vcCast_int, vcPureCast_i32_of_i32, CTy.isVoid]
        exact ret_pos1
      · intro hle_400
        exact p_stage3_subtable_after_guard userExt ctx fr k (rv := rv) rfl rfl rfl heff
          h1r hmx15 h2r_used hhuff_lt htp hco1 hco_le hcodes_ok
          (fun h => by omega) (fun _ => by omega)
          (fun m' hm hs r0 r1 r2 => hk_norm leftOut m' hcodes_ok (fun h => by omega) (fun _ => by omega) hm hs r0 r1 r2)
    · intro htc_ne2
      exact p_stage3_subtable_after_guard userExt ctx fr k (rv := rv) rfl rfl rfl heff
        h1r hmx15 h2r_used hhuff_lt htp hco1 hco_le hcodes_ok
        (fun h => by omega) (fun h => by omega)
        (fun m' hm hs r0 r1 r2 => hk_norm leftOut m' hcodes_ok (fun h => by omega) (fun h => by omega) hm hs r0 r1 r2)

private theorem p_stage3_subtable_after_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init m : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (fr : TableFrame ctx) (k : ContPost)
    (hk_ret : ∀ rv m_ret os_ret,
      InfbackTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    {mx root lenNext curr used huffNext nextOff symNext : Nat}
    {v_left0 v_incr0 v_fill0 v_low0 v_base0 v_extra0 v_match0 : Val}
    (heff : fr.eff m)
    (h1r : 1 ≤ root) (hr_lt : root < lenNext) (hlen_mx : lenNext ≤ mx) (hmx15 : mx ≤ 15) (hcurr15 : curr ≤ 15)
    (hnext_used : nextOff + 2 ^ curr = used) (h2r_used : 2 ^ root ≤ used)
    (hused_cap : used ≤ ctx.cap) (hused_1332 : used ≤ 1332)
    (hsym_lt : symNext < Tc ctx.f ctx.codesVal.toNat 15)
    (hlen_at : lenNext = lenAt ctx.f ctx.codesVal.toNat symNext)
    (hmx_eq : mx = mxl ctx.f ctx.codesVal.toNat)
    (hhuff_lt : huffNext < 2 ^ 16)
    (hcnt : ∀ l, 1 ≤ l → l ≤ 15 → readU16At prog.tags m fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat symNext l))
    (htp : Sem.readVal prog.tags m ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (hbp : Sem.readVal prog.tags m ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0)))
    (hcodes_ok : ctx.typeCode.toNat = 0 → used + 2 ^ currOf ctx.f ctx.codesVal.toNat root symNext ≤ 128)
    (hk_norm : ∀ (leftOut : Int) (m' : Mem),
      let currOut := currOf ctx.f ctx.codesVal.toNat root symNext
      let used' := used + 2 ^ currOut
      let low' := huffNext % 2 ^ root
      (ctx.typeCode.toNat = 0 → used' ≤ 128) → (ctx.typeCode.toNat = 1 → used' ≤ 1332) →
      (ctx.typeCode.toNat = 2 → used' ≤ 400) →
      MemMutRange m m' ctx.tb (ctx.toff.toInt.toNat + 4 * low') (ctx.toff.toInt.toNat + 4 * (low' + 1)) →
      SlotValid prog.tags m' ctx.tb ctx.toff root used' (decide (ctx.typeCode.toNat = 2)) low' →
      Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low')) (.int .u8) = some (.int .u8 (BitVec.ofNat 8 currOut)) →
      Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low' + 1)) (.int .u8) = some (.int .u8 (BitVec.ofNat 8 root)) →
      Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low' + 2)) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 used)) →
      k.normal ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenNext),
          v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits symNext),
          v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ curr)),
          v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
          v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
          v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits currOut),
          v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
          v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits leftOut),
          v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits used'),
          v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext),
          v_incr := v_incr0, v_fill := v_fill0,
          v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits low'),
          v_mask := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root - 1)),
          v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * used)),
          v_base := v_base0, v_extra := v_extra0, v_match := v_match0 },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m', os⟩) :
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenNext),
          v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits symNext),
          v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ curr)),
          v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
          v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
          v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits curr),
          v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
          v_left := v_left0,
          v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits used),
          v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext),
          v_incr := v_incr0, v_fill := v_fill0, v_low := v_low0,
          v_mask := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root - 1)),
          v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * nextOff)),
          v_base := v_base0, v_extra := v_extra0, v_match := v_match0 },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
      ((subtableBlockList prog).drop 1) := by
  let _ := hsym_lt
  let rv : TableRegVals :=
    { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenNext),
      v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits symNext),
      v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ curr)),
      v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
      v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
      v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits curr),
      v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
      v_left := v_left0,
      v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits used),
      v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext),
      v_incr := v_incr0, v_fill := v_fill0, v_low := v_low0,
      v_mask := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root - 1)),
      v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * nextOff)),
      v_base := v_base0, v_extra := v_extra0, v_match := v_match0 }
  have hpow_c_le : 2 ^ curr ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) hcurr15
  have htbl0 := fr.arraySlice_tb heff
  have hadd_next : Sem.evalPtrAdd zlibPointerConfig prog.tags m
      (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * nextOff))) codeCTy ((2 ^ curr : Nat) : Int) =
      some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * used))) := by
    have h1 := evalPtrAdd_codeCTy_from (cfg := zlibPointerConfig) htbl0
      (start := nextOff) (idx := 2 ^ curr) (by omega)
    rwa [← Int.natCast_add, hnext_used] at h1
  let rest5 := (subtableBlockList prog).drop 5
  let l10 := loop10Ann prog
  have hdrop1_split : (subtableBlockList prog).drop 1 =
      ((subtableBlockList prog).drop 1).take 3 ++ (l10 :: rest5) := rfl
  rw [hdrop1_split]
  dsimp only [append_eq, subtableBlockList_eq, rawSubtableStmts, rawLoop7Stmts, rawInflateTableStmts,
    inftreesTU_fn_inflate_table, inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux,
    List.append, List.contains, List.elem, List.any, List.drop, List.take]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [vcExprR_var_mk, vcVarCont_some, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
    RegEnv.lookup, mkTableRegs_set_next, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    Sem.assignOpToBin?, vcBinary_ptr_add_u32 (show 2 ^ curr < 2 ^ 32 by omega) hadd_next,
    vcCast_ptr, vcPureCast_ptr, valScalarTyped_ptr_eq]
  vc_bind
  let curr0 := lenNext - root
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [vcExprR_binary_mk, vcExprR_var_mk, vcVarCont_some,
    vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
    RegEnv.lookup, mkTableRegs_set_curr, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    Sem.assignOpToBin?, vcBinary_u32_sub_u32 (show root ≤ lenNext by omega) (by omega),
    vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
  vc_bind
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_var_mk,
    vcVarCont_some, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
    RegEnv.lookup, mkTableRegs_set_left, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    Sem.ofIntCast, Sem.assignOpToBin?, vcBinary_i32_shl_u32 (k := lenNext - root) (by omega),
    vcCast_int, vcPureCast_i32_of_i32, valScalarTyped_int_eq]
  vc_bind
  rw [vcStmtListGen_cons_of_ne_nil (drop_subtable_ne_nil prog (by omega))]
  dsimp only [l10, rest5]
  let rv_l10 : TableRegVals :=
    { rv with
      v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
      v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * used)),
      v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits curr0),
      v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits ((2 ^ curr0 : Nat) : Int)) }
  have hcodesB := ctx.codes_bounds
  have hT_le := Tc_le (f := ctx.f) 15 ctx.codesVal.toNat
  apply stage3_loop10 userExt ctx fr _ (rv0 := rv_l10) rfl rfl rfl rfl rfl heff
    (by dsimp only [curr0]; omega) (by dsimp only [curr0]; omega) hmx15 (by omega) hcnt
  · intro currOut leftOut hco1 hco_le hco_sl
    exact p_stage3_subtable_post_loop10 userExt ctx fr k hk_ret (nextOff := nextOff) (v_left0 := v_left0) heff
      h1r hmx15 h2r_used hused_1332 hlen_at hmx_eq hhuff_lt htp hbp hcodes_ok
      currOut leftOut hco1 hco_le hco_sl hk_norm

theorem p_stage3_subtable_switch {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (fr : TableFrame ctx) (k : ContPost)
    (hk_ret : ∀ rv m_ret os_ret,
      InfbackTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    {m : Mem} {rv : TableRegVals} {mx root lenNext drop curr used huffNext nextOff symNext : Nat}
    (hv_len : rv.v_len = .int .u32 (BitVec.ofNat IntKind.u32.bits lenNext))
    (hv_sym : rv.v_sym = .int .u32 (BitVec.ofNat IntKind.u32.bits symNext))
    (hv_min : rv.v_min = .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ curr)))
    (hv_max : rv.v_max = .int .u32 (BitVec.ofNat IntKind.u32.bits mx))
    (hv_root : rv.v_root = .int .u32 (BitVec.ofNat IntKind.u32.bits root))
    (hv_curr : rv.v_curr = .int .u32 (BitVec.ofNat IntKind.u32.bits curr))
    (hv_drop : rv.v_drop = .int .u32 (BitVec.ofNat IntKind.u32.bits drop))
    (hv_used : rv.v_used = .int .u32 (BitVec.ofNat IntKind.u32.bits used))
    (hv_huff : rv.v_huff = .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext))
    (hv_mask : rv.v_mask = .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root - 1)))
    (hv_next : rv.v_next = .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * nextOff)))
    (heff : fr.eff m)
    (hdrop_cases : drop = 0 ∨ drop = root)
    (h1r : 1 ≤ root) (hr_lt : root < lenNext) (hlen_mx : lenNext ≤ mx) (hmx15 : mx ≤ 15) (hcurr15 : curr ≤ 15)
    (hnext_used : nextOff + 2 ^ curr = used) (h2r_used : 2 ^ root ≤ used)
    (hused_cap : used ≤ ctx.cap) (hused_1332 : used ≤ 1332)
    (hsym_lt : symNext < Tc ctx.f ctx.codesVal.toNat 15)
    (hlen_at : lenNext = lenAt ctx.f ctx.codesVal.toNat symNext)
    (hmx_eq : mx = mxl ctx.f ctx.codesVal.toNat)
    (_halign : Math.Inftrees.val ctx.f ctx.codesVal.toNat symNext % 2 ^ (lenNext - root) = 0)
    (hhuff_lt : huffNext < 2 ^ 16)
    (hcnt : ∀ l, 1 ≤ l → l ≤ 15 → readU16At prog.tags m fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat symNext l))
    (htp : Sem.readVal prog.tags m ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (hbp : Sem.readVal prog.tags m ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0)))
    (hcodes_ok : ctx.typeCode.toNat = 0 → used + 2 ^ currOf ctx.f ctx.codesVal.toNat root symNext ≤ 128)
    (hk_norm : ∀ (leftOut : Int) (m' : Mem),
      let currOut := currOf ctx.f ctx.codesVal.toNat root symNext
      let used' := used + 2 ^ currOut
      let low' := huffNext % 2 ^ root
      (ctx.typeCode.toNat = 0 → used' ≤ 128) →
      (ctx.typeCode.toNat = 1 → used' ≤ 1332) →
      (ctx.typeCode.toNat = 2 → used' ≤ 400) →
      MemMutRange m m' ctx.tb (ctx.toff.toInt.toNat + 4 * low') (ctx.toff.toInt.toNat + 4 * (low' + 1)) →
      SlotValid prog.tags m' ctx.tb ctx.toff root used' (decide (ctx.typeCode.toNat = 2)) low' →
      Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low')) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 currOut)) →
      Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low' + 1)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 root)) →
      Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low' + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 used)) →
      k.normal ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { rv with
          v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
          v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * used)),
          v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits currOut),
          v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits leftOut),
          v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits used'),
          v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits low') },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m', os⟩) :
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv,
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
      (subtableBlockList prog) := by
  rcases rv with ⟨_, _, _, _, _, _, _, v_left0, _, _, v_incr0, v_fill0, v_low0, _, _, v_base0, v_extra0, v_match0⟩
  dsimp only at hv_len hv_sym hv_min hv_max hv_root hv_curr hv_drop hv_used hv_huff hv_mask hv_next
  subst hv_len hv_sym hv_min hv_max hv_root hv_curr hv_drop hv_used hv_huff hv_mask hv_next
  have after_drop := p_stage3_subtable_after_drop userExt ctx fr k hk_ret
    (v_left0 := v_left0) (v_incr0 := v_incr0) (v_fill0 := v_fill0) (v_low0 := v_low0)
    (v_base0 := v_base0) (v_extra0 := v_extra0) (v_match0 := v_match0)
    heff h1r hr_lt hlen_mx hmx15 hcurr15 hnext_used h2r_used hused_cap hused_1332
    hsym_lt hlen_at hmx_eq hhuff_lt hcnt htp hbp hcodes_ok hk_norm
  let rest1 := (subtableBlockList prog).drop 1
  have hsub0 : subtableBlockList prog = (subtableBlockList prog).headD .nop :: rest1 := rfl
  rw [hsub0]
  dsimp only [subtableBlockList_eq, rawSubtableStmts, rawLoop7Stmts, rawInflateTableStmts,
    inftreesTU_fn_inflate_table, inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux,
    List.append, List.contains, List.elem, List.any, List.drop, List.headD]
  rw [vcStmtListGen_cons_of_ne_nil (drop_subtable_ne_nil prog (by omega)), vcStmtGen_ifStmt_none_mk]
  have hdrop_lt : drop < 2 ^ 32 := by rcases hdrop_cases with rfl | rfl <;> omega
  simp only [vcExprR_binary_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    Sem.ofIntCast, vcBinary_u32_eq_i32_zero hdrop_lt]
  vc_split
  · intro _
    rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    simp only [vcExprR_var_mk, vcVarCont_some, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
      RegEnv.lookup, mkTableRegs_set_drop, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
      List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
      Sem.assignOpToBin?, vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
    vc_bind
    exact after_drop
  · intro hdrop_nz
    have hdrop_eq : drop = root := by rcases hdrop_cases with rfl | rfl; exact False.elim (hdrop_nz rfl); rfl
    subst hdrop_eq
    exact after_drop

/-! ## 2. `PStage3StepProps`, `p_stage3_hcomp_l8`, & `p_stage3_after_len_upd` -/

structure PStage3StepProps {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (fr : TableFrame ctx) (mn mx root matchV : Nat) (baseV extraV : Val)
    (m m1 : Mem) (n : Nat) (w : Loop7Wit) : Prop where
  hmn1 : 1 ≤ mn
  hmn_r : mn ≤ root
  hr_mx : root ≤ mx
  hmx15 : mx ≤ 15
  hr_r0 : root ≤ ctx.root0
  hr_clamp : root = clampRoot ctx.root0 mn mx
  hc0_s2 : ctx.typeCode.toNat = 0 → mx ≤ 7 ∧ 2 ^ root ≤ 128 ∧ matchV = 20
  hc1_s2 : ctx.typeCode.toNat = 1 → 2 ^ root ≤ 1332 ∧ matchV = 257 ∧ baseV = .ptr ctx.b_lb 0 ∧ extraV = .ptr ctx.b_le 0
  hc2_s2 : ctx.typeCode.toNat = 2 → 2 ^ root ≤ 400 ∧ matchV = 0 ∧ baseV = .ptr ctx.b_db 0 ∧ extraV = .ptr ctx.b_de 0
  hT_pos : 0 < Tc ctx.f ctx.codesVal.toNat 15
  hmx_eq : mx = mxl ctx.f ctx.codesVal.toNat
  hfits : Fits ctx.f ctx.codesVal.toNat
  hcase : Complete ctx.f ctx.codesVal.toNat ∨ (ctx.typeCode.toNat ≠ 0 ∧ mx = 1)
  hcodesB : 1 ≤ ctx.codesVal.toNat ∧ ctx.codesVal.toNat ≤ 286
  hT_le : Tc ctx.f ctx.codesVal.toNat 15 ≤ ctx.codesVal.toNat
  hpow_r_le : 2 ^ root ≤ 2 ^ 15
  hpow_r_pos : 1 ≤ 2 ^ root
  hmatch_lt : matchV < 2 ^ 32
  hf_m : lenFn prog.tags m ctx.lb ctx.loff ctx.codesVal.toNat = ctx.f
  hwr15 : w.root ≤ 15
  hwmx15 : w.maxV ≤ 15
  hw_sym_lt : w.sym < Tc ctx.f ctx.codesVal.toNat 15
  hn_eq : n = 288 - w.sym
  hw_len_at : w.len = lenAt ctx.f ctx.codesVal.toNat w.sym
  hw_huff_eq : w.huff = rev w.len (Math.Inftrees.val ctx.f ctx.codesVal.toNat w.sym)
  hw_curr1 : 1 ≤ w.curr
  hw_dc_le : w.drop + w.curr ≤ mx
  hw_len_le : w.len ≤ w.drop + w.curr
  hw_no_used : w.nextOff + 2 ^ w.curr = w.used
  hw_2r_used : 2 ^ root ≤ w.used
  hw_c0 : ctx.typeCode.toNat = 0 → w.used ≤ 128 ∧ w.used ≤ 2 ^ root + w.subtables * 2 ^ (mx - root) ∧
    (w.drop = 0 → w.subtables = 0) ∧
    (w.drop = root → 1 ≤ w.subtables ∧ 2 * (w.subtables - 1) ≤ w.grpStart ∧
      w.grpStart ≤ w.sym ∧ w.grpStart + 1 < Tc ctx.f ctx.codesVal.toNat 15 ∧
      pre ctx.f ctx.codesVal.toNat root (w.grpStart + 1) = pre ctx.f ctx.codesVal.toNat root w.grpStart ∧
      pre ctx.f ctx.codesVal.toNat root w.sym = pre ctx.f ctx.codesVal.toNat root w.grpStart)
  hw_c1 : ctx.typeCode.toNat = 1 → w.used ≤ 1332
  hw_c2 : ctx.typeCode.toNat = 2 → w.used ≤ 400
  hw_drop_cases : (w.drop = 0 ∧ w.nextOff = 0 ∧ w.curr = root ∧ w.low = 2 ^ 32 - 1 ∧ w.len ≤ root ∧ w.used = 2 ^ root) ∨
    (w.drop = root ∧ 2 ^ root ≤ w.nextOff ∧ root < w.len ∧
     w.low = w.huff % 2 ^ root ∧ w.low = rev root (pre ctx.f ctx.codesVal.toNat root w.sym) ∧
     w.curr = currOf ctx.f ctx.codesVal.toNat root w.grpStart ∧ w.grpStart ≤ w.sym ∧
     pre ctx.f ctx.codesVal.toNat root w.sym = pre ctx.f ctx.codesVal.toNat root w.grpStart ∧
     root < lenAt ctx.f ctx.codesVal.toNat w.grpStart ∧
     Math.Inftrees.val ctx.f ctx.codesVal.toNat w.grpStart % 2 ^ (lenAt ctx.f ctx.codesVal.toNat w.grpStart - root) = 0)
  heff_l7 : LocalEffect m m1 os os
    [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)]
    (fun b => b = fr.hereBid ∨ b = fr.countBid) (fun _ => False) (fun _ => False)
  hcnt_l7 : ∀ l, 1 ≤ l → l ≤ 15 → readU16At prog.tags m1 fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat w.sym l)
  hhere_l7 : ∃ hereVals, StructAt prog.tags m1 fr.hereBid 0 codeCTySchema true hereVals
  hcomp_l7 : Complete ctx.f ctx.codesVal.toNat →
    (∀ idx < 2 ^ root,
      (rev root idx * 2 ^ (15 - root) < canK ctx.f ctx.codesVal.toNat w.sym ∨ (w.drop = root ∧ idx = w.low)) →
      RootSlotExact prog.tags m1 ctx.tb ctx.toff ctx.f ctx.codesVal.toNat root w.used w.nextOff w.drop w.low w.curr
        (decide (ctx.typeCode.toNat = 2)) idx) ∧
    (∀ idx, 2 ^ root ≤ idx → idx < w.nextOff →
      SlotValid prog.tags m1 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx) ∧
    (w.drop = root → ∀ offset < 2 ^ w.curr,
      (pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ w.curr + rev w.curr offset) *
        2 ^ (15 - (root + w.curr)) < canK ctx.f ctx.codesVal.toNat w.sym →
      SubSlotExact prog.tags m1 ctx.tb ctx.toff ctx.f ctx.codesVal.toNat root w.used w.nextOff w.curr
        (pre ctx.f ctx.codesVal.toNat root w.sym) (decide (ctx.typeCode.toNat = 2)) offset)
  hw_used_cap : w.used ≤ ctx.cap
  hw_used_1332 : w.used ≤ 1332
  hw_len_b : 1 ≤ w.len ∧ w.len ≤ 15
  hw_drop_cases' : w.drop = 0 ∨ w.drop = root
  hw_ld_pos : 1 ≤ w.len - w.drop
  hw_huff_lt : w.huff < 2 ^ w.len
  hw_huff_16 : w.huff < 2 ^ 16
  heff_m1 : fr.eff m1
  hwork_m1 : ∀ i < Tc ctx.f ctx.codesVal.toNat 15,
    let wv := (wsAux ctx.f ctx.codesVal.toNat 15).getD i 0
    readU16At prog.tags m1 ctx.wb ctx.woff i wv ∧ wv < ctx.codesVal.toNat ∧
    ctx.f wv = lenAt ctx.f ctx.codesVal.toNat i
  htp_m1 : Sem.readVal prog.tags m1 ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff)
  hbp_m1 : Sem.readVal prog.tags m1 ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0))
  hhere_ne_tb : fr.hereBid ≠ ctx.tb
  hhere_ne_wb : fr.hereBid ≠ ctx.wb
  hhere_ne_tp : fr.hereBid ≠ ctx.tpb
  hhere_ne_bp : fr.hereBid ≠ ctx.bpb
  hcnt_ne_tb : fr.countBid ≠ ctx.tb
  hcnt_ne_wb : fr.countBid ≠ ctx.wb
  hcnt_ne_tp : fr.countBid ≠ ctx.tpb
  hcnt_ne_bp : fr.countBid ≠ ctx.bpb

noncomputable def mkPKLoop7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx)
    (k : ContPost) (m : Mem) (rv_s2 : TableRegVals) (n : Nat) : ContPost :=
  { normal := fun s2 =>
      288 - regNat s2 "sym" < n ∧
      pLoop7Inv prog
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_s2,
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
        (288 - regNat s2 "sym") s2
    onBreak := fun s2 =>
      vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
        (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k s2
        ((inflateTableBodyList prog).drop 50)
    onContinue := fun s2 =>
      288 - regNat s2 "sym" < n ∧
      pLoop7Inv prog
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_s2,
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
        (288 - regNat s2 "sym") s2
    onReturn := k.onReturn
    onGoto := fun lbl s3 =>
      AnnStmt.annHasLabel lbl (.block (pLoop7BodyList prog)) = false ∧
      (AnnStmt.annHasLabelList lbl ((inflateTableBodyList prog).drop 50) = false ∧ k.onGoto lbl s3) }

noncomputable def mkPKBlk7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx)
    (k : ContPost) (m : Mem) (rv_s2 : TableRegVals) (n : Nat) : ContPost :=
  let kLoop7 := mkPKLoop7 userExt ctx fr k m rv_s2 n
  { normal := fun s2 => kLoop7.normal (s2.exitBlock 24 3)
    onBreak := fun s2 => kLoop7.onBreak (s2.exitBlock 24 3)
    onContinue := fun s2 => kLoop7.onContinue (s2.exitBlock 24 3)
    onReturn := kLoop7.onReturn
    onGoto := fun lbl s2 => kLoop7.onGoto lbl (s2.exitBlock 24 3) }

theorem RootSlotExact.close_active {tags : TypeEnv} {m : Mem}
    {tb : BlockId} {toff : Int64} {blk : Block} {f : Nat → Nat}
    {codes root used1 used2 nextOff1 nextOff2 drop1 drop2 low1 low2 curr1 curr2 cap grpP : Nat}
    {isDist : Bool} {idx : Nat}
    (hcomp : Complete f codes) (hb : m.blocks tb = some blk)
    (hin : Mem.inBounds blk toff (4 * cap) = true)
    (hno_used : nextOff1 + 2 ^ curr1 = used1) (hused_no2 : used1 ≤ nextOff2)
    (hused_le : used1 ≤ used2) (hused1_cap : used1 ≤ cap) (hrc15 : root + curr1 ≤ 15)
    (hsub : drop1 = root → ∀ offset < 2 ^ curr1,
      SubSlotExact tags m tb toff f codes root used1 nextOff1 curr1 grpP isDist offset)
    (h : RootSlotExact tags m tb toff f codes root used1 nextOff1 drop1 low1 curr1 isDist idx) :
    RootSlotExact tags m tb toff f codes root used2 nextOff2 drop2 low2 curr2 isDist idx := by
  rcases h with ⟨hsv, hor⟩
  refine ⟨hsv.mono_used hused_le, ?_⟩
  rcases hor with hleaf | ⟨subC, subO, grpS, h1, h2, h3, h4, h5, h6, h7, r0, r1, r2, hact⟩
  · exact Or.inl hleaf
  · refine Or.inr ⟨subC, subO, grpS, h1, h2, h3, h4, h5, h6, h7, r0, r1, r2, ?_⟩
    rcases hact with ⟨hdr, _, rfl, rfl⟩ | ⟨hfit, hsubP⟩
    · have hsubP := subtableBitsPrefix_of_subSlots hcomp hb hin (hno_used.symm ▸ hused1_cap) hrc15 (hsub hdr)
      exact Or.inr ⟨hno_used.symm ▸ hused_no2, hsubP⟩
    · exact Or.inr ⟨Nat.le_trans hfit (Nat.le_trans (hno_used ▸ Nat.le_add_right _ _) hused_no2), hsubP⟩

theorem p_stage3_hcomp_l8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState}
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx)
    {mn mx root matchV : Nat} {baseV extraV : Val} {m m1 : Mem} {n : Nat} {w : Loop7Wit}
    (hst : PStage3StepProps ctx fr mn mx root matchV baseV extraV m m1 n w)
    {m_h m_l8 : Mem} {op val : Nat}
    (hmut_h : MemMutRange m1 m_h fr.hereBid 0 4)
    (heff_mh : fr.eff m_h)
    (hmut_l8 : MemMutRange m_h m_l8 ctx.tb
      (ctx.toff.toInt.toNat + 4 * w.nextOff) (ctx.toff.toInt.toNat + 4 * (w.nextOff + 2 ^ w.curr)))
    (hlf_op : w.drop = 0 → op = 0 ∨ op &&& 16 ≠ 0 ∨ op &&& 64 ≠ 0)
    (hwr_l8 : ∀ q < 2 ^ (w.curr - (w.len - w.drop)),
      let idx := w.nextOff + ((w.huff >>> w.drop) + q * 2 ^ (w.len - w.drop))
      Sem.readVal prog.tags m_l8 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 op)) ∧
      Sem.readVal prog.tags m_l8 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx + 1)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 (w.len - w.drop))) ∧
      Sem.readVal prog.tags m_l8 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 val)))
    (hpres_l8 : ∀ idx < w.nextOff + 2 ^ w.curr,
      (∀ q < 2 ^ (w.curr - (w.len - w.drop)), idx ≠ w.nextOff + ((w.huff >>> w.drop) + q * 2 ^ (w.len - w.drop))) →
      SlotUnchanged prog.tags m_h m_l8 ctx.tb ctx.toff idx)
    (hslot_written : ∀ q < 2 ^ (w.curr - (w.len - w.drop)),
      let idx := w.nextOff + ((w.huff >>> w.drop) + q * 2 ^ (w.len - w.drop))
      SlotValid prog.tags m_l8 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx) :
    Complete ctx.f ctx.codesVal.toNat →
    (∀ idx < 2 ^ root,
      (rev root idx * 2 ^ (15 - root) < canK ctx.f ctx.codesVal.toNat (w.sym + 1) ∨ (w.drop = root ∧ idx = w.low)) →
      RootSlotExact prog.tags m_l8 ctx.tb ctx.toff ctx.f ctx.codesVal.toNat root w.used w.nextOff w.drop w.low w.curr
        (decide (ctx.typeCode.toNat = 2)) idx) ∧
    (∀ idx, 2 ^ root ≤ idx → idx < w.nextOff →
      SlotValid prog.tags m_l8 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx) ∧
    (w.drop = root → ∀ offset < 2 ^ w.curr,
      (pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ w.curr + rev w.curr offset) *
        2 ^ (15 - (root + w.curr)) < canK ctx.f ctx.codesVal.toNat (w.sym + 1) →
      SubSlotExact prog.tags m_l8 ctx.tb ctx.toff ctx.f ctx.codesVal.toNat root w.used w.nextOff w.curr
        (pre ctx.f ctx.codesVal.toNat root w.sym) (decide (ctx.typeCode.toNat = 2)) offset) := by
  rcases hst with ⟨_, _, _, hmx15, _, _, _, _, _, _, _, hfits, _, _, _, _, _, _, _, _, _,
    hw_sym_lt, _, hw_len_at, hw_huff_eq, _, _, hw_len_le, hw_no_used, _, _, _, _,
    hw_drop_cases, _, _, _, hcomp_l7, hw_used_cap, _, _, _, _, _, _, _, _, _, _,
    hhere_ne_tb, _, _, _, _, _, _, _⟩
  intro hcomp
  obtain ⟨hcr, hcp, hcs⟩ := hcomp_l7 hcomp
  rcases (fr.arraySlice_tb heff_mh).blkProps with ⟨tbk_h, htbk_h, _, htin_h, _⟩
  rw [sizeofTy_codeCTy, Nat.mul_comm] at htin_h
  have hnext_cap : w.nextOff ≤ ctx.cap := Nat.le_of_add_right_le (hw_no_used.symm ▸ hw_used_cap)
  refine ⟨?_, ?_, ?_⟩
  · intro idx hidx hcond
    rcases hw_drop_cases with ⟨hd0, hno0, hcr_eq, _, hlen_r, _⟩ | ⟨hdr, hno_ge, hlen_gt, _, hlow_rev, _, _, _, _, _⟩
    · by_cases hcov : ∃ q < 2 ^ (w.curr - (w.len - w.drop)),
          idx = w.nextOff + ((w.huff >>> w.drop) + q * 2 ^ (w.len - w.drop))
      · rcases hcov with ⟨q, hq, rfl⟩
        obtain ⟨r0, r1, r2⟩ := hwr_l8 q hq
        have hq' : q < 2 ^ (root - lenAt ctx.f ctx.codesVal.toNat w.sym) := by
          rwa [hcr_eq, hd0, Nat.sub_zero, hw_len_at] at hq
        have hrdv := (rootLeaf_rev_div_of_loop8 hfits hw_sym_lt (by rw [← hw_len_at]; exact hlen_r) hq').2
        have hidx_eq : w.nextOff + ((w.huff >>> w.drop) + q * 2 ^ (w.len - w.drop)) =
            rev (lenAt ctx.f ctx.codesVal.toNat w.sym) (Math.Inftrees.val ctx.f ctx.codesVal.toNat w.sym) +
              q * 2 ^ lenAt ctx.f ctx.codesVal.toNat w.sym := by
          rw [hno0, hd0, Nat.zero_add, Nat.shiftRight_zero, Nat.sub_zero, hw_huff_eq, hw_len_at]
        refine ⟨hslot_written q hq, Or.inl ⟨op, val, w.sym, hw_sym_lt,
          by rw [← hw_len_at]; exact hlen_r, hlf_op hd0, ?_, r0, ?_, r2⟩⟩
        · rw [hidx_eq]; exact hrdv
        · exact r1.trans (by rw [hd0, Nat.sub_zero, hw_len_at])
      · have hlt_prev : rev root idx * 2 ^ (15 - root) < canK ctx.f ctx.codesVal.toNat w.sym := by
          rcases hcond with h1 | ⟨h2, _⟩
          · by_contra hge
            obtain ⟨q, hq, hidx_eq⟩ := root_slot_covered_by_loop8 hcomp hw_sym_lt
              (by rw [← hw_len_at]; exact hlen_r) (by unfold MAXBITS; omega) hidx
              (by unfold MAXBITS; exact Nat.not_lt.mp hge) h1
            apply hcov
            refine ⟨q, by rw [hcr_eq, hd0, Nat.sub_zero, hw_len_at]; exact hq, ?_⟩
            rw [hno0, hd0, Nat.zero_add, Nat.shiftRight_zero, Nat.sub_zero, hw_huff_eq, hw_len_at]
            exact hidx_eq
          · omega
        have hu := hpres_l8 idx (by rw [hno0, hcr_eq, Nat.zero_add]; exact hidx) (fun q hq heq => hcov ⟨q, hq, heq⟩)
        exact ((hcr idx hidx (Or.inl hlt_prev)).congr_block (hmut_h.2.1 ctx.tb hhere_ne_tb.symm)).of_slotUnchanged_same_mem_sub
          htbk_h htin_h hmut_l8 hu hnext_cap (Or.inl (by rw [hno0, hcr_eq]; omega))
    · have hcond_prev : rev root idx * 2 ^ (15 - root) < canK ctx.f ctx.codesVal.toNat w.sym ∨
          (w.drop = root ∧ idx = w.low) := by
        rcases hcond with h1 | h2
        · have hdiv := canK_div_root (f := ctx.f) (n := ctx.codesVal.toNat) (R := root)
            hw_sym_lt (by rw [← hw_len_at]; omega)
          have hks := canK_succ hcomp hw_sym_lt
          change canK ctx.f ctx.codesVal.toNat w.sym / 2 ^ (15 - root) =
            pre ctx.f ctx.codesVal.toNat root w.sym at hdiv
          change canK ctx.f ctx.codesVal.toNat (w.sym + 1) =
            canK ctx.f ctx.codesVal.toNat w.sym + 2 ^ (15 - lenAt ctx.f ctx.codesVal.toNat w.sym) at hks
          have hdiv_lt : canK ctx.f ctx.codesVal.toNat w.sym <
              (pre ctx.f ctx.codesVal.toNat root w.sym + 1) * 2 ^ (15 - root) :=
            (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (15 - root))).mp
              (show canK ctx.f ctx.codesVal.toNat w.sym / 2 ^ (15 - root) <
                pre ctx.f ctx.codesVal.toNat root w.sym + 1 by rw [hdiv]; omega)
          have hlt_pre1 : rev root idx ≤ pre ctx.f ctx.codesVal.toNat root w.sym := by
            by_contra hgt
            have hge1 : pre ctx.f ctx.codesVal.toNat root w.sym + 1 ≤ rev root idx := by omega
            have hm1 := Nat.mul_le_mul_right (2 ^ (15 - root)) hge1
            have hdvd : 2 ^ (15 - w.len) ∣ 2 ^ (15 - root) := Nat.pow_dvd_pow 2 (by omega)
            have hdvK : 2 ^ (15 - w.len) ∣ canK ctx.f ctx.codesVal.toNat w.sym := by
              rw [canK_lt_eq hw_sym_lt, ← hw_len_at]; exact Nat.dvd_mul_left _ _
            obtain ⟨a, ha⟩ := hdvK; obtain ⟨b, hb⟩ := hdvd
            have hlt_ab : a < (pre ctx.f ctx.codesVal.toNat root w.sym + 1) * b := by
              apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ (15 - w.len))
              calc 2 ^ (15 - w.len) * a = canK ctx.f ctx.codesVal.toNat w.sym := ha.symm
                _ < (pre ctx.f ctx.codesVal.toNat root w.sym + 1) * 2 ^ (15 - root) := hdiv_lt
                _ = 2 ^ (15 - w.len) * ((pre ctx.f ctx.codesVal.toNat root w.sym + 1) * b) := by
                  rw [hb, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ (15 - w.len)), Nat.mul_assoc]
            have hmod_le : canK ctx.f ctx.codesVal.toNat w.sym + 2 ^ (15 - w.len) ≤
                (pre ctx.f ctx.codesVal.toNat root w.sym + 1) * 2 ^ (15 - root) := by
              calc canK ctx.f ctx.codesVal.toNat w.sym + 2 ^ (15 - w.len)
                  = 2 ^ (15 - w.len) * (a + 1) := by rw [ha, Nat.mul_add, Nat.mul_one]
                _ ≤ 2 ^ (15 - w.len) * ((pre ctx.f ctx.codesVal.toNat root w.sym + 1) * b) :=
                  Nat.mul_le_mul_left _ hlt_ab
                _ = (pre ctx.f ctx.codesVal.toNat root w.sym + 1) * 2 ^ (15 - root) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (15 - w.len)), Nat.mul_assoc, ← hb]
            rw [hks, ← hw_len_at] at h1; omega
          by_cases heq_pre : rev root idx = pre ctx.f ctx.codesVal.toNat root w.sym
          · exact Or.inr ⟨hdr, by rw [hlow_rev, ← heq_pre, rev_rev root idx, Nat.mod_eq_of_lt hidx]⟩
          · left
            have h1' : (rev root idx + 1) * 2 ^ (15 - root) ≤ pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ (15 - root) :=
              Nat.mul_le_mul_right _ (by omega)
            have h2' : pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ (15 - root) ≤ canK ctx.f ctx.codesVal.toNat w.sym := by
              rw [← hdiv, Nat.mul_comm]; exact Nat.mul_div_le _ _
            have _ := Nat.two_pow_pos (15 - root)
            rw [Nat.add_mul, Nat.one_mul] at h1'; omega
        · exact Or.inr h2
      have hu := hpres_l8 idx (Nat.lt_of_lt_of_le hidx (Nat.le_trans hno_ge (Nat.le_add_right _ _)))
        (fun _ _ => Nat.ne_of_lt (Nat.lt_of_lt_of_le hidx (Nat.le_trans hno_ge (Nat.le_add_right _ _))))
      exact ((hcr idx hidx hcond_prev).congr_block (hmut_h.2.1 ctx.tb hhere_ne_tb.symm)).of_slotUnchanged_same_mem_sub
        htbk_h htin_h hmut_l8 hu hnext_cap (Or.inr (Nat.le_refl _))
  · intro idx h1 h2
    exact SlotValid.of_slotUnchanged
      (hpres_l8 idx (Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _))
        (fun _ _ => Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _))))
      ((hcp idx h1 h2).of_memMut_ne hmut_h hhere_ne_tb.symm)
  · intro hdr offset hoff hcond
    rcases hw_drop_cases with h | ⟨_, _, hlen_gt, _, _, _, _, _, _, _⟩
    · omega
    · by_cases hcov : ∃ q < 2 ^ (w.curr - (w.len - w.drop)),
          offset = (w.huff >>> w.drop) + q * 2 ^ (w.len - w.drop)
      · rcases hcov with ⟨q, hq, rfl⟩
        obtain ⟨_, r1, _⟩ := hwr_l8 q hq
        have hq' : q < 2 ^ (w.curr - (lenAt ctx.f ctx.codesVal.toNat w.sym - root)) := by
          rwa [hdr, hw_len_at] at hq
        have hsdiv := (subSlot_rev_div_of_loop8 hw_sym_lt
          (by rw [← hw_len_at]; exact hlen_gt) (by rw [← hw_len_at, ← hdr]; exact hw_len_le) hq').2
        have hoff_eq : (w.huff >>> w.drop) + q * 2 ^ (w.len - w.drop) =
            (rev (lenAt ctx.f ctx.codesVal.toNat w.sym) (Math.Inftrees.val ctx.f ctx.codesVal.toNat w.sym) >>> root) +
              q * 2 ^ (lenAt ctx.f ctx.codesVal.toNat w.sym - root) := by
          rw [hdr, hw_huff_eq, hw_len_at]
        refine ⟨hslot_written q hq, w.sym, hw_sym_lt, by rw [← hw_len_at]; exact hlen_gt,
          by rw [← hw_len_at, ← hdr]; exact hw_len_le, rfl, ?_, ?_⟩
        · rw [hoff_eq]; exact hsdiv
        · rw [← Int.natCast_add]; exact r1.trans (by rw [hdr, hw_len_at])
      · have hlt_prev : (pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ w.curr + rev w.curr offset) *
            2 ^ (15 - (root + w.curr)) < canK ctx.f ctx.codesVal.toNat w.sym := by
          by_contra hge
          obtain ⟨q, hq, hoff_eq⟩ := sub_slot_covered_by_loop8 hcomp hw_sym_lt
            (by rw [← hw_len_at]; exact hlen_gt) (by rw [← hw_len_at, ← hdr]; exact hw_len_le)
            (by unfold MAXBITS; omega) hoff
            (by unfold MAXBITS; exact Nat.not_lt.mp hge) hcond
          apply hcov
          refine ⟨q, by rw [hdr, hw_len_at]; exact hq, ?_⟩
          rw [hdr, Nat.shiftRight_eq_div_pow, hw_huff_eq, hw_len_at]; exact hoff_eq
        exact ((hcs hdr offset hoff hlt_prev).congr_block (hmut_h.2.1 ctx.tb hhere_ne_tb.symm)).of_slotUnchanged
          (hpres_l8 (w.nextOff + offset) (Nat.add_lt_add_left hoff w.nextOff)
            (fun q hq heq => hcov ⟨q, hq, Nat.add_left_cancel heq⟩))

private theorem p_stage3_stay_same {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx)
    (k : ContPost) (mn mx root matchV : Nat) (leftVal : Int) (baseV extraV : Val)
    (m m1 m_c : Mem) (n : Nat) (w : Loop7Wit)
    (hst : PStage3StepProps ctx fr mn mx root matchV baseV extraV m m1 n w)
    {hv : FieldVals} {incr' huffNext lenNext : Nat}
    (_hcomp : Complete ctx.f ctx.codesVal.toNat)
    (hsym1_lt : w.sym + 1 < Tc ctx.f ctx.codesVal.toNat 15)
    (hlenNext_at : lenNext = lenAt ctx.f ctx.codesVal.toNat (w.sym + 1))
    (hhuff1_eq : huffNext = rev lenNext (Math.Inftrees.val ctx.f ctx.codesVal.toNat (w.sym + 1)))
    (heff_l7_c : LocalEffect m m_c os os
      [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)]
      (fun b => b = fr.hereBid ∨ b = fr.countBid) (fun _ => False) (fun _ => False))
    (hcnt_mc : ∀ l, 1 ≤ l → l ≤ 15 →
      readU16At prog.tags m_c fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat (w.sym + 1) l))
    (hh_mc : StructAt prog.tags m_c fr.hereBid 0 codeCTySchema true hv)
    (hcomp_mc :
      (∀ idx < 2 ^ root,
        (rev root idx * 2 ^ (15 - root) < canK ctx.f ctx.codesVal.toNat (w.sym + 1) ∨ (w.drop = root ∧ idx = w.low)) →
        RootSlotExact prog.tags m_c ctx.tb ctx.toff ctx.f ctx.codesVal.toNat root w.used w.nextOff w.drop w.low w.curr
          (decide (ctx.typeCode.toNat = 2)) idx) ∧
      (∀ idx, 2 ^ root ≤ idx → idx < w.nextOff →
        SlotValid prog.tags m_c ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx) ∧
      (w.drop = root → ∀ offset < 2 ^ w.curr,
        (pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ w.curr + rev w.curr offset) *
          2 ^ (15 - (root + w.curr)) < canK ctx.f ctx.codesVal.toNat (w.sym + 1) →
        SubSlotExact prog.tags m_c ctx.tb ctx.toff ctx.f ctx.codesVal.toNat root w.used w.nextOff w.curr
          (pre ctx.f ctx.codesVal.toNat root w.sym) (decide (ctx.typeCode.toNat = 2)) offset))
    (hstay : lenNext ≤ root ∨ (root < lenNext ∧ huffNext % 2 ^ root = w.low)) :
    let rv_s2 : TableRegVals :=
      { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits mn),
        v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits mn),
        v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
        v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
        v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
        v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits leftVal),
        v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root)),
        v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ 32 - 1)),
        v_mask := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root - 1)),
        v_next := .ptr ctx.tb ctx.toff,
        v_base := baseV, v_extra := extraV,
        v_match := .int .u32 (BitVec.ofNat IntKind.u32.bits matchV) }
    (mkPKBlk7 userExt ctx fr k m rv_s2 n).normal
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { rv_s2 with
          v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits (w.sym + 1)),
          v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenNext),
          v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ w.curr)),
          v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits w.curr),
          v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits w.drop),
          v_left := w.leftV,
          v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits w.used),
          v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext),
          v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits incr'),
          v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
          v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits w.low),
          v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * w.nextOff)) },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m_c, os⟩ := by
  intro rv_s2
  rcases hst with ⟨_, _, _, hmx15, _, _, _, _, _, _, _, hfits, _, hcodesB, hT_le, hpow_r_le,
    hpow_r_pos, hmatch_lt, hf_m, _, _, hw_sym_lt, hn_eq, hw_len_at, _, hw_curr1, hw_dc_le,
    _, hw_no_used, hw_2r_used, hw_c0, hw_c1, hw_c2, hw_drop_cases, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hmask_and := mask_and_mod_lt huffNext root
  dsimp only [mkPKBlk7, mkPKLoop7]
  rw [exitBlock_table_24_3 _ rfl]
  have hmeas : 288 - regNat ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { rv_s2 with
          v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits (w.sym + 1)),
          v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenNext),
          v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ w.curr)),
          v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits w.curr),
          v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits w.drop),
          v_left := w.leftV,
          v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits w.used),
          v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext),
          v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits incr'),
          v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
          v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits w.low),
          v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * w.nextOff)) },
      mkTableStack fr.hereBid fr.countBid fr.offsBid, m_c, os⟩ "sym" = 288 - (w.sym + 1) := by
    simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show w.sym + 1 < 2 ^ 32 by omega)]
  refine ⟨?_, ?_⟩
  · rw [hmeas, hn_eq]
    exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hsym1_lt)
      (Nat.le_trans hT_le (Nat.le_trans hcodesB.2 (by decide)))) (Nat.lt_succ_self _)
  refine ⟨⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.tb, ctx.wb,
    ctx.loff, ctx.tpo, ctx.bpo, ctx.toff, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid,
    rv_s2, root, 2 ^ w.curr, mx, matchV, 2 ^ root - 1, w.sym + 1, lenNext, w.curr,
    w.drop, w.used, huffNext, w.low, w.nextOff, w.subtables, w.grpStart,
    w.leftV, .int .u32 (BitVec.ofNat IntKind.u32.bits incr'), .int .u32 (BitVec.ofNat IntKind.u32.bits 0)⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp only; omega, hmx15, hmatch_lt, by dsimp only; omega,
    rfl, rfl, rfl, ?_⟩
  dsimp only; rw [hf_m]
  rcases hstay with hle_r | ⟨hgt_r, hmod_eq⟩
  · rcases hw_drop_cases with ⟨hd0, hno0, hcr_eq, hlow_eq, _, hu_eq⟩ | ⟨_, _, hlen_gt, _, _, _, _, _, _, _⟩
    · have hlen_mono : w.len ≤ lenNext := by
        rw [hw_len_at, hlenNext_at]; exact lenAt_mono (by omega) hsym1_lt
      refine ⟨hsym1_lt, hmeas, hlenNext_at, hhuff1_eq, hw_curr1, hw_dc_le, by omega,
        hw_no_used, hw_2r_used,
        fun h0 => by obtain ⟨a, b, c, _⟩ := hw_c0 h0; exact ⟨a, b, c, fun h => by omega⟩,
        hw_c1, hw_c2, Or.inl ⟨hd0, hno0, hcr_eq, hlow_eq, hle_r, hu_eq⟩,
        heff_l7_c, hcnt_mc, ⟨hv, hh_mc⟩,
        fun _ => ⟨hcomp_mc.1, hcomp_mc.2.1, fun h => by omega⟩⟩
    · have hlen_mono : w.len ≤ lenNext := by
        rw [hw_len_at, hlenNext_at]; exact lenAt_mono (by omega) hsym1_lt
      omega
  · rcases hw_drop_cases with ⟨_, _, _, hlow_eq, _, _⟩ |
        ⟨hdr, hno_ge, _, _, hlow_rev, hcurr_of, _, hpre_eq, hgrp_gt, hgrp_al⟩
    · have := hmask_and.2; omega
    · have hlow1 : huffNext % 2 ^ root = rev root (pre ctx.f ctx.codesVal.toNat root (w.sym + 1)) := by
        rw [hhuff1_eq, hlenNext_at]; exact huff_low (by rw [← hlenNext_at]; omega)
      have hpre1_eq : pre ctx.f ctx.codesVal.toNat root (w.sym + 1) = pre ctx.f ctx.codesVal.toNat root w.sym :=
        rev_inj_lt (pre_lt hfits hsym1_lt (by rw [← hlenNext_at]; omega))
          (pre_lt hfits hw_sym_lt (by rw [← hw_len_at]; omega)) (by rw [← hlow1, hmod_eq, hlow_rev])
      have hbb := block_bound (f := ctx.f) (n := ctx.codesVal.toNat) (R := root) (i0 := w.grpStart)
        (by unfold MAXBITS; omega) hgrp_gt hgrp_al
      have hlen1_le : lenNext ≤ w.drop + w.curr := by
        rw [hdr, hcurr_of, hlenNext_at]
        exact hbb.2.2.2 (w.sym + 1) hsym1_lt (by rw [← hlenNext_at]; exact hgt_r) (hpre1_eq.trans hpre_eq)
      refine ⟨hsym1_lt, hmeas, hlenNext_at, hhuff1_eq, hw_curr1, hw_dc_le, hlen1_le,
        hw_no_used, hw_2r_used,
        fun h0 => by
          obtain ⟨a, b, c, d⟩ := hw_c0 h0
          obtain ⟨d1, d2, _, d4, d5, d6⟩ := d hdr
          exact ⟨a, b, c, fun _ => ⟨d1, d2, by omega, d4, d5, hpre1_eq.trans d6⟩⟩,
        hw_c1, hw_c2,
        Or.inr ⟨hdr, hno_ge, hgt_r, hmod_eq.symm, hmod_eq.symm.trans hlow1, hcurr_of,
          by omega, hpre1_eq.trans hpre_eq, hgrp_gt, hgrp_al⟩,
        heff_l7_c, hcnt_mc, ⟨hv, hh_mc⟩,
        fun _ => ⟨hcomp_mc.1, hcomp_mc.2.1, fun hd offset ho hcond => by
          rw [hpre1_eq] at hcond ⊢; exact hcomp_mc.2.2 hd offset ho hcond⟩⟩

private theorem p_stage3_subtable_codes_bound {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init m m1 : Mem} {os : OSState}
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx)
    {mn mx root matchV n huffNext lenNext : Nat} {baseV extraV : Val} {w : Loop7Wit}
    (hst : PStage3StepProps ctx fr mn mx root matchV baseV extraV m m1 n w)
    (hcomp : Complete ctx.f ctx.codesVal.toNat)
    (hsym1_lt : w.sym + 1 < Tc ctx.f ctx.codesVal.toNat 15)
    (hlenNext_at : lenNext = lenAt ctx.f ctx.codesVal.toNat (w.sym + 1))
    (hgt_r : root < lenNext)
    (halign1 : Math.Inftrees.val ctx.f ctx.codesVal.toNat (w.sym + 1) % 2 ^ (lenNext - root) = 0)
    (hlow1_rev : huffNext % 2 ^ root = rev root (pre ctx.f ctx.codesVal.toNat root (w.sym + 1)))
    (hne_low : huffNext % 2 ^ root ≠ w.low) (htc0 : ctx.typeCode.toNat = 0) :
    w.used + 2 ^ currOf ctx.f ctx.codesVal.toNat root (w.sym + 1) ≤ 128 ∧
    w.used + 2 ^ currOf ctx.f ctx.codesVal.toNat root (w.sym + 1) ≤
      2 ^ root + (w.subtables + 1) * 2 ^ (mx - root) ∧
    2 * w.subtables ≤ w.sym + 1 := by
  rcases hst with ⟨_, _, _, _, _, hr_clamp, hc0_s2, _, _, _, hmx_eq, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hw_c0, _, _, hw_drop_cases, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hbb1 := block_bound (f := ctx.f) (n := ctx.codesVal.toNat) (R := root) (i0 := w.sym + 1)
    hsym1_lt (by rw [← hlenNext_at]; exact hgt_r) (by rw [← hlenNext_at]; exact halign1)
  have hss_same := subtable_start_next_same_group hcomp hsym1_lt
    (by rw [← hlenNext_at]; exact hgt_r) (by rw [← hlenNext_at]; exact halign1)
  obtain ⟨_, hu_sub, hd0_sub, hdr_sub⟩ := hw_c0 htc0
  have hmx7 := (hc0_s2 htc0).1
  have hr4 : 4 ≤ root := by
    have _ := ctx.hr0_0 htc0; unfold clampRoot at hr_clamp; dsimp only at hr_clamp
    split at hr_clamp <;> split at hr_clamp <;> omega
  have h2sub : 2 * w.subtables ≤ w.sym + 1 := by
    rcases hw_drop_cases with ⟨hd0, _⟩ | ⟨hdr, _, _, _, hlow_rev, _, _, _, _, _⟩
    · rw [hd0_sub hd0]; omega
    · obtain ⟨_, _, _, _, hpg1, _⟩ := hdr_sub hdr
      have hlt_gs : w.grpStart < w.sym := by
        by_contra hge; have heq_gs : w.grpStart = w.sym := by omega
        exact hne_low (by rw [hlow1_rev, ← heq_gs, hpg1, heq_gs, hlow_rev])
      omega
  have hsub9 : w.subtables + 1 ≤ 9 := by
    have := (ctx.hcodes0 htc0).2; have := hss_same.1; unfold MAXBITS at this; omega
  have hcurr_le : currOf ctx.f ctx.codesVal.toNat root (w.sym + 1) ≤ mx - root := by
    have := hbb1.2.1; rw [← hmx_eq] at this; omega
  have _ := Nat.pow_le_pow_right (by omega : 0 < 2) hcurr_le
  have hu_sub' : w.used + 2 ^ currOf ctx.f ctx.codesVal.toNat root (w.sym + 1) ≤
      2 ^ root + (w.subtables + 1) * 2 ^ (mx - root) := by rw [Nat.add_mul, Nat.one_mul]; omega
  have _ : (w.subtables + 1) * 2 ^ (mx - root) ≤ (w.subtables + 1) * 2 ^ (7 - root) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have _ := codes_used_le_128 hr4 (by omega) hsub9
  exact ⟨by omega, hu_sub', h2sub⟩

private theorem p_stage3_open_subtable {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx)
    (k : ContPost)
    (hk_ret : ∀ rv m_ret os_ret,
      InfbackTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    (mn mx root matchV : Nat) (leftVal : Int) (baseV extraV : Val)
    (m m1 m_c : Mem) (n : Nat) (w : Loop7Wit)
    (hst : PStage3StepProps ctx fr mn mx root matchV baseV extraV m m1 n w)
    {hv : FieldVals} {incr' huffNext lenNext : Nat}
    (hcomp : Complete ctx.f ctx.codesVal.toNat)
    (hsym1_lt : w.sym + 1 < Tc ctx.f ctx.codesVal.toNat 15)
    (hlenNext_at : lenNext = lenAt ctx.f ctx.codesVal.toNat (w.sym + 1))
    (hhuff1_eq : huffNext = rev lenNext (Math.Inftrees.val ctx.f ctx.codesVal.toNat (w.sym + 1)))
    (hhuffNext_lt : huffNext < 2 ^ 16) (hlenNext_mx : lenNext ≤ mx)
    (heff_mc : fr.eff m_c)
    (heff_l7_c : LocalEffect m m_c os os
      [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)]
      (fun b => b = fr.hereBid ∨ b = fr.countBid) (fun _ => False) (fun _ => False))
    (hcnt_mc : ∀ l, 1 ≤ l → l ≤ 15 → readU16At prog.tags m_c fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat (w.sym + 1) l))
    (hh_mc : StructAt prog.tags m_c fr.hereBid 0 codeCTySchema true hv)
    (htp_mc : Sem.readVal prog.tags m_c ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (hbp_mc : Sem.readVal prog.tags m_c ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0)))
    (hcomp_mc :
      (∀ idx < 2 ^ root,
        (rev root idx * 2 ^ (15 - root) < canK ctx.f ctx.codesVal.toNat (w.sym + 1) ∨ (w.drop = root ∧ idx = w.low)) →
        RootSlotExact prog.tags m_c ctx.tb ctx.toff ctx.f ctx.codesVal.toNat root w.used w.nextOff w.drop w.low w.curr
          (decide (ctx.typeCode.toNat = 2)) idx) ∧
      (∀ idx, 2 ^ root ≤ idx → idx < w.nextOff →
        SlotValid prog.tags m_c ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx) ∧
      (w.drop = root → ∀ offset < 2 ^ w.curr,
        (pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ w.curr + rev w.curr offset) *
          2 ^ (15 - (root + w.curr)) < canK ctx.f ctx.codesVal.toNat (w.sym + 1) →
        SubSlotExact prog.tags m_c ctx.tb ctx.toff ctx.f ctx.codesVal.toNat root w.used w.nextOff w.curr
          (pre ctx.f ctx.codesVal.toNat root w.sym) (decide (ctx.typeCode.toNat = 2)) offset))
    (hgt_r : root < lenNext) (hne_low : huffNext % 2 ^ root ≠ w.low) :
    let rv_s2 : TableRegVals :=
      { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits mn),
        v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits mn),
        v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
        v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
        v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
        v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits leftVal),
        v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root)),
        v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ 32 - 1)),
        v_mask := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root - 1)),
        v_next := .ptr ctx.tb ctx.toff,
        v_base := baseV, v_extra := extraV,
        v_match := .int .u32 (BitVec.ofNat IntKind.u32.bits matchV) }
    vcStmtGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32)
      (mkPKBlk7 userExt ctx fr k m rv_s2 n)
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { rv_s2 with
          v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits (w.sym + 1)),
          v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenNext),
          v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ w.curr)),
          v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits w.curr),
          v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits w.drop),
          v_left := w.leftV,
          v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits w.used),
          v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext),
          v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits incr'),
          v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
          v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits w.low),
          v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * w.nextOff)) },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m_c, os⟩
      (.block (subtableBlockList prog)) := by
  intro rv_s2
  rcases id hst with ⟨_hmn1, _hmn_r, _hr_mx, hmx15, _, _, _, _, _, _, hmx_eq,
    _, _, hcodesB, hT_le, _, _, hmatch_lt, hf_m, _, _, _, hn_eq, hw_len_at,
    _, hw_curr1, hw_dc_le, _, hw_no_used, hw_2r_used, _, _, _, hw_drop_cases, _, _, _, _,
    hw_used_cap, hw_used_1332, _, hw_drop_cases', _, _, _, _, _, _, _,
    hhere_ne_tb, _, _, _, hcnt_ne_tb, _, _, _⟩
  have hmask_and := mask_and_mod_lt huffNext root
  let rv_len : TableRegVals :=
    { rv_s2 with
      v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits (w.sym + 1)),
      v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenNext),
      v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ w.curr)),
      v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits w.curr),
      v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits w.drop),
      v_left := w.leftV,
      v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits w.used),
      v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext),
      v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits incr'),
      v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
      v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits w.low),
      v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * w.nextOff)) }
  have hlow1_rev : huffNext % 2 ^ root = rev root (pre ctx.f ctx.codesVal.toNat root (w.sym + 1)) := by
    rw [hhuff1_eq, hlenNext_at]; exact huff_low (by rw [← hlenNext_at]; omega)
  have hnew_grp : w.len ≤ root ∨
      (root < w.len ∧ pre ctx.f ctx.codesVal.toNat root (w.sym + 1) ≠ pre ctx.f ctx.codesVal.toNat root w.sym) := by
    rcases hw_drop_cases with ⟨_, _, _, _, hlr, _⟩ | ⟨_, _, hlg, _, hlow_rev, _, _, _, _, _⟩
    · exact Or.inl hlr
    · exact Or.inr ⟨hlg, fun heq => hne_low (by rw [hlow1_rev, heq, hlow_rev])⟩
  have halign1 : Math.Inftrees.val ctx.f ctx.codesVal.toNat (w.sym + 1) % 2 ^ (lenNext - root) = 0 := by
    rw [hlenNext_at]
    exact align_succ hsym1_lt (by rw [← hlenNext_at]; exact hgt_r) (by rw [← hw_len_at]; exact hnew_grp)
  have hbb1 := block_bound (f := ctx.f) (n := ctx.codesVal.toNat) (R := root) (i0 := w.sym + 1)
    hsym1_lt (by rw [← hlenNext_at]; exact hgt_r) (by rw [← hlenNext_at]; exact halign1)
  have hss_same := subtable_start_next_same_group hcomp hsym1_lt
    (by rw [← hlenNext_at]; exact hgt_r) (by rw [← hlenNext_at]; exact halign1)
  have hsub_codes := p_stage3_subtable_codes_bound ctx fr hst hcomp hsym1_lt hlenNext_at hgt_r halign1 hlow1_rev hne_low
  let s_sw : SymState :=
    ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_len,
     mkTableStack fr.hereBid fr.countBid fr.offsBid, m_c, os⟩
  let kSub : ContPost :=
    { normal := fun s' => (mkPKBlk7 userExt ctx fr k m rv_s2 n).normal (s'.exitBlock s_sw.regs.length s_sw.stack.length)
      onBreak := fun s' => (mkPKBlk7 userExt ctx fr k m rv_s2 n).onBreak (s'.exitBlock s_sw.regs.length s_sw.stack.length)
      onContinue := fun s' => (mkPKBlk7 userExt ctx fr k m rv_s2 n).onContinue (s'.exitBlock s_sw.regs.length s_sw.stack.length)
      onReturn := (mkPKBlk7 userExt ctx fr k m rv_s2 n).onReturn
      onGoto := fun lbl s' => (mkPKBlk7 userExt ctx fr k m rv_s2 n).onGoto lbl (s'.exitBlock s_sw.regs.length s_sw.stack.length) }
  unfold vcStmtGen
  change vcStmtListGen true prog zlibPointerConfig
    (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
    (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) kSub s_sw (subtableBlockList prog)
  apply p_stage3_subtable_switch userExt ctx fr kSub hk_ret (rv := rv_len)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl heff_mc hw_drop_cases'
    (by omega) hgt_r hlenNext_mx hmx15 (by omega) hw_no_used hw_2r_used
    hw_used_cap hw_used_1332 hsym1_lt hlenNext_at hmx_eq halign1 hhuffNext_lt
    hcnt_mc htp_mc hbp_mc (fun h0 => (hsub_codes h0).1)
  · intro leftOut m_sw currOut used' low' hu0' hu1' hu2' hmut_sw hslot_low' hrd_sw0 hrd_sw1 hrd_sw2
    have _hpow_co_pos : 1 ≤ 2 ^ currOut := Nat.two_pow_pos currOut
    dsimp only [kSub, s_sw, mkPKBlk7, mkPKLoop7]
    rw [exitBlock_table_noop _ _ _ rfl rfl rfl, exitBlock_table_24_3 _ rfl]
    have hmeas : 288 - regNat ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
          { rv_len with
            v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
            v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * w.used)),
            v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits currOut),
            v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits leftOut),
            v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits used'),
            v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits low') },
        mkTableStack fr.hereBid fr.countBid fr.offsBid, m_sw, os⟩ "sym" = 288 - (w.sym + 1) := by
      simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, rv_len,
        BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show w.sym + 1 < 2 ^ 32 by omega)]
    rcases (fr.arraySlice_tb heff_mc).blkProps with ⟨tbk_mc, htbk_mc, _, htin_mc, _⟩
    rw [sizeofTy_codeCTy, Nat.mul_comm] at htin_mc
    have heff_l7_sw : LocalEffect m m_sw os os
        [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * used')]
        (fun b => b = fr.hereBid ∨ b = fr.countBid) (fun _ => False) (fun _ => False) := by
      have heff_w := heff_l7_c.mono
        (mr2 := [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * used')])
        (mb2 := fun b => b = fr.hereBid ∨ b = fr.countBid)
        (fun b i ⟨r, hr, hrb, h1, h2⟩ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          exact ⟨_, List.mem_cons_self .., hrb, h1, by dsimp only [used'] at h2 ⊢; omega⟩)
        (fun b ⟨r, hr, hrb⟩ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          exact ⟨_, List.mem_cons_self .., hrb⟩)
        (fun _ h => h) (fun _ h => h)
      exact heff_w.step_memMutRange_gen hmut_sw (by simp [htbk_mc])
        (Or.inr ⟨⟨_, List.mem_cons_self .., rfl⟩,
          fun i h1 h2 => ⟨_, List.mem_cons_self .., rfl, by dsimp only [used', low'] at h1 ⊢; omega,
            by have := hmask_and.2; dsimp only [used', low'] at h2 ⊢; omega⟩⟩)
    have hcnt_sw : ∀ l, 1 ≤ l → l ≤ 15 → readU16At prog.tags m_sw fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat (w.sym + 1) l) :=
      fun l h1 h15 => by
        unfold readU16At; rw [readVal_eq_of_blocks_eq prog.tags (hmut_sw.2.1 fr.countBid hcnt_ne_tb)]
        exact hcnt_mc l h1 h15
    have hh_sw : StructAt prog.tags m_sw fr.hereBid 0 codeCTySchema true hv :=
      hh_mc.of_blocks_eq (hmut_sw.2.1 fr.hereBid hhere_ne_tb)
    have hprev_sub_all : w.drop = root → ∀ offset < 2 ^ w.curr,
        SubSlotExact prog.tags m_c ctx.tb ctx.toff ctx.f ctx.codesVal.toNat root w.used w.nextOff w.curr
          (pre ctx.f ctx.codesVal.toNat root w.sym) (decide (ctx.typeCode.toNat = 2)) offset := by
      intro hdr offset hoff
      have hpre_lt_s1 : pre ctx.f ctx.codesVal.toNat root w.sym < pre ctx.f ctx.codesVal.toNat root (w.sym + 1) := by
        have _ := pre_le_succ (R := root) hsym1_lt (by rw [← hw_len_at]; rcases hw_drop_cases with h | h <;> omega)
        rcases hnew_grp with h | ⟨_, hne⟩; · rcases hw_drop_cases with h' | h' <;> omega
        · omega
      exact hcomp_mc.2.2 hdr offset hoff (prev_subtable_complete_on_switch (curr := w.curr) hsym1_lt
        (by rw [← hlenNext_at]; omega) (by unfold MAXBITS; omega) hpre_lt_s1 offset hoff)
    have hco1 : 1 ≤ currOut := by dsimp only [currOut]; have := hbb1.1; rw [← hlenNext_at] at this; omega
    have hco_mx : root + currOut ≤ mx := by dsimp only [currOut]; have := hbb1.2.1; rw [← hmx_eq] at this; exact this
    refine ⟨?_, ?_⟩
    · rw [hmeas, hn_eq]
      exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hsym1_lt)
        (Nat.le_trans hT_le (Nat.le_trans hcodesB.2 (by decide)))) (Nat.lt_succ_self _)
    refine ⟨⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.tb, ctx.wb,
      ctx.loff, ctx.tpo, ctx.bpo, ctx.toff, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid,
      rv_s2, root, 2 ^ w.curr, mx, matchV, 2 ^ root - 1, w.sym + 1, lenNext, currOut,
      root, used', huffNext, low', w.used, w.subtables + 1, w.sym + 1,
      .int .i32 (BitVec.ofInt IntKind.i32.bits leftOut), .int .u32 (BitVec.ofNat IntKind.u32.bits incr'),
      .int .u32 (BitVec.ofNat IntKind.u32.bits 0)⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp only; omega, hmx15, hmatch_lt, by dsimp only; omega,
      rfl, rfl, by dsimp only [rv_len]; rfl, ?_⟩
    dsimp only; rw [hf_m]
    refine ⟨hsym1_lt, hmeas, hlenNext_at, hhuff1_eq, hco1, hco_mx,
      by dsimp only [currOut]; have := hbb1.1; rw [← hlenNext_at] at this; exact this,
      rfl, by dsimp only [used']; omega,
      fun h0 => ⟨hu0' h0, (hsub_codes h0).2.1, fun h => by omega,
        fun _ => ⟨by omega, by simpa using (hsub_codes h0).2.2, Nat.le_refl _, hss_same.1, hss_same.2, rfl⟩⟩,
      hu1', hu2',
      Or.inr ⟨rfl, hw_2r_used, hgt_r, rfl, hlow1_rev, rfl, Nat.le_refl _, rfl,
        by rw [← hlenNext_at]; exact hgt_r, by rw [← hlenNext_at]; exact halign1⟩,
      heff_l7_sw, hcnt_sw, ⟨hv, hh_sw⟩, fun _ => ⟨?_, ?_, ?_⟩⟩
    · intro idx hidx hc
      by_cases hil : idx = low'
      · subst hil
        exact ⟨hslot_low', Or.inr ⟨currOut, w.used, w.sym + 1, hco1, by omega, hw_2r_used, hsym1_lt,
          by rw [← hlenNext_at]; exact hgt_r, by rw [← hlenNext_at]; exact halign1, hlow1_rev,
          hrd_sw0, hrd_sw1, hrd_sw2, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩⟩
      · rcases hc with hlt_k | ⟨_, heq_l⟩
        · have hr_cl : RootSlotExact prog.tags m_c ctx.tb ctx.toff ctx.f ctx.codesVal.toNat
              root used' w.used root low' currOut (decide (ctx.typeCode.toNat = 2)) idx := by
            rcases hw_drop_cases with ⟨hd0, _⟩ | ⟨hdr, _⟩
            · exact (hcomp_mc.1 idx hidx (Or.inl hlt_k)).step_inactive (by omega) (by omega) (by omega)
            · exact (hcomp_mc.1 idx hidx (Or.inl hlt_k)).close_active hcomp htbk_mc htin_mc hw_no_used
                (Nat.le_refl w.used) (by omega) hw_used_cap (by omega) hprev_sub_all
          exact hr_cl.of_memMut_slot_outside htbk_mc htin_mc hmut_sw (by omega) hw_used_cap hil (Or.inl hmask_and.2)
        · exact False.elim (hil heq_l)
    · intro idx h1 h2
      have hne_l : idx ≠ low' := by have := hmask_and.2; dsimp only [low']; omega
      have hsv_mc : SlotValid prog.tags m_c ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx := by
        by_cases hlt_no : idx < w.nextOff
        · exact hcomp_mc.2.1 idx h1 hlt_no
        · rcases hw_drop_cases with ⟨_, hno0, hcr_eq, _, _, hu_eq⟩ | ⟨hdr, _, _, _, _, _, _, _, _, _⟩
          · omega
          · rw [← (by omega : w.nextOff + (idx - w.nextOff) = idx)]
            exact (hprev_sub_all hdr (idx - w.nextOff) (by omega)).1
      exact (hsv_mc.of_memMut_slot_ne htbk_mc htin_mc hmut_sw (by omega) hne_l).mono_used (by dsimp only [used']; omega)
    · intro _ offset hoff hlt_k
      exact False.elim (new_subtable_empty_on_switch hsym1_lt
        (by rw [← hlenNext_at]; exact hgt_r) (by unfold MAXBITS; omega)
        (by rw [← hlenNext_at]; exact halign1) offset hoff hlt_k)

theorem p_stage3_after_len_upd {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx)
    (k : ContPost)
    (hk_ret : ∀ rv m_ret os_ret,
      InfbackTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    (mn mx root matchV : Nat) (leftVal : Int) (baseV extraV : Val)
    (m m1 : Mem) (n : Nat) (w : Loop7Wit)
    (hst : PStage3StepProps ctx fr mn mx root matchV baseV extraV m m1 n w)
    {hv : FieldVals} {m_l8 m_c : Mem}
    (hcomp_l8 : Complete ctx.f ctx.codesVal.toNat →
      (∀ idx < 2 ^ root,
        (rev root idx * 2 ^ (15 - root) < canK ctx.f ctx.codesVal.toNat (w.sym + 1) ∨ (w.drop = root ∧ idx = w.low)) →
        RootSlotExact prog.tags m_l8 ctx.tb ctx.toff ctx.f ctx.codesVal.toNat root w.used w.nextOff w.drop w.low w.curr
          (decide (ctx.typeCode.toNat = 2)) idx) ∧
      (∀ idx, 2 ^ root ≤ idx → idx < w.nextOff →
        SlotValid prog.tags m_l8 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx) ∧
      (w.drop = root → ∀ offset < 2 ^ w.curr,
        (pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ w.curr + rev w.curr offset) *
          2 ^ (15 - (root + w.curr)) < canK ctx.f ctx.codesVal.toNat (w.sym + 1) →
        SubSlotExact prog.tags m_l8 ctx.tb ctx.toff ctx.f ctx.codesVal.toNat root w.used w.nextOff w.curr
          (pre ctx.f ctx.codesVal.toNat root w.sym) (decide (ctx.typeCode.toNat = 2)) offset))
    (hhuffNext_lt : (if incrLoop w.huff (w.len - 1) ≠ 0 then
        (w.huff &&& (incrLoop w.huff (w.len - 1) - 1)) + incrLoop w.huff (w.len - 1) else 0) < 2 ^ 16)
    (hhuffNext_step : w.sym + 1 < Tc ctx.f ctx.codesVal.toNat 15 →
      (if incrLoop w.huff (w.len - 1) ≠ 0 then
        (w.huff &&& (incrLoop w.huff (w.len - 1) - 1)) + incrLoop w.huff (w.len - 1) else 0) =
      rev (lenAt ctx.f ctx.codesVal.toNat (w.sym + 1)) (Math.Inftrees.val ctx.f ctx.codesVal.toNat (w.sym + 1)))
    (heff_mc : fr.eff m_c)
    (heff_l7_c : LocalEffect m m_c os os
      [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)]
      (fun b => b = fr.hereBid ∨ b = fr.countBid) (fun _ => False) (fun _ => False))
    (hcnt_mc : ∀ l, 1 ≤ l → l ≤ 15 → readU16At prog.tags m_c fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat (w.sym + 1) l))
    (hh_mc : StructAt prog.tags m_c fr.hereBid 0 codeCTySchema true hv)
    (htp_mc : Sem.readVal prog.tags m_c ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (hbp_mc : Sem.readVal prog.tags m_c ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0)))
    (htb_eq_mc : m_c.blocks ctx.tb = m_l8.blocks ctx.tb) :
    let rv_s2 : TableRegVals :=
      { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits mn),
        v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits mn),
        v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
        v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
        v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
        v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits leftVal),
        v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root)),
        v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ 32 - 1)),
        v_mask := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root - 1)),
        v_next := .ptr ctx.tb ctx.toff,
        v_base := baseV, v_extra := extraV,
        v_match := .int .u32 (BitVec.ofNat IntKind.u32.bits matchV) }
    let incr' := incrLoop w.huff (w.len - 1)
    let huffNext : Nat := if incr' ≠ 0 then (w.huff &&& (incr' - 1)) + incr' else 0
    ∀ lenNext : Nat,
      w.sym + 1 < Tc ctx.f ctx.codesVal.toNat 15 →
      lenNext = lenAt ctx.f ctx.codesVal.toNat (w.sym + 1) →
      vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
        (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32)
        (mkPKBlk7 userExt ctx fr k m rv_s2 n)
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
          { rv_s2 with
            v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits (w.sym + 1)),
            v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenNext),
            v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ w.curr)),
            v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits w.curr),
            v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits w.drop),
            v_left := w.leftV,
            v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits w.used),
            v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext),
            v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits incr'),
            v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
            v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits w.low),
            v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * w.nextOff)) },
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m_c, os⟩
        ((loop7BodyList prog).drop 11) := by
  intro rv_s2 incr' huffNext lenNext hsym1_lt hlenNext_at
  rcases id hst with ⟨_hmn1, _hmn_r, _hr_mx, hmx15, _, _, _, _, _, hT_pos, hmx_eq,
    hfits, hcase, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw_drop_cases,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  change huffNext < 2 ^ 16 at hhuffNext_lt
  change w.sym + 1 < Tc ctx.f ctx.codesVal.toNat 15 →
    huffNext = rev (lenAt ctx.f ctx.codesVal.toNat (w.sym + 1))
      (Math.Inftrees.val ctx.f ctx.codesVal.toNat (w.sym + 1)) at hhuffNext_step
  have hcomp : Complete ctx.f ctx.codesVal.toNat := by
    rcases hcase with hc | ⟨_, hmx1⟩
    · exact hc
    · by_contra hnc
      have ⟨hT1, _, _, _, _⟩ := single_code_of_incomplete hfits hnc hT_pos (hmx_eq.symm.trans hmx1)
      change Tc ctx.f ctx.codesVal.toNat 15 = 1 at hT1; omega
  have hcomp_mc :
      (∀ idx < 2 ^ root,
        (rev root idx * 2 ^ (15 - root) < canK ctx.f ctx.codesVal.toNat (w.sym + 1) ∨ (w.drop = root ∧ idx = w.low)) →
        RootSlotExact prog.tags m_c ctx.tb ctx.toff ctx.f ctx.codesVal.toNat root w.used w.nextOff w.drop w.low w.curr
          (decide (ctx.typeCode.toNat = 2)) idx) ∧
      (∀ idx, 2 ^ root ≤ idx → idx < w.nextOff →
        SlotValid prog.tags m_c ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx) ∧
      (w.drop = root → ∀ offset < 2 ^ w.curr,
        (pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ w.curr + rev w.curr offset) *
          2 ^ (15 - (root + w.curr)) < canK ctx.f ctx.codesVal.toNat (w.sym + 1) →
        SubSlotExact prog.tags m_c ctx.tb ctx.toff ctx.f ctx.codesVal.toNat root w.used w.nextOff w.curr
          (pre ctx.f ctx.codesVal.toNat root w.sym) (decide (ctx.typeCode.toNat = 2)) offset) :=
    ⟨fun idx hi hc => ((hcomp_l8 hcomp).1 idx hi hc).congr_block htb_eq_mc,
     fun idx h1 h2 => ((hcomp_l8 hcomp).2.1 idx h1 h2).of_blocks_eq htb_eq_mc,
     fun hd off ho hc => ((hcomp_l8 hcomp).2.2 hd off ho hc).congr_block htb_eq_mc⟩
  have hhuff1_eq : huffNext = rev lenNext (Math.Inftrees.val ctx.f ctx.codesVal.toNat (w.sym + 1)) := by
    rw [hlenNext_at]; exact hhuffNext_step hsym1_lt
  have hlenNext_mx : lenNext ≤ mx := by rw [hlenNext_at, hmx_eq]; exact lenAt_le_mxl hsym1_lt
  have hmask_and := mask_and_mod_lt huffNext root
  have hlow_lt32 : w.low < 2 ^ 32 := by
    rcases hw_drop_cases with ⟨_, _, _, hlow_eq, _, _⟩ | ⟨_, _, _, hlow_eq, _, _, _, _, _, _⟩
    · omega
    · have := Nat.mod_lt w.huff (Nat.two_pow_pos root); omega
  have hv_root_s2 : rv_s2.v_root = .int .u32 (BitVec.ofNat IntKind.u32.bits root) := rfl
  have hv_mask_s2 : rv_s2.v_mask = .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root - 1)) := rfl
  rw [loop7_drop11_eq prog, vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk]
  simp only [vcExprR_binary_mk, vcExprR_var_mk, vcVarCont_some, hv_root_s2,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    vcBinary_u32_gt_u32 (show lenNext < 2 ^ 32 by omega) (show root < 2 ^ 32 by omega)]
  vc_split
  · intro hgt_r
    simp only [vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_var_mk, vcVarCont_some, hv_mask_s2,
      RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay,
      List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
      vcBinary_u32_bitAnd_u32 (show huffNext < 2 ^ 32 by omega) (show 2 ^ root - 1 < 2 ^ 32 by omega),
      hmask_and.1, vcBinary_u32_ne_u32 (show huffNext % 2 ^ root < 2 ^ 32 by omega) hlow_lt32]
    vc_split
    · intro hne_low
      exact p_stage3_open_subtable userExt ctx fr k hk_ret mn mx root matchV leftVal baseV extraV
        m m1 m_c n w hst hcomp hsym1_lt hlenNext_at hhuff1_eq hhuffNext_lt hlenNext_mx
        heff_mc heff_l7_c hcnt_mc hh_mc htp_mc hbp_mc hcomp_mc hgt_r hne_low
    · intro heq_low
      exact p_stage3_stay_same userExt ctx fr k mn mx root matchV leftVal baseV extraV
        m m1 m_c n w hst hcomp hsym1_lt hlenNext_at hhuff1_eq heff_l7_c hcnt_mc hh_mc hcomp_mc
        (Or.inr ⟨hgt_r, Classical.not_not.mp heq_low⟩)
  · intro hle_r
    exact p_stage3_stay_same userExt ctx fr k mn mx root matchV leftVal baseV extraV
      m m1 m_c n w hst hcomp hsym1_lt hlenNext_at hhuff1_eq heff_l7_c hcnt_mc hh_mc hcomp_mc
      (Or.inl (by omega))

end Zlib.Proof.Infback
