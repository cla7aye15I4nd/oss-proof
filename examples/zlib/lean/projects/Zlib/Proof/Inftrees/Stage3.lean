import Zlib.Proof.Inftrees.Stage3Tail

/-!
# `inflate_table` Stage 3 Main Loop 7 VC (`Zlib.Proof.InftreesStage3`)
-/

namespace Zlib.Proof.InftreesStage3

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inftrees Zlib.Proof.Math.Inftrees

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


set_option maxHeartbeats 3200000 in
/-- Statements `[0..11]` of Loop 7 starting from `here.bits = ...` and branching on `work[sym]` vs `match`. -/
theorem stage3_here_branches {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx)
    (k : ContPost)
    (hk_ret : ∀ rv m_ret os_ret,
      FrozenInflateTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    (mn mx root matchV : Nat) (leftVal : Int) (baseV extraV : Val)
    (m m1 : Mem) (n : Nat) (w : Loop7Wit)
    (hst : Stage3StepProps ctx fr mn mx root matchV baseV extraV m m1 n w) :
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
        v_base := baseV,
        v_extra := extraV,
        v_match := .int .u32 (BitVec.ofNat IntKind.u32.bits matchV) }
    let rv_cur : TableRegVals :=
      { rv_s2 with
        v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits w.sym),
        v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits w.len),
        v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits w.minV),
        v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits w.curr),
        v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits w.drop),
        v_left := w.leftV,
        v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits w.used),
        v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits w.huff),
        v_incr := w.incrV,
        v_fill := w.fillV,
        v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits w.low),
        v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * w.nextOff)) }
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32)
      (mkKBlk7 userExt ctx fr k m rv_s2 n)
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_cur,
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m1, os⟩
      (loop7BodyList prog) := by
  intro rv_s2 rv_cur
  rcases id hst with ⟨_hmn1, _hmn_r, _hr_mx, _hmx15, _hr_r0, _hr_clamp, hc0_s2, hc1_s2,
    hc2_s2, _hT_pos, _hmx_eq, _hfits, _hcase, _hcodesB, _hT_le, _hpow_r_le,
    _hpow_r_pos, hmatch_lt, _hf_m, _hwr15, _hwmx15, hw_sym_lt, _hn_eq, _hw_len_at,
    _hw_huff_eq, _hw_curr1, _hw_dc_le, _hw_len_le, _hw_no_used, _hw_2r_used, _hw_c0, _hw_c1,
    _hw_c2, hw_drop_cases, _heff_l7, _hcnt_l7, hhere_l7, _hcomp_l7, _hw_used_cap, _hw_used_1332,
    _hw_len_b, _hw_drop_cases', hw_ld_pos, _hw_huff_lt, _hw_huff_16, heff_m1, hwork_m1, _htp_m1,
    _hbp_m1, _hhere_ne_tb, hhere_ne_wb, _hhere_ne_tp, _hhere_ne_bp, _hcnt_ne_tb, _hcnt_ne_wb, _hcnt_ne_tp,
    _hcnt_ne_bp⟩
  have after_here := stage3_after_here userExt ctx fr k hk_ret mn mx root matchV leftVal baseV extraV m m1 n w hst
  rcases hhere_l7 with ⟨hereVals0, hh0⟩
  have hhere_blk0 : ∃ blk, m1.blocks fr.hereBid = some blk := by rcases hh0.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have hfl_op : fieldLayout? prog.tags codeCTy "op" = some (0, .int .u8) :=
    hh0.layoutOK.fieldLayoutSome ⟨"op", 0, .int .u8, 1, 1⟩ (by simp [codeCTySchema, codeSchema])
  have hfl_bi : fieldLayout? prog.tags codeCTy "bits" = some (1, .int .u8) :=
    hh0.layoutOK.fieldLayoutSome ⟨"bits", 1, .int .u8, 1, 1⟩ (by simp [codeCTySchema, codeSchema])
  have hfl_va : fieldLayout? prog.tags codeCTy "val" = some (2, .int .u16) :=
    hh0.layoutOK.fieldLayoutSome ⟨"val", 2, .int .u16, 2, 2⟩ (by simp [codeCTySchema, codeSchema])
  obtain ⟨m_b, hwr_b, hh_b, hmut_b⟩ := hh0.writeField_some (fld := "bits")
    (fd := ⟨"bits", 1, .int .u8, 1, 1⟩) rfl rfl ⟨BitVec.ofNat 8 (w.len - w.drop), rfl⟩
  have hmut_b0 : MemMutRange m1 m_b fr.hereBid 0 4 := by
    dsimp only at hmut_b; have h0i : (0 : Int64).toInt = 0 := rfl; rw [h0i] at hmut_b
    exact hmut_b.widen (by omega) (by omega)
  have heff_mb : fr.eff m_b :=
    heff_m1.step_memMutRange_gen hmut_b0 (by rcases hhere_blk0 with ⟨bk, hb⟩; simp [hb]) (Or.inl (Or.inl rfl))
  have hhh_blk_b : ∃ blk, m_b.blocks fr.hereBid = some blk := by rcases hh_b.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  obtain ⟨hrd_ws, hws_lt, _⟩ := hwork_m1 w.sym hw_sym_lt
  let w_sym := (wsAux ctx.f ctx.codesVal.toNat 15).getD w.sym 0
  have hwb_slb := fr.arraySlice_wb heff_mb
  have hwb_blkb : ∃ blk, m_b.blocks ctx.wb = some blk := by rcases hwb_slb.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have hadd_ws := evalPtrAdd_u16 (cfg := zlibPointerConfig) hwb_slb (show w.sym ≤ 288 by omega)
  have hrd_ws_b : Sem.readVal prog.tags m_b ctx.wb
      (Int64.ofInt (ctx.woff.toInt + 2 * (w.sym : Int))) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 w_sym)) := by
    rw [readVal_eq_of_blocks_eq prog.tags (hmut_b0.2.1 ctx.wb hhere_ne_wb.symm)]; exact hrd_ws
  have hbr_cond : ∀ idx, (w.drop = 0 → idx < 2 ^ root) → (w.drop = root → 2 ^ root ≤ idx) →
      if decide (idx < 2 ^ root) = true then w.len - w.drop ≤ root else root + (w.len - w.drop) ≤ 15 := by
    intro idx h0 hr
    rcases hw_drop_cases with ⟨hd0, _, _, _, hlr, _⟩ | ⟨hdr, _, hlg, _, _, _, _, _, _, _⟩
    · have hi := h0 hd0; simp only [decide_eq_true hi, ↓reduceIte]; omega
    · have hi := hr hdr; simp only [decide_eq_false (show ¬ idx < 2 ^ root by omega), Bool.false_eq_true, ↓reduceIte]; omega
  -- Enter Loop 7 body block
  let rest2 := (loop7BodyList prog).drop 2
  have hstep_split : loop7BodyList prog =
      (loop7BodyList prog).take 2 ++ rest2 := (List.take_append_drop 2 _).symm
  rw [hstep_split]
  dsimp only [append_eq, loop7BodyList_eq, rawLoop7Stmts, rawInflateTableStmts, inftreesTU_fn_inflate_table,
    inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux, List.append, List.contains,
    List.elem, List.any, List.take, List.drop]
  -- [0] `here.bits = (unsigned char)(len - drop);`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
  simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk,
    vcExprR_var_mk, vcVarCont_some, rv_cur, rv_s2,
    RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_bi, isAggTy, isScalarPlaceTy,
    CTy.unqual, CTy.decay, ne_eq, reduceCtorEq, not_false_eq_true,
    vcBinary_u32_sub_u32 (show w.drop ≤ w.len by rcases hw_drop_cases with h | h <;> omega) (by omega),
    vcCast_int, vcPureCast_u8_of_u32 (n := w.len - w.drop) (by omega), vcPureCast_u8_of_u8,
    vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, hhere_blk0,
    List.not_mem_nil, false_implies, forall_const, true_and]
  simp only [val_u8_ofNat_eq] at hwr_b
  rw [hwr_b]; dsimp only
  -- [1] `if (work[sym] + 1U < match) { ... } else if (work[sym] >= match) { ... } else { ... }`
  rw [vcStmtListGen_cons_of_ne_nil (drop_loop7_ne_nil prog (by omega)), vcStmtGen_ifStmt_some_mk]
  simp only [vcExprR_binary_mk, vcExprR_index_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay,
    List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
    vcReadHeapPlace, isNonAggRvalTy,
    valAsInt_u32_bits w.sym (by omega), hadd_ws, hwb_blkb, hrd_ws_b, Sem.ofIntCast,
    vcBinary_u16_add_u32_one (v := w_sym) (by omega),
    vcBinary_u32_lt_u32 (show w_sym + 1 < 2 ^ 32 by omega) hmatch_lt]
  vc_split
  · -- Branch 1 (`work[sym] + 1U < match`): literal (`op = 0`, `val = work[sym]`)
    intro hlt_m
    have htc_ne2 : ctx.typeCode.toNat ≠ 2 := by
      intro h2; have := (hc2_s2 h2).2.1; omega
    have hw_le258 : w_sym ≤ 258 := by
      have := ctx.htc_le
      rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1) with h0 | h1
      · have := (hc0_s2 h0).2.2; omega
      · have := (hc1_s2 h1).2.1; omega
    obtain ⟨m_o, hwr_o, hh_o, hmut_o⟩ := hh_b.writeField_some (fld := "op")
      (fd := ⟨"op", 0, .int .u8, 1, 1⟩) rfl rfl ⟨BitVec.ofNat 8 0, rfl⟩
    obtain ⟨m_v, hwr_v, hh_v, hmut_v⟩ := hh_o.writeField_some (fld := "val")
      (fd := ⟨"val", 2, .int .u16, 2, 2⟩) rfl rfl ⟨BitVec.ofNat 16 w_sym, rfl⟩
    have hmut_ov : MemMutRange m1 m_v fr.hereBid 0 4 := by
      dsimp only at hmut_o hmut_v; have h0i : (0 : Int64).toInt = 0 := rfl; rw [h0i] at hmut_o hmut_v
      exact (hmut_b0.trans (hmut_o.widen (by omega) (by omega))).trans (hmut_v.widen (by omega) (by omega))
    have hhh_blk_o : ∃ blk, m_o.blocks fr.hereBid = some blk := by rcases hh_o.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    have heff_mo : fr.eff m_o :=
      heff_mb.step_memMutRange_gen hmut_o (by rcases hhh_blk_b with ⟨bk, hb⟩; simp [hb]) (Or.inl (Or.inl rfl))
    have hwb_slo := fr.arraySlice_wb heff_mo
    have hwb_blko : ∃ blk, m_o.blocks ctx.wb = some blk := by rcases hwb_slo.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    have hadd_wso := evalPtrAdd_u16 (cfg := zlibPointerConfig) hwb_slo (show w.sym ≤ 288 by omega)
    have hrd_ws_o : Sem.readVal prog.tags m_o ctx.wb
        (Int64.ofInt (ctx.woff.toInt + 2 * (w.sym : Int))) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 w_sym)) := by
      rw [readVal_eq_of_blocks_eq prog.tags (hmut_o.2.1 ctx.wb hhere_ne_wb.symm)]; exact hrd_ws_b
    unfold vcStmtGen
    -- `here.op = (unsigned char)0;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
    simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_lit_mk,
      RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_op, isAggTy, CTy.unqual,
      Sem.ofIntCast, vcCast_int,
      show vcPureCast? (.int .u8) (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) =
        some (.int .u8 (BitVec.ofNat IntKind.u8.bits 0)) from rfl,
      vcPureCast_u8_of_u8,
      vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, hhh_blk_b,
      List.not_mem_nil, false_implies, forall_const, true_and]
    dsimp only at hwr_o hwr_v
    simp only [val_u8_ofNat_eq] at hwr_o
    simp only [val_u16_ofNat_eq] at hwr_v
    rw [hwr_o]; dsimp only
    -- `here.val = work[sym];`
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
    simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_index_mk, vcExprR_var_mk, vcVarCont_some,
      RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_va, isAggTy, isScalarPlaceTy,
      CTy.unqual, CTy.decay, ne_eq, reduceCtorEq, not_false_eq_true,
      vcReadHeapPlace, isNonAggRvalTy,
      valAsInt_u32_bits w.sym (by omega), hadd_wso, hwb_blko, hrd_ws_o, val_u16_ofNat_eq,
      vcAssignPlaceFinish, Sem.assignOpToBin?, vcCast_int, vcPureCast_u16_of_u16,
      valScalarTyped_u16_eq, hhh_blk_o, List.not_mem_nil, false_implies, forall_const, true_and]
    rw [hwr_v]; dsimp only
    rw [exitBlock_table_noop _ _ _ rfl rfl rfl]
    exact after_here 0 w_sym m_v _ hmut_ov hh_v
      (by simp [FieldVals.set]) (by simp [FieldVals.set]) (by simp [FieldVals.set])
      (by omega) (by omega)
      (fun idx h0 hr => by
        rw [decide_eq_false htc_ne2]
        exact codeSlotEntryValid_literal hw_ld_pos (by omega) (hbr_cond idx h0 hr) hw_le258)
  · -- `else if (work[sym] >= match) { ... } else { ... }`
    intro hge_m1
    rw [vcStmtGen_ifStmt_some_mk]
    simp only [vcExprR_binary_mk, vcExprR_index_mk, vcExprR_var_mk, vcVarCont_some,
      RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay,
      List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
      vcReadHeapPlace, isNonAggRvalTy,
      valAsInt_u32_bits w.sym (by omega), hadd_ws, hwb_blkb, hrd_ws_b,
      vcBinary_u16_ge_u32 (a := w_sym) (b := matchV) (by omega) hmatch_lt]
    vc_split
    · -- Branch 2 (`work[sym] >= match`): length or distance base/extra lookup
      intro hge_m
      have htc_ne0 : ctx.typeCode.toNat ≠ 0 := by
        intro h0; have := (hc0_s2 h0).2.2; have := (ctx.hcodes0 h0).2; omega
      let idx := w_sym - matchV
      -- Extract static table reads & `CodeSlotEntryValid` uniformly for LENS (1) and DISTS (2)
      have hstatic : ∃ (b_ex b_ba : BlockId) (bv_ex bv_ba : BitVec IntKind.u16.bits),
          extraV = .ptr b_ex 0 ∧ baseV = .ptr b_ba 0 ∧
          (∃ blk_ex, m_b.blocks b_ex = some blk_ex ∧ 2 * idx ≤ blk_ex.size) ∧
          (∃ blk_ba, m_b.blocks b_ba = some blk_ba ∧ 2 * idx ≤ blk_ba.size) ∧
          Sem.readVal prog.tags m_b b_ex (Int64.ofNat (2 * idx)) (.int .u16) = some (.int .u16 bv_ex) ∧
          Sem.readVal prog.tags m_b b_ba (Int64.ofNat (2 * idx)) (.int .u16) = some (.int .u16 bv_ba) ∧
          (∀ i, (w.drop = 0 → i < 2 ^ root) → (w.drop = root → 2 ^ root ≤ i) →
            CodeSlotEntryValid (decide (i < 2 ^ root)) (decide (ctx.typeCode.toNat = 2)) w.used root
              (BitVec.ofNat 8 bv_ex.toNat).toNat (w.len - w.drop) bv_ba.toNat) := by
        have hle := ctx.htc_le
        rcases (by omega : ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with h1 | h2
        · obtain ⟨_, hm1, hba1, hex1⟩ := hc1_s2 h1
          have hidx29 : idx < 29 := by have := (ctx.hcodes1 h1).2; dsimp only [idx]; omega
          obtain ⟨hb_le, bv_le, hrd_le, hbv_le, _, _⟩ := fr.read_lext heff_mb (show idx < 31 by omega)
          obtain ⟨hb_lb, bv_lb, hrd_lb, hbv_lb, _⟩ := fr.read_lbase heff_mb (show idx < 31 by omega)
          refine ⟨ctx.b_le, ctx.b_lb, bv_le, bv_lb, hex1, hba1,
            ⟨ctx.blk_le, hb_le, by rw [ctx.hsz_le]; omega⟩,
            ⟨ctx.blk_lb, hb_lb, by rw [ctx.hsz_lb]; omega⟩, hrd_le, hrd_lb, fun i h0 hr => ?_⟩
          rw [decide_eq_false (show ctx.typeCode.toNat ≠ 2 by omega), hbv_le, hbv_lb]
          exact codeSlotEntryValid_lbase hw_ld_pos (by omega) (hbr_cond i h0 hr) hidx29
        · obtain ⟨_, hm2, hba2, hex2⟩ := hc2_s2 h2
          have hidx32 : idx < 32 := by have := (ctx.hcodes2 h2).2; dsimp only [idx]; omega
          obtain ⟨hb_de, bv_de, hrd_de, hbv_de, _, _⟩ := fr.read_dext heff_mb hidx32
          obtain ⟨hb_db, bv_db, hrd_db, hbv_db, _⟩ := fr.read_dbase heff_mb hidx32
          refine ⟨ctx.b_de, ctx.b_db, bv_de, bv_db, hex2, hba2,
            ⟨ctx.blk_de, hb_de, by rw [ctx.hsz_de]; omega⟩,
            ⟨ctx.blk_db, hb_db, by rw [ctx.hsz_db]; omega⟩, hrd_de, hrd_db, fun i h0 hr => ?_⟩
          rw [decide_eq_true h2, hbv_de, hbv_db]
          exact codeSlotEntryValid_dbase hw_ld_pos (by omega) (hbr_cond i h0 hr) hidx32
      rcases hstatic with ⟨b_ex, b_ba, bv_ex, bv_ba, hex_eq, hba_eq,
        ⟨blk_ex, hb_ex, hsz_ex⟩, ⟨blk_ba, hb_ba, hsz_ba⟩, hrd_ex, hrd_ba, hvalid_st⟩
      let opNat := (BitVec.ofNat 8 bv_ex.toNat).toNat
      have hop_bv : BitVec.ofNat 8 opNat = BitVec.ofNat 8 bv_ex.toNat := by
        dsimp only [opNat]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      obtain ⟨m_o, hwr_o, hh_o, hmut_o⟩ := hh_b.writeField_some (fld := "op")
        (fd := ⟨"op", 0, .int .u8, 1, 1⟩) rfl rfl ⟨BitVec.ofNat 8 bv_ex.toNat, rfl⟩
      obtain ⟨m_v, hwr_v, hh_v, hmut_v⟩ := hh_o.writeField_some (fld := "val")
        (fd := ⟨"val", 2, .int .u16, 2, 2⟩) rfl rfl ⟨bv_ba, rfl⟩
      have hmut_ov : MemMutRange m1 m_v fr.hereBid 0 4 := by
        dsimp only at hmut_o hmut_v; have h0i : (0 : Int64).toInt = 0 := rfl; rw [h0i] at hmut_o hmut_v
        exact (hmut_b0.trans (hmut_o.widen (by omega) (by omega))).trans (hmut_v.widen (by omega) (by omega))
      have hhh_blk_o : ∃ blk, m_o.blocks fr.hereBid = some blk := by rcases hh_o.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
      have heff_mo : fr.eff m_o :=
        heff_mb.step_memMutRange_gen hmut_o (by rcases hhh_blk_b with ⟨bk, hb⟩; simp [hb]) (Or.inl (Or.inl rfl))
      have hwb_slo := fr.arraySlice_wb heff_mo
      have hwb_blko : ∃ blk, m_o.blocks ctx.wb = some blk := by rcases hwb_slo.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
      have hadd_wso := evalPtrAdd_u16 (cfg := zlibPointerConfig) hwb_slo (show w.sym ≤ 288 by omega)
      have hrd_ws_o : Sem.readVal prog.tags m_o ctx.wb
          (Int64.ofInt (ctx.woff.toInt + 2 * (w.sym : Int))) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 w_sym)) := by
        rw [readVal_eq_of_blocks_eq prog.tags (hmut_o.2.1 ctx.wb hhere_ne_wb.symm)]; exact hrd_ws_b
      have hba_ne_here : b_ba ≠ fr.hereBid := by
        intro heq; subst heq
        have hle := ctx.htc_le
        rcases (by omega : ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with h1 | h2
        · rw [(hc1_s2 h1).2.2.1] at hba_eq; injection hba_eq with h _
          exact fr.not_stk_of_init_some (ctx.m_init_ro_static ctx.hm0_lb (by rw [ctx.hsz_lb]; omega)) (Or.inl h)
        · rw [(hc2_s2 h2).2.2.1] at hba_eq; injection hba_eq with h _
          exact fr.not_stk_of_init_some (ctx.m_init_ro_static ctx.hm0_db (by rw [ctx.hsz_db]; omega)) (Or.inl h)
      have hb_ba_o : m_o.blocks b_ba = some blk_ba := (hmut_o.2.1 b_ba hba_ne_here).trans hb_ba
      have hrd_ba_o : Sem.readVal prog.tags m_o b_ba (Int64.ofNat (2 * idx)) (.int .u16) =
          some (.int .u16 bv_ba) := by
        rw [readVal_eq_of_blocks_eq prog.tags (hmut_o.2.1 b_ba hba_ne_here)]; exact hrd_ba
      have hadd_ex := evalPtrAdd_const_u16 (cfg := zlibPointerConfig) (tags := prog.tags) hb_ex hsz_ex
      have hadd_ba := evalPtrAdd_const_u16 (cfg := zlibPointerConfig) (tags := prog.tags) hb_ba_o hsz_ba
      dsimp only [idx] at hadd_ex hrd_ex hadd_ba hrd_ba_o
      dsimp only at hwr_o hwr_v
      unfold vcStmtGen
      -- `here.op = (unsigned char)(extra[work[sym] - match]);`
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
      simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_index_mk,
        vcExprR_binary_mk, vcExprR_var_mk, vcVarCont_some, hex_eq,
        RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_op, isAggTy, isScalarPlaceTy,
        CTy.unqual, CTy.decay, ne_eq, reduceCtorEq, not_false_eq_true,
        vcReadHeapPlace, isNonAggRvalTy,
        valAsInt_u32_bits w.sym (by omega), hadd_ws, hwb_blkb, hrd_ws_b,
        vcBinary_u16_sub_u32 hge_m (by omega), valAsInt_u32_bits (w_sym - matchV) (by omega),
        hadd_ex, hb_ex, Option.some.injEq, exists_eq', readVal_u16_of_const_u16, hrd_ex,
        vcCast_int, vcPureCast_u8_of_u16_bv, vcPureCast_u8_of_u8,
        vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, hhh_blk_b,
        List.not_mem_nil, false_implies, forall_const, true_and]
      simp only [val_u8_ofNat_eq] at hwr_o
      rw [hwr_o]; dsimp only
      -- `here.val = base[work[sym] - match];`
      rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
      simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_index_mk, vcExprR_binary_mk,
        vcExprR_var_mk, vcVarCont_some, hba_eq,
        RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_va, isAggTy, isScalarPlaceTy,
        CTy.unqual, CTy.decay, ne_eq, reduceCtorEq, not_false_eq_true,
        vcReadHeapPlace, isNonAggRvalTy,
        valAsInt_u32_bits w.sym (by omega), hadd_wso, hwb_blko, hrd_ws_o,
        vcBinary_u16_sub_u32 hge_m (by omega), valAsInt_u32_bits (w_sym - matchV) (by omega),
        hadd_ba, hb_ba_o, Option.some.injEq, exists_eq', readVal_u16_of_const_u16, hrd_ba_o,
        vcAssignPlaceFinish, Sem.assignOpToBin?, vcCast_int, vcPureCast_u16_of_u16,
        valScalarTyped_u16_eq, hhh_blk_o, List.not_mem_nil, false_implies, forall_const, true_and]
      rw [hwr_v]; dsimp only
      rw [exitBlock_table_noop _ _ _ rfl rfl rfl]
      have ha : vcStmtListGen true prog zlibPointerConfig
          (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
          (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32)
          (mkKBlk7 userExt ctx fr k m rv_s2 n)
          ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
            ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_cur,
           mkTableStack fr.hereBid fr.countBid fr.offsBid, m_v, os⟩
          ((loop7BodyList prog).drop 2) :=
        after_here opNat bv_ba.toNat m_v _ hmut_ov hh_v
          (by simp [FieldVals.set, hop_bv]) (by simp [FieldVals.set])
          (by
            have h16 : Val.int .u16 bv_ba = Val.int .u16 (BitVec.ofNat 16 bv_ba.toNat) := by
              rw [val_u16_ofNat_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            simp [FieldVals.set, h16])
          (BitVec.isLt (BitVec.ofNat 8 bv_ex.toNat))
          (show bv_ba.toNat < 65536 from BitVec.isLt bv_ba) hvalid_st
      dsimp only [rv_cur, rv_s2] at ha
      rw [hba_eq, hex_eq] at ha
      exact ha
    · -- Branch 3 (`else`): end-of-block (`op = 96`, `val = 0`)
      intro _
      obtain ⟨m_o, hwr_o, hh_o, hmut_o⟩ := hh_b.writeField_some (fld := "op")
        (fd := ⟨"op", 0, .int .u8, 1, 1⟩) rfl rfl ⟨BitVec.ofNat 8 96, rfl⟩
      obtain ⟨m_v, hwr_v, hh_v, hmut_v⟩ := hh_o.writeField_some (fld := "val")
        (fd := ⟨"val", 2, .int .u16, 2, 2⟩) rfl rfl ⟨BitVec.ofNat 16 0, rfl⟩
      have hmut_ov : MemMutRange m1 m_v fr.hereBid 0 4 := by
        dsimp only at hmut_o hmut_v; have h0i : (0 : Int64).toInt = 0 := rfl; rw [h0i] at hmut_o hmut_v
        exact (hmut_b0.trans (hmut_o.widen (by omega) (by omega))).trans (hmut_v.widen (by omega) (by omega))
      have hhh_blk_o : ∃ blk, m_o.blocks fr.hereBid = some blk := by rcases hh_o.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
      have h32_64 : vcBinary zlibPointerConfig prog.tags m_b .add
          (.int .i32 (BitVec.ofInt IntKind.i32.bits 32)) (.int .i32)
          (.int .i32 (BitVec.ofInt IntKind.i32.bits 64)) (.int .i32) =
          fun K => K (.int .i32 (BitVec.ofInt IntKind.i32.bits 96)) (.int .i32) := by
        funext K; apply propext
        dsimp only [vcBinary, CTy.intKind?, CTy.unqual, vcIntBinOp, valIntNum]
        have h1 : IntKind.i32.usualArith .i32 = .i32 := rfl
        have h2 : (BitVec.ofInt 32 32).toInt = 32 := by decide
        have h3 : (BitVec.ofInt 32 64).toInt = 64 := by decide
        have h4 : IntKind.i32.inRange (32 + 64) = true := by decide
        have h5 : BitVec.ofInt 32 32 + BitVec.ofInt 32 64 = BitVec.ofInt 32 96 := by decide
        rw [h1]; simp only [IntKind.signed, IntKind.bits, ↓reduceIte, h2, h3, h4, true_and, true_implies]
        change K (.int .i32 (BitVec.ofInt 32 32 + BitVec.ofInt 32 64)) (.int .i32) ↔ _
        rw [h5]
      dsimp only at hwr_o hwr_v
      unfold vcStmtGen
      -- `here.op = (unsigned char)(32 + 64);`
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
      simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_paren_mk,
        vcExprR_binary_mk, vcExprR_lit_mk,
        RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_op, isAggTy, CTy.unqual,
        Sem.ofIntCast, h32_64, vcCast_int,
        show vcPureCast? (.int .u8) (.int .i32 (BitVec.ofInt IntKind.i32.bits 96)) =
          some (.int .u8 (BitVec.ofNat IntKind.u8.bits 96)) from rfl,
        vcPureCast_u8_of_u8,
        vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, hhh_blk_b,
        List.not_mem_nil, false_implies, forall_const, true_and]
      simp only [val_u8_ofNat_eq] at hwr_o
      rw [hwr_o]; dsimp only
      -- `here.val = 0;`
      rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
      simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_lit_mk,
        RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_va, isAggTy, CTy.unqual,
        Sem.ofIntCast, vcAssignPlaceFinish, Sem.assignOpToBin?,
        vcCast_int,
        show vcPureCast? (.int .u16) (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) =
          some (.int .u16 (BitVec.ofNat IntKind.u16.bits 0)) from rfl,
        valScalarTyped_u16_eq, hhh_blk_o, List.not_mem_nil, false_implies, forall_const, true_and]
      simp only [val_u16_ofNat_eq] at hwr_v
      rw [hwr_v]; dsimp only
      rw [exitBlock_table_noop _ _ _ rfl rfl rfl]
      exact after_here 96 0 m_v _ hmut_ov hh_v
        (by simp [FieldVals.set]) (by simp [FieldVals.set]) (by simp [FieldVals.set])
        (by omega) (by omega)
        (fun idx h0 hr => codeSlotEntryValid_eob hw_ld_pos (by omega) (hbr_cond idx h0 hr))


theorem inflateTable_drop49_eq (prog : Prog) :
    (inflateTableBodyList prog).drop 49 =
      .forLoop none none none (.block (loop7BodyList prog))
        (loop7Inv prog) (fun s => 288 - regNat s "sym") ::
      (inflateTableBodyList prog).drop 50 := rfl

theorem drop50_ne_nil (prog : Prog) : (inflateTableBodyList prog).drop 50 ≠ [] := by
  have hlen : (inflateTableBodyList prog).length = 54 := by
    unfold inflateTableBodyList inftreesTU_fn_inflate_table
    dsimp only; rw [annotateCStmtListAux_length]; rfl
  intro h; have := congrArg List.length h
  rw [List.length_drop, hlen, List.length_nil] at this; omega

theorem findGoto_drop50 (prog : Prog) (lbl : String) :
    AnnStmt.findGotoAnnList lbl ((inflateTableBodyList prog).drop 50) = none := rfl

/-- Stage 3 (`[49..53]`): Loop 7 main table-construction loop and final exit (`return 0`). -/
theorem stage3_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (k : ContPost)
    (hk_ret : ∀ rv m_ret os_ret,
      FrozenInflateTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    {s : SymState} (hs2 : Stage2Post ctx s) :
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k s
      ((inflateTableBodyList prog).drop 49) := by
  rcases hs2 with ⟨fr, mn, mx, root, matchV, leftVal, baseV, extraV, hos, hstk, hregs, heff_s2,
    hmn1, hmn_r, hr_mx, hmx15, hr_r0, hr_clamp, hc0_s2, hc1_s2, hc2_s2,
    hT_pos, hmn_eq, hmx_eq, hfits, hcase, hcnts_s2, hwork_s2, hhere_s2, htp_s2, hbp_s2⟩
  rcases s with ⟨regs, stk, m, os'⟩
  dsimp only at hos hstk hregs heff_s2 hcnts_s2 hwork_s2 hhere_s2 htp_s2 hbp_s2
  simp only [val_u32_ofNat_eq, val_i32_ofInt_eq] at hregs
  subst os' stk regs
  have hcodesB := ctx.codes_bounds
  have hT_le : Tc ctx.f ctx.codesVal.toNat 15 ≤ ctx.codesVal.toNat := Tc_le (f := ctx.f) 15 ctx.codesVal.toNat
  have hpow_r_le : 2 ^ root ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_r_pos : 1 ≤ 2 ^ root := Nat.two_pow_pos root
  have hmatch_lt : matchV < 2 ^ 32 := by
    have := ctx.htc_le
    rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with
      h0 | h1 | h2
    · have := (hc0_s2 h0).2.2; omega
    · have := (hc1_s2 h1).2.1; omega
    · have := (hc2_s2 h2).2.1; omega
  have hf_m : lenFn prog.tags m ctx.lb ctx.loff ctx.codesVal.toNat = ctx.f :=
    lenFn_eq_of_read_eq fun i hi => (fr.read_lens heff_s2 hi).trans (ctx.f_spec hi).1.symm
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
      v_base := baseV,
      v_extra := extraV,
      v_match := .int .u32 (BitVec.ofNat IntKind.u32.bits matchV) }
  rw [inflateTable_drop49_eq prog, vcStmtListGen_cons_of_ne_nil (drop50_ne_nil prog)]
  dsimp only [findGoto_drop50]
  apply vcStmtGen_forLoop_intro
  · -- Loop 7 Init (`sym = 0`, `len = mn`, `huff = 0`, `drop = 0`, `curr = root`, `used = 2 ^ root`)
    have htoff0 : Int64.ofInt (ctx.toff.toInt + 4 * (0 : Nat)) = ctx.toff := by simp [Int64.ofInt_toInt]
    have hmeas0 : 288 - regNat ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_s2,
        mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩ "sym" = 288 := by
      simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, rv_s2,
        BitVec.toNat_ofNat, IntKind.bits]
    refine ⟨⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.tb, ctx.wb,
      ctx.loff, ctx.tpo, ctx.bpo, ctx.toff, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid,
      rv_s2, root, mn, mx, matchV, 2 ^ root - 1, 0, mn, root, 0, 2 ^ root, 0, 2 ^ 32 - 1,
      0, 0, 0, .int .i32 (BitVec.ofInt IntKind.i32.bits leftVal), .undef, .undef⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by dsimp only; omega, hmx15, hmatch_lt, by dsimp only; omega, rfl, rfl,
      by dsimp only [rv_s2]; rw [htoff0]; rfl, ?_⟩
    dsimp only; rw [hf_m]
    refine ⟨hT_pos, hmeas0, hmn_eq, by simp [val_zero hT_pos],
      by omega, by omega, by omega, by omega, Nat.le_refl _,
      fun h0 => ⟨(hc0_s2 h0).2.1, by simp, fun _ => rfl, fun h => by omega⟩,
      fun h1 => (hc1_s2 h1).1,
      fun h2 => (hc2_s2 h2).1,
      Or.inl ⟨rfl, rfl, rfl, rfl, hmn_r, rfl⟩,
      (LocalEffect.refl m os).mono (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
        (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => False.elim h) (fun _ h => False.elim h),
      fun l hl1 hl15 => by rw [rem_init hl1]; exact hcnts_s2 l hl1 hl15,
      ⟨FieldVals.empty, hhere_s2⟩,
      fun _ => ⟨fun idx _ hlt => by
          rcases hlt with h1 | ⟨h2, _⟩
          · rw [canK_zero hT_pos] at h1; omega
          · omega,
        fun idx h1 h2 => by omega,
        fun h => by omega⟩⟩
  · -- Loop 7 Step
    intro n s1 ⟨w, hs0r, hs0s, hwr, hwmx, _hwm, _hwmk, hwnext, hwr15, hwmx15, _hwm_lt, _hwmk_lt,
      hos1, hst1, hr1, hw_sym_lt, hn_eq, hw_len_at, hw_huff_eq, hw_curr1, hw_dc_le, hw_len_le,
      hw_no_used, hw_2r_used, hw_c0, hw_c1, hw_c2, hw_drop_cases, heff_l7, hcnt_l7, hhere_l7, hcomp_l7⟩
    rcases s1 with ⟨r1, stk1, m1, os1⟩
    dsimp only at hs0r hs0s hos1 hst1 hr1 hw_sym_lt hn_eq hw_len_at hw_huff_eq hw_curr1 hw_dc_le hw_len_le
    dsimp only at hw_no_used hw_2r_used hw_c0 hw_c1 hw_c2 hw_drop_cases heff_l7 hcnt_l7 hhere_l7 hcomp_l7
    simp only [val_u32_ofNat_eq] at hwr hwmx hr1
    subst os1 stk1 r1
    obtain ⟨htc_w, hcv_w, hlb_w, hloff_w, htpb_w, htpo_w, hbpb_w, hbpo_w, hwb_w, hwoff_w, hrv0_w⟩ :=
      mkTableRegs_inj hs0r.symm
    obtain ⟨hhere_w, hcnt_w, _⟩ := mkTableStack_inj hs0s.symm
    rw [hrv0_w] at hwr hwmx hwnext
    rw [hlb_w, hloff_w, hcv_w] at hw_sym_lt hw_len_at hw_huff_eq hw_drop_cases
    rw [htc_w, hlb_w, hloff_w, hcv_w] at hw_c0 hcomp_l7
    rw [htc_w] at hw_c1 hw_c2
    rw [hhere_w, hcnt_w] at heff_l7
    rw [hcnt_w, hlb_w, hloff_w, hcv_w] at hcnt_l7
    rw [hhere_w] at hhere_l7
    rw [htc_w, hcv_w, hlb_w, hloff_w, htpb_w, htpo_w, hbpb_w, hbpo_w, hwb_w, hwoff_w, hrv0_w]
    clear htc_w hcv_w hlb_w hloff_w htpb_w htpo_w hbpb_w hbpo_w hwb_w hwoff_w hrv0_w hhere_w hcnt_w
    have htb_toff : w.tb = ctx.tb ∧ w.toff = ctx.toff := by
      dsimp only [rv_s2] at hwnext; injection hwnext with h1 h2; exact ⟨h1.symm, h2.symm⟩
    have hr_eq : w.root = root := by
      dsimp only [rv_s2] at hwr; injection hwr with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show root < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show w.root < 2 ^ 32 by omega)] at htn; exact htn.symm
    have hmx_eq' : w.maxV = mx := by
      dsimp only [rv_s2] at hwmx; injection hwmx with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show w.maxV < 2 ^ 32 by omega)] at htn; exact htn.symm
    rcases htb_toff with ⟨hwtb, hwtoff⟩
    rw [hf_m] at hw_sym_lt hw_len_at hw_huff_eq hcnt_l7
    rw [hmx_eq'] at hw_dc_le
    rw [hr_eq] at hw_2r_used
    rw [hr_eq, hmx_eq', hf_m] at hw_c0
    rw [hr_eq, hf_m] at hw_drop_cases
    rw [hwtb, hwtoff] at heff_l7 ⊢
    rw [hf_m, hr_eq, hwtb, hwtoff] at hcomp_l7
    clear hwtb hwtoff hr_eq hmx_eq'
    have hw_used_cap : w.used ≤ ctx.cap := by
      have hle := ctx.htc_le; have hmin := ctx.hcap_min
      rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with
        h0 | h1 | h2
      · have := (hw_c0 h0).1; rw [h0] at hmin; simp only [inflateTableMinCap] at hmin; omega
      · have := hw_c1 h1; rw [h1] at hmin; simp only [inflateTableMinCap] at hmin; omega
      · have := hw_c2 h2; rw [h2] at hmin; simp only [inflateTableMinCap] at hmin; omega
    have hw_used_1332 : w.used ≤ 1332 := by
      have hle := ctx.htc_le
      rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with
        h0 | h1 | h2
      · have := (hw_c0 h0).1; omega
      · exact hw_c1 h1
      · have := hw_c2 h2; omega
    have hw_len_b : 1 ≤ w.len ∧ w.len ≤ 15 := by
      rw [hw_len_at]; exact lenAt_bounds (f := ctx.f) (n := ctx.codesVal.toNat) hw_sym_lt
    have hw_drop_cases' : w.drop = 0 ∨ w.drop = root := by
      rcases hw_drop_cases with h | h; exact Or.inl h.1; exact Or.inr h.1
    have hw_ld_pos : 1 ≤ w.len - w.drop := by
      rcases hw_drop_cases with h | h <;> omega
    have hw_huff_lt : w.huff < 2 ^ w.len := by rw [hw_huff_eq]; exact rev_lt _ _
    have hw_huff_16 : w.huff < 2 ^ 16 := Nat.lt_of_lt_of_le hw_huff_lt (Nat.pow_le_pow_right (by omega) (by omega))
    have heff_m1 : fr.eff m1 := by
      have ht := (heff_s2.trans heff_l7).mono
        (mr2 := ctx.mutRanges) (mb2 := fr.stkSet) (a2 := fun _ => False)
        (fun b i hi => by
          rcases inMutRanges_append.mp hi with h | ⟨r, hr, rfl, h1, h2⟩
          · exact h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
            dsimp only at h1 h2 ⊢
            exact (mem_mutRanges_tb (tpb := ctx.tpb) (bpb := ctx.bpb) (tb := ctx.tb) (wb := ctx.wb)
              (tpo := ctx.tpo) (bpo := ctx.bpo) (toff := ctx.toff) (woff := ctx.woff) (cap := ctx.cap)
              (Nat.le_refl _) (by omega)).2 i h1 h2)
        (fun b hb => by
          rcases touchesBlock_append.mp hb with h | ⟨r, hr, hrb⟩
          · exact h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
            dsimp only at hrb; rw [← hrb]
            exact (mem_mutRanges_tb (tpb := ctx.tpb) (bpb := ctx.bpb) (tb := ctx.tb) (wb := ctx.wb)
              (tpo := ctx.tpo) (bpo := ctx.bpo) (toff := ctx.toff) (woff := ctx.woff) (cap := ctx.cap)
              (Nat.le_refl _) (Nat.le_add_right _ _)).1)
        (fun b hb => by
          rcases hb with h | (rfl | rfl) | ⟨_, hf⟩
          · exact h
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact False.elim hf)
        (fun _ h => by rcases h with ⟨hf, _⟩ | hf <;> exact False.elim hf)
      simpa only [false_and, false_or] using ht
    -- Preserve `work`, `*table`, `*bits` into `m1` via `heff_l7`
    have hwork_m1 : ∀ i < Tc ctx.f ctx.codesVal.toNat 15,
        let wv := (wsAux ctx.f ctx.codesVal.toNat 15).getD i 0
        readU16At prog.tags m1 ctx.wb ctx.woff i wv ∧ wv < ctx.codesVal.toNat ∧
        ctx.f wv = lenAt ctx.f ctx.codesVal.toNat i := by
      intro i hi
      obtain ⟨hrd, hlt, hfw⟩ := hwork_s2 i hi
      refine ⟨?_, hlt, hfw⟩
      unfold readU16At at hrd ⊢
      rcases (fr.arraySlice_wb heff_s2).blkProps with ⟨wbk, hwbk, _, hwin, _⟩
      have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
      rw [hsz2, Nat.mul_comm] at hwin
      have hwinB := inBounds_iff.mp hwin
      have hszlt := wbk.sizeLt; rw [ptrDiffLimit_val] at hszlt
      have ho : (Int64.ofInt (ctx.woff.toInt + 2 * (i : Int))).toInt = ctx.woff.toInt + 2 * (i : Int) :=
        int64_ofInt_toInt (by omega) (by omega)
      have hnm : ¬ (ctx.wb = fr.hereBid ∨ ctx.wb = fr.countBid) := fun h =>
        fr.not_stk_of_init_some ctx.hwb_blk (by rcases h with h | h <;> simp [TableFrame.stkSet, h])
      have hdisj : ∀ j, (Int64.ofInt (ctx.woff.toInt + 2 * (i : Int))).toInt.toNat ≤ j →
          j < (Int64.ofInt (ctx.woff.toInt + 2 * (i : Int))).toInt.toNat + sizeofTy prog.tags (.int .u16) →
          ¬ InMutRanges [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)] ctx.wb j := by
        intro j hj1 hj2 ⟨r, hr, hrb, hlo, hhi⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only at hrb hlo hhi
        rw [hsz2] at hj2
        rcases ctx.hdisj_tb_wb with hne | h1 | h2
        · exact hne hrb
        · have := (inBounds_iff.mp ctx.htb_inB).1; omega
        · have := (inBounds_iff.mp ctx.htb_inB).1; omega
      rw [readVal_eq_of_localEffect_disj heff_l7 hwbk hnm (by omega) (by rw [hsz2]; omega) hdisj]
      exact hrd
    have htp_m1 : Sem.readVal prog.tags m1 ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) := by
      rcases (fr.typedCell_tpb heff_s2) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
      injection hpt with h1 h2; subst h1 h2
      have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
      rw [hsz8] at htpin; have htpinB := inBounds_iff.mp htpin
      have hnm : ¬ (ctx.tpb = fr.hereBid ∨ ctx.tpb = fr.countBid) := fun h =>
        fr.not_stk_of_init_some ctx.htpb_blk (by rcases h with h | h <;> simp [TableFrame.stkSet, h])
      have hdisj : ∀ j, ctx.tpo.toInt.toNat ≤ j → j < ctx.tpo.toInt.toNat + sizeofTy prog.tags huffCodeCTy.ptr →
          ¬ InMutRanges [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)] ctx.tpb j := by
        intro j hj1 hj2 ⟨r, hr, hrb, hlo, hhi⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only at hrb hlo hhi
        rw [hsz8] at hj2
        rcases ctx.hdisj_tp_tb with hne | h1 | h2
        · exact hne hrb.symm
        · have := (inBounds_iff.mp ctx.htb_inB).1; omega
        · have := (inBounds_iff.mp ctx.htb_inB).1; omega
      rw [readVal_eq_of_localEffect_disj heff_l7 htpbk hnm htpinB.1 (by rw [hsz8]; exact htpinB.2) hdisj]
      exact htp_s2
    have hbp_m1 : Sem.readVal prog.tags m1 ctx.bpb ctx.bpo (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 ctx.root0)) := by
      rcases (fr.typedCell_bpb heff_s2) with ⟨_, _, bpbk, hpt, hbpbk, _, hbpin, _⟩
      injection hpt with h1 h2; subst h1 h2
      have hsz4 : sizeofTy prog.tags (.int .u32) = 4 := by rw [sizeofTy_int]; rfl
      rw [hsz4] at hbpin; have hbpinB := inBounds_iff.mp hbpin
      have hnm : ¬ (ctx.bpb = fr.hereBid ∨ ctx.bpb = fr.countBid) := fun h =>
        fr.not_stk_of_init_some ctx.hbpb_blk (by rcases h with h | h <;> simp [TableFrame.stkSet, h])
      have hdisj : ∀ j, ctx.bpo.toInt.toNat ≤ j → j < ctx.bpo.toInt.toNat + sizeofTy prog.tags (.int .u32) →
          ¬ InMutRanges [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)] ctx.bpb j := by
        intro j hj1 hj2 ⟨r, hr, hrb, hlo, hhi⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only at hrb hlo hhi
        rw [hsz4] at hj2
        rcases ctx.hdisj_bp_tb with hne | h1 | h2
        · exact hne hrb.symm
        · have := (inBounds_iff.mp ctx.htb_inB).1; omega
        · have := (inBounds_iff.mp ctx.htb_inB).1; omega
      rw [readVal_eq_of_localEffect_disj heff_l7 hbpbk hnm hbpinB.1 (by rw [hsz4]; exact hbpinB.2) hdisj]
      exact hbp_s2
    let rv_cur : TableRegVals :=
      { rv_s2 with
        v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits w.sym),
        v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits w.len),
        v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits w.minV),
        v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits w.curr),
        v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits w.drop),
        v_left := w.leftV,
        v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits w.used),
        v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits w.huff),
        v_incr := w.incrV,
        v_fill := w.fillV,
        v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits w.low),
        v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * w.nextOff)) }
    have hhere_ne_tb : fr.hereBid ≠ ctx.tb := fun h => fr.not_stk_of_init_some ctx.htb_blk (h ▸ Or.inl rfl)
    have hhere_ne_wb : fr.hereBid ≠ ctx.wb := fun h => fr.not_stk_of_init_some ctx.hwb_blk (h ▸ Or.inl rfl)
    have hhere_ne_tp : fr.hereBid ≠ ctx.tpb := fun h => fr.not_stk_of_init_some ctx.htpb_blk (h ▸ Or.inl rfl)
    have hhere_ne_bp : fr.hereBid ≠ ctx.bpb := fun h => fr.not_stk_of_init_some ctx.hbpb_blk (h ▸ Or.inl rfl)
    have hcnt_ne_tb : fr.countBid ≠ ctx.tb := fun h => fr.not_stk_of_init_some ctx.htb_blk (h ▸ Or.inr (Or.inl rfl))
    have hcnt_ne_wb : fr.countBid ≠ ctx.wb := fun h => fr.not_stk_of_init_some ctx.hwb_blk (h ▸ Or.inr (Or.inl rfl))
    have hcnt_ne_tp : fr.countBid ≠ ctx.tpb := fun h => fr.not_stk_of_init_some ctx.htpb_blk (h ▸ Or.inr (Or.inl rfl))
    have hcnt_ne_bp : fr.countBid ≠ ctx.bpb := fun h => fr.not_stk_of_init_some ctx.hbpb_blk (h ▸ Or.inr (Or.inl rfl))
    have hst : Stage3StepProps ctx fr mn mx root matchV baseV extraV m m1 n w :=
      ⟨hmn1, hmn_r, hr_mx, hmx15, hr_r0, hr_clamp, hc0_s2, hc1_s2, hc2_s2, hT_pos, hmx_eq, hfits, hcase, hcodesB, hT_le, hpow_r_le, hpow_r_pos, hmatch_lt, hf_m, hwr15, hwmx15, hw_sym_lt, hn_eq, hw_len_at, hw_huff_eq, hw_curr1, hw_dc_le, hw_len_le, hw_no_used, hw_2r_used, hw_c0, hw_c1, hw_c2, hw_drop_cases, heff_l7, hcnt_l7, hhere_l7, hcomp_l7, hw_used_cap, hw_used_1332, hw_len_b, hw_drop_cases', hw_ld_pos, hw_huff_lt, hw_huff_16, heff_m1, hwork_m1, htp_m1, hbp_m1, hhere_ne_tb, hhere_ne_wb, hhere_ne_tp, hhere_ne_bp, hcnt_ne_tb, hcnt_ne_wb, hcnt_ne_tp, hcnt_ne_bp⟩
    unfold vcStmtGen
    change vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32)
      (mkKBlk7 userExt ctx fr k m rv_s2 n)
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_cur,
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m1, os⟩
      (loop7BodyList prog)
    exact stage3_here_branches userExt ctx fr k hk_ret mn mx root matchV leftVal baseV extraV m m1 n w hst

end Zlib.Proof.InftreesStage3
