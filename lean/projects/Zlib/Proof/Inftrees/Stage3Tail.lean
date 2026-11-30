import Zlib.Proof.Inftrees.Stage3Len

/-!
# `inflate_table` Stage 3 Loop 7 Statements 2–10 (`Zlib.Proof.InftreesStage3Tail`)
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
/-- Statements `[9..11]` of Loop 7 (`sym++`, `--count[len] == 0`, subtable check). -/
theorem stage3_after_huff_upd {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    (hst : Stage3StepProps ctx fr mn mx root matchV baseV extraV m m1 n w)
    {hv : FieldVals} {m_h m_l8 : Mem}
    (hmut_h : MemMutRange m1 m_h fr.hereBid 0 4)
    (heff_mh : fr.eff m_h)
    (hmut_l8 : MemMutRange m_h m_l8 ctx.tb
      (ctx.toff.toInt.toNat + 4 * w.nextOff) (ctx.toff.toInt.toNat + 4 * (w.nextOff + 2 ^ w.curr)))
    (heff_l8 : fr.eff m_l8)
    (heff_l7_8 : LocalEffect m m_l8 os os
      [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)]
      (fun b => b = fr.hereBid ∨ b = fr.countBid) (fun _ => False) (fun _ => False))
    (hh_l8 : StructAt prog.tags m_l8 fr.hereBid 0 codeCTySchema true hv)
    (hcnt_l8 : ∀ l, 1 ≤ l → l ≤ 15 → readU16At prog.tags m_l8 fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat w.sym l))
    (htp_l8 : Sem.readVal prog.tags m_l8 ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (hbp_l8 : Sem.readVal prog.tags m_l8 ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0)))
    (hcomp_l8 : Complete ctx.f ctx.codesVal.toNat →
      (∀ idx < 2 ^ root,
        (rev root idx * 2 ^ (15 - root) < canK ctx.f ctx.codesVal.toNat (w.sym + 1) ∨ (w.drop = root ∧ idx = w.low)) →
        SlotValid prog.tags m_l8 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx) ∧
      (∀ idx, 2 ^ root ≤ idx → idx < w.nextOff →
        SlotValid prog.tags m_l8 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx) ∧
      (w.drop = root → ∀ offset < 2 ^ w.curr,
        (pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ w.curr + rev w.curr offset) *
          2 ^ (15 - (root + w.curr)) < canK ctx.f ctx.codesVal.toNat (w.sym + 1) →
        SlotValid prog.tags m_l8 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) (w.nextOff + offset)))
    (hslot0_incomp : ¬ Complete ctx.f ctx.codesVal.toNat →
      SlotValid prog.tags m_l8 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) 0)
    (hhuffNext_lt : (if incrLoop w.huff (w.len - 1) ≠ 0 then
        (w.huff &&& (incrLoop w.huff (w.len - 1) - 1)) + incrLoop w.huff (w.len - 1) else 0) < 2 ^ 16)
    (hhuffNext_step : w.sym + 1 < Tc ctx.f ctx.codesVal.toNat 15 →
      (if incrLoop w.huff (w.len - 1) ≠ 0 then
        (w.huff &&& (incrLoop w.huff (w.len - 1) - 1)) + incrLoop w.huff (w.len - 1) else 0) =
      rev (lenAt ctx.f ctx.codesVal.toNat (w.sym + 1)) (Math.Inftrees.val ctx.f ctx.codesVal.toNat (w.sym + 1))) :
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
    let rv_l8 : TableRegVals :=
      { rv_cur with
        v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ w.curr)),
        v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ (w.len - w.drop))),
        v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ w.curr)) }
    let rv_l9 : TableRegVals :=
      { rv_l8 with
        v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ (w.len - 1))) }
    let incr' := incrLoop w.huff (w.len - 1)
    let huffNext : Nat := if incr' ≠ 0 then (w.huff &&& (incr' - 1)) + incr' else 0
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32)
      (mkKBlk7 userExt ctx fr k m rv_s2 n)
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { rv_l9 with
          v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits incr'),
          v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext) },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m_l8, os⟩
      ((loop7BodyList prog).drop 9) := by
  intro rv_s2 rv_cur rv_l8 rv_l9 incr' huffNext
  rcases id hst with ⟨_hmn1, _hmn_r, _hr_mx, hmx15, hr_r0, _hr_clamp, _hc0_s2, _hc1_s2,
    _hc2_s2, hT_pos, hmx_eq, hfits, hcase, _hcodesB, _hT_le, _hpow_r_le,
    _hpow_r_pos, _hmatch_lt, _hf_m, _hwr15, _hwmx15, hw_sym_lt, _hn_eq, hw_len_at,
    hw_huff_eq, _hw_curr1, _hw_dc_le, _hw_len_le, _hw_no_used, hw_2r_used, hw_c0, hw_c1,
    hw_c2, hw_drop_cases, _heff_l7, _hcnt_l7, _hhere_l7, _hcomp_l7, hw_used_cap, _hw_used_1332,
    hw_len_b, _hw_drop_cases', _hw_ld_pos, _hw_huff_lt, _hw_huff_16, _heff_m1, hwork_m1, _htp_m1,
    _hbp_m1, _hhere_ne_tb, hhere_ne_wb, _hhere_ne_tp, _hhere_ne_bp, hcnt_ne_tb, hcnt_ne_wb, hcnt_ne_tp,
    hcnt_ne_bp⟩
  have _hpow_c_le : 2 ^ w.curr ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
  have _hpow_c_pos : 1 ≤ 2 ^ w.curr := Nat.two_pow_pos w.curr
  have _hincr'_le : incr' ≤ 2 ^ (w.len - 1) := incrLoop_le (w.len - 1) w.huff
  have _hincr'_14 : incr' ≤ 2 ^ 14 := Nat.le_trans _hincr'_le (Nat.pow_le_pow_right (by omega) (by omega))
  have _hhuffNext_lt' : huffNext < 2 ^ 16 := hhuffNext_lt
  let rv_h : TableRegVals :=
    { rv_l9 with
      v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits incr'),
      v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext) }
  -- Analyze `rem ctx.f ctx.codesVal.toNat w.sym w.len`
  let remV := rem ctx.f ctx.codesVal.toNat w.sym w.len
  have hblk_sym := (lenAt_eq_iff (f := ctx.f) (n := ctx.codesVal.toNat) hw_len_b.1 hw_len_b.2 hw_sym_lt).mp hw_len_at.symm
  have hrem_eq : remV = Tc ctx.f ctx.codesVal.toNat w.len - w.sym := by
    dsimp only [remV]; unfold rem; dsimp only
    by_cases hle : w.sym ≤ Tc ctx.f ctx.codesVal.toNat (w.len - 1)
    · have heq : w.sym = Tc ctx.f ctx.codesVal.toNat (w.len - 1) := by omega
      rw [ite_eq_left hle, heq, Tc_succ' hw_len_b.1]
    · rw [ite_eq_right hle, ite_eq_left hblk_sym.2]
  have hrem_pos : 1 ≤ remV := by omega
  have hrem_le : remV ≤ 286 := by
    have := Tc_le (f := ctx.f) w.len ctx.codesVal.toNat; omega
  have hcnt_sl8 := fr.arraySlice_count heff_l8
  have hcnt_blk8 : ∃ blk, m_l8.blocks fr.countBid = some blk := by
    rcases hcnt_sl8.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have hadd_c := evalPtrAdd_u16 (cfg := zlibPointerConfig) hcnt_sl8 (show w.len ≤ 16 by omega)
  have hrd_c : Sem.readVal prog.tags m_l8 fr.countBid
      (Int64.ofInt ((0 : Int64).toInt + 2 * (w.len : Int))) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 remV)) := hcnt_l8 w.len hw_len_b.1 hw_len_b.2
  obtain ⟨m_c, hwr_c, _, hmut_c, hrd_c', hpres_c⟩ :=
    arraySlice_write_u16 hcnt_sl8 (show w.len < 16 by omega) (BitVec.ofNat 16 (remV - 1))
  have hwr_c_i32 : Sem.writeVal m_l8 fr.countBid
      (Int64.ofInt ((0 : Int64).toInt + 2 * (w.len : Int))) (.int .u16)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits ((remV - 1 : Nat) : Int))) = some m_c := by
    rw [writeVal_u16_of_i32, bv16_ofInt_i32_bits_toInt (by omega)]; exact hwr_c
  have heff_mc : fr.eff m_c :=
    heff_l8.step_memMutRange_gen hmut_c (by rcases hcnt_blk8 with ⟨bk, hb⟩; simp [hb])
      (Or.inl (Or.inr (Or.inl rfl)))
  have heff_l7_c : LocalEffect m m_c os os
      [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)]
      (fun b => b = fr.hereBid ∨ b = fr.countBid) (fun _ => False) (fun _ => False) :=
    heff_l7_8.step_memMutRange_gen hmut_c (by rcases hcnt_blk8 with ⟨bk, hb⟩; simp [hb])
      (Or.inl (Or.inr rfl))
  have hcnt_mc : ∀ l, 1 ≤ l → l ≤ 15 →
      readU16At prog.tags m_c fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat (w.sym + 1) l) := by
    intro l hl1 hl15
    rw [rem_succ hl1 (by unfold MAXBITS; exact hl15) hw_sym_lt, ← hw_len_at]
    by_cases hll : w.len = l
    · subst hll; rw [ite_eq_left rfl]; exact hrd_c'
    · rw [ite_eq_right hll, Nat.sub_zero]
      unfold readU16At
      rw [hpres_c l (by omega) (fun h => hll h.symm)]
      exact hcnt_l8 l hl1 hl15
  have hh_mc : StructAt prog.tags m_c fr.hereBid 0 codeCTySchema true hv :=
    hh_l8.of_blocks_eq (hmut_c.2.1 fr.hereBid fr.hhere_ne_count)
  have htp_mc : Sem.readVal prog.tags m_c ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) :=
    (readVal_tpb_of_memMut_ne hmut_c hcnt_ne_tp.symm).trans htp_l8
  have hbp_mc : Sem.readVal prog.tags m_c ctx.bpb ctx.bpo (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ctx.root0)) :=
    (readVal_bpb_of_memMut_ne hmut_c hcnt_ne_bp.symm).trans hbp_l8
  have hslot_mc : ∀ {idx r' u' isD},
      SlotValid prog.tags m_l8 ctx.tb ctx.toff r' u' isD idx →
      SlotValid prog.tags m_c ctx.tb ctx.toff r' u' isD idx := fun hs =>
    hs.of_memMut_ne hmut_c hcnt_ne_tb.symm
  -- Continuation after `[10]` (`[11] if (len > root && (huff & mask) != low) { ... }`)
  have after_len_upd := stage3_after_len_upd userExt ctx fr k hk_ret mn mx root matchV leftVal baseV extraV
    m m1 n w hst hcomp_l8 hhuffNext_lt hhuffNext_step heff_mc heff_l7_c hcnt_mc hh_mc htp_mc hbp_mc hslot_mc
  -- [9] `sym++;`
  let rest11 := (loop7BodyList prog).drop 11
  have hdrop9_split : (loop7BodyList prog).drop 9 =
      ((loop7BodyList prog).drop 9).take 2 ++ rest11 := rfl
  rw [hdrop9_split]
  dsimp only [append_eq, loop7BodyList_eq, rawLoop7Stmts, rawInflateTableStmts, inftreesTU_fn_inflate_table,
    inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux, List.append, List.contains,
    List.elem, List.any, List.drop, List.take]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_incDec_mk, vcExprR_incDec_var_mk]
  simp only [vcIncDecVarCont_some, rv_l9, rv_l8, rv_cur,
    RegEnv.lookup, mkTableRegs_set_sym, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, CTy.isConst,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and]
  rw [vcBinary_u32_add_i32_one (a := w.sym) (by omega)]
  simp only [vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq, true_and]
  vc_bind
  -- [10] `if (.-(count[len]) == 0) { if (len == max) break; len = lens[work[sym]]; }`
  rw [vcStmtListGen_cons_of_ne_nil (drop_loop7_ne_nil prog (by omega)), vcStmtGen_ifStmt_none_mk]
  rw [vcExprR_binary_mk, vcExprR_incDec_paren_mk, vcExprL_paren_mk, vcExprL_index_mk]
  simp only [vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some, vcVarCont_none,
    RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay,
    List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
    vcReadHeapPlace, valAsInt_u32_bits w.len (by omega), hadd_c,
    vcIncDecPlaceFinish, hcnt_blk8, hrd_c,
    vcBinary_u16_add_neg_one hrem_pos (by omega), hwr_c_i32,
    Sem.ofIntCast, vcBinary_i32_u16_eq_zero (n := remV - 1) (by omega)]
  vc_split
  · -- `count[len]` hit `0`!
    intro hrem_z
    have hsym1_Tc : w.sym + 1 = Tc ctx.f ctx.codesVal.toNat w.len := by omega
    unfold vcStmtGen
    -- `if (len == max) break;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    simp only [vcExprR_binary_mk, vcExprR_var_mk, vcVarCont_some, rv_s2,
      RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay,
      List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
      vcBinary_u32_eq_u32 (show w.len < 2 ^ 32 by omega) (show mx < 2 ^ 32 by omega)]
    vc_split
    · -- `len == max`: `break;` -> exit Loop 7 and run `stage3_post_loop7`!
      intro hlen_mx_eq
      rw [vcStmtGen_breakStmt_mk]; dsimp only [mkKBlk7, mkKLoop7]
      rw [exitBlock_table_noop _ _ _ rfl rfl rfl, exitBlock_table_24_3 _ rfl]
      have hTc_mx : Tc ctx.f ctx.codesVal.toNat mx = Tc ctx.f ctx.codesVal.toNat 15 := by
        have hlast := (lenAt_eq_iff (f := ctx.f) (n := ctx.codesVal.toNat) (l := mx)
          (by omega) hmx15 (show Tc ctx.f ctx.codesVal.toNat 15 - 1 < Tc ctx.f ctx.codesVal.toNat 15 by omega)).mp
          (by change mxl ctx.f ctx.codesVal.toNat = mx; exact hmx_eq.symm)
        have hm := Tc_mono (f := ctx.f) (n := ctx.codesVal.toNat) hmx15
        omega
      have hsym1_T : w.sym + 1 = Tc ctx.f ctx.codesVal.toNat 15 := by
        rw [hsym1_Tc, hlen_mx_eq, hTc_mx]
      apply stage3_post_loop7 userExt ctx fr k hk_ret
        rfl rfl rfl rfl rfl rfl heff_mc (by omega) hr_r0 (by omega)
        hw_2r_used hw_used_cap (fun h0 => (hw_c0 h0).1) hw_c1 hw_c2 (by omega)
        ⟨hv, hh_mc⟩ htp_mc
      · -- `huffNext = 0`: complete table, every slot `< w.used` is `SlotValid`!
        intro hh0
        have hcomp : Complete ctx.f ctx.codesVal.toNat := by
          by_contra hnc
          have hmx1 : mx = 1 := by rcases hcase with hc | ⟨_, h1⟩; exact False.elim (hnc hc); exact h1
          obtain ⟨hT1, _, _, hlen0, hval0⟩ := single_code_of_incomplete hfits hnc hT_pos (hmx_eq.symm.trans hmx1)
          change Tc ctx.f ctx.codesVal.toNat 15 = 1 at hT1
          have hsym0 : w.sym = 0 := by omega
          have hlen1 : w.len = 1 := by rw [hw_len_at, hsym0]; exact hlen0
          have hh_cur0 : w.huff = 0 := by rw [hw_huff_eq, hsym0, hlen1, hval0]; rfl
          have hinc1 : incr' = 1 := by dsimp only [incr']; rw [hh_cur0, hlen1]; decide
          have hhn1 : huffNext = 1 := by dsimp only [huffNext]; rw [hinc1, hh_cur0]; decide
          omega
        obtain ⟨hcr, hcp, hcs⟩ := hcomp_l8 hcomp
        have hK_end : canK ctx.f ctx.codesVal.toNat (w.sym + 1) = 2 ^ 15 := by
          rw [hsym1_T]; exact canK_end
        intro idx hidx_lt
        by_cases hlt_r : idx < 2 ^ root
        · apply hslot_mc (hcr idx hlt_r (Or.inl _))
          rw [hK_end]
          have hrv := rev_lt root idx
          have hpow : 2 ^ 15 = 2 ^ root * 2 ^ (15 - root) := by rw [← Nat.pow_add]; congr 1; omega
          rw [hpow]; exact Nat.mul_lt_mul_of_pos_right hrv (Nat.two_pow_pos _)
        · by_cases hlt_no : idx < w.nextOff
          · exact hslot_mc (hcp idx (by omega) hlt_no)
          · rcases hw_drop_cases with ⟨_, hno0, hcr_eq, _, _, hu_eq⟩ | ⟨hdr, _, hlen_gt, _, _, _, _, _, _, _⟩
            · omega
            · let offset := idx - w.nextOff
              have hidx_eq : w.nextOff + offset = idx := by dsimp only [offset]; omega
              rw [← hidx_eq]
              apply hslot_mc (hcs hdr offset (by omega) _)
              rw [hK_end]
              have hpl := pre_lt hfits (R := root) hw_sym_lt (by rw [← hw_len_at]; omega)
              have hrl := rev_lt w.curr offset
              have h1 : pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ w.curr + rev w.curr offset <
                  2 ^ root * 2 ^ w.curr := by
                have hle : (pre ctx.f ctx.codesVal.toNat root w.sym + 1) * 2 ^ w.curr ≤ 2 ^ root * 2 ^ w.curr :=
                  Nat.mul_le_mul_right _ hpl
                rw [Nat.add_mul, Nat.one_mul] at hle; omega
              have hpow : 2 ^ 15 = 2 ^ root * 2 ^ w.curr * 2 ^ (15 - (root + w.curr)) := by
                rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
              rw [hpow]; exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
      · -- `huffNext ≠ 0`: single-code incomplete case!
        intro hh_nz
        have hnc : ¬ Complete ctx.f ctx.codesVal.toNat := by
          intro hcomp
          have h0 : incr' = 0 := by
            dsimp only [incr']; rw [hw_huff_eq, hw_len_at]
            exact huff_last hcomp hsym1_T.symm
          have : huffNext = 0 := by dsimp only [huffNext]; simp [h0]
          exact hh_nz this
        have hmx1 : mx = 1 := by rcases hcase with hc | ⟨_, h1⟩; exact False.elim (hnc hc); exact h1
        obtain ⟨hT1, _, _, hlen0, hval0⟩ := single_code_of_incomplete hfits hnc hT_pos (hmx_eq.symm.trans hmx1)
        change Tc ctx.f ctx.codesVal.toNat 15 = 1 at hT1
        have hsym0 : w.sym = 0 := by omega
        have hlen1 : w.len = 1 := by rw [hw_len_at, hsym0]; exact hlen0
        have hr1 : root = 1 := by omega
        have hd0 : w.drop = 0 := by rcases hw_drop_cases with h | h; exact h.1; omega
        have hno0 : w.nextOff = 0 := by rcases hw_drop_cases with h | h; exact h.2.1; omega
        have hu2 : w.used = 2 := by rcases hw_drop_cases with h | h; rw [h.2.2.2.2.2, hr1]; omega
        have hh_cur0 : w.huff = 0 := by rw [hw_huff_eq, hsym0, hlen1, hval0]; rfl
        have hinc1 : incr' = 1 := by dsimp only [incr']; rw [hh_cur0, hlen1]; decide
        have hhn1 : huffNext = 1 := by dsimp only [huffNext]; rw [hinc1, hh_cur0]; decide
        exact ⟨hhn1, hno0, hu2, hr1, hlen1, hd0, hslot_mc (hslot0_incomp hnc)⟩
    · -- `len != max`: advance `len = lens[work[sym]]`!
      intro hlen_ne_mx
      have hlen_lt_mx : w.len < mx := by
        have : w.len ≤ mx := by rw [hw_len_at, hmx_eq]; exact lenAt_le_mxl hw_sym_lt
        omega
      have hsym1_lt : w.sym + 1 < Tc ctx.f ctx.codesVal.toNat 15 := by
        have hlast := (lenAt_eq_iff (f := ctx.f) (n := ctx.codesVal.toNat) (l := mx)
          (by omega) hmx15 (show Tc ctx.f ctx.codesVal.toNat 15 - 1 < Tc ctx.f ctx.codesVal.toNat 15 by omega)).mp
          (by change mxl ctx.f ctx.codesVal.toNat = mx; exact hmx_eq.symm)
        have hm := Tc_mono (f := ctx.f) (n := ctx.codesVal.toNat) (show w.len ≤ mx - 1 by omega)
        omega
      obtain ⟨hrd_w1, hw1_lt, hfw1⟩ := hwork_m1 (w.sym + 1) hsym1_lt
      let w1 := (wsAux ctx.f ctx.codesVal.toNat 15).getD (w.sym + 1) 0
      let lenNext := lenAt ctx.f ctx.codesVal.toNat (w.sym + 1)
      have hlenNext_b : 1 ≤ lenNext ∧ lenNext ≤ 15 := by
        dsimp only [lenNext]; exact lenAt_bounds (f := ctx.f) (n := ctx.codesVal.toNat) hsym1_lt
      have hwb_slc := fr.arraySlice_wb heff_mc
      have hlb_slc := fr.arraySlice_lb heff_mc
      have hwb_blkc : ∃ blk, m_c.blocks ctx.wb = some blk := by rcases hwb_slc.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
      have hlb_blkc : ∃ blk, m_c.blocks ctx.lb = some blk := by rcases hlb_slc.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
      have hadd_w1 := evalPtrAdd_u16 (cfg := zlibPointerConfig) hwb_slc (show w.sym + 1 ≤ 288 by omega)
      have hadd_l1 := evalPtrAdd_u16 (cfg := zlibPointerConfig) hlb_slc (show w1 ≤ ctx.codesVal.toNat by omega)
      have hrd_w1_c : Sem.readVal prog.tags m_c ctx.wb
          (Int64.ofInt (ctx.woff.toInt + 2 * ((w.sym + 1 : Nat) : Int))) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 w1)) := by
        rw [readVal_eq_of_blocks_eq prog.tags (hmut_c.2.1 ctx.wb hcnt_ne_wb.symm)]
        rcases (fr.arraySlice_wb heff_mh).blkProps with ⟨wbk, hwbk, _, hwin, _⟩
        have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
        rw [hsz2, Nat.mul_comm] at hwin; have hwinB := inBounds_iff.mp hwin
        have hszlt := wbk.sizeLt; rw [ptrDiffLimit_val] at hszlt
        have ho : (Int64.ofInt (ctx.woff.toInt + 2 * ((w.sym + 1 : Nat) : Int))).toInt =
            ctx.woff.toInt + 2 * ((w.sym + 1 : Nat) : Int) := int64_ofInt_toInt (by omega) (by omega)
        have htb0 : 0 ≤ ctx.toff.toInt := (inBounds_iff.mp ctx.htb_inB).1
        have hdisj_wb_tb : DisjointByteRanges ctx.wb ctx.woff (2 * 288) ctx.tb ctx.toff (4 * ctx.cap) := by
          rcases ctx.hdisj_tb_wb with hne | h1 | h2
          · exact Or.inl hne.symm
          · exact Or.inr (Or.inr h1)
          · exact Or.inr (Or.inl h2)
        rw [readVal_eq_of_memMutRange_disj_bytes hmut_l8 hwbk hdisj_wb_tb hwinB.1 htb0
          (by omega) (by omega) (by omega) (by omega) (by rw [hsz2]; omega) hwinB.2,
          readVal_eq_of_blocks_eq prog.tags (hmut_h.2.1 ctx.wb hhere_ne_wb.symm)]
        exact hrd_w1
      have hrd_l1_c : Sem.readVal prog.tags m_c ctx.lb
          (Int64.ofInt (ctx.loff.toInt + 2 * (w1 : Int))) (.int .u16) =
          some (.int .u16 (BitVec.ofNat IntKind.u16.bits lenNext)) := by
        have := fr.read_lens heff_mc hw1_lt; rwa [hfw1, val_u16_ofNat_eq] at this
      rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
      simp only [vcExprR_index_mk, vcExprR_var_mk, vcVarCont_some,
        vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
        RegEnv.lookup, mkTableRegs_set_len, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
        List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
        vcReadHeapPlace, isNonAggRvalTy,
        valAsInt_u32_bits (w.sym + 1) (by omega), hadd_w1, hwb_blkc, hrd_w1_c,
        valAsInt_u16 w1 (by omega), hadd_l1, hlb_blkc, hrd_l1_c,
        Sem.assignOpToBin?, vcCast_int, vcPureCast_u32_of_u16 (n := lenNext) (by omega),
        valScalarTyped_int_eq]
      vc_bind
      rw [exitBlock_table_noop _ _ _ rfl rfl rfl]
      exact after_len_upd lenNext hsym1_lt rfl
  · -- `count[len] != 0`: `w.sym + 1 < Tc w.len ≤ T` and `lenAt (w.sym + 1) = w.len`
    intro hrem_nz
    have hsym1_Tc : w.sym + 1 < Tc ctx.f ctx.codesVal.toNat w.len := by omega
    have hsym1_lt : w.sym + 1 < Tc ctx.f ctx.codesVal.toNat 15 :=
      Nat.lt_of_lt_of_le hsym1_Tc (Tc_mono hw_len_b.2)
    have hlen1_eq : w.len = lenAt ctx.f ctx.codesVal.toNat (w.sym + 1) :=
      ((lenAt_eq_iff (f := ctx.f) (n := ctx.codesVal.toNat) hw_len_b.1 hw_len_b.2 hsym1_lt).mpr
        ⟨by omega, hsym1_Tc⟩).symm
    exact after_len_upd w.len hsym1_lt hlen1_eq


set_option maxHeartbeats 2400000 in
/-- Statements `[2..11]` of Loop 7 after `here.{op,bits,val}` have been populated. -/
theorem stage3_after_here {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    ∀ (op val : Nat) (m_h : Mem) (hv : FieldVals),
      MemMutRange m1 m_h fr.hereBid 0 4 →
      StructAt prog.tags m_h fr.hereBid 0 codeCTySchema true hv →
      hv "op" = some (.int .u8 (BitVec.ofNat 8 op)) →
      hv "bits" = some (.int .u8 (BitVec.ofNat 8 (w.len - w.drop))) →
      hv "val" = some (.int .u16 (BitVec.ofNat 16 val)) →
      op < 256 → val < 65536 →
      (∀ idx, (w.drop = 0 → idx < 2 ^ root) → (w.drop = root → 2 ^ root ≤ idx) →
        CodeSlotEntryValid (decide (idx < 2 ^ root)) (decide (ctx.typeCode.toNat = 2)) w.used root op (w.len - w.drop) val) →
      vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
        (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32)
        (mkKBlk7 userExt ctx fr k m rv_s2 n)
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_cur,
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m_h, os⟩
        ((loop7BodyList prog).drop 2) := by
  intro rv_s2 rv_cur
  rcases id hst with ⟨_hmn1, _hmn_r, _hr_mx, _hmx15, _hr_r0, _hr_clamp, _hc0_s2, _hc1_s2,
    _hc2_s2, hT_pos, hmx_eq, hfits, hcase, _hcodesB, _hT_le, _hpow_r_le,
    _hpow_r_pos, _hmatch_lt, _hf_m, _hwr15, _hwmx15, _hw_sym_lt, _hn_eq, hw_len_at,
    hw_huff_eq, _hw_curr1, _hw_dc_le, _hw_len_le, _hw_no_used, _hw_2r_used, _hw_c0, _hw_c1,
    _hw_c2, hw_drop_cases, heff_l7, hcnt_l7, hhere_l7, _hcomp_l7, _hw_used_cap, _hw_used_1332,
    hw_len_b, _hw_drop_cases', _hw_ld_pos, hw_huff_lt, hw_huff_16, heff_m1, _hwork_m1, htp_m1,
    hbp_m1, hhere_ne_tb, _hhere_ne_wb, hhere_ne_tp, hhere_ne_bp, hcnt_ne_tb, _hcnt_ne_wb, _hcnt_ne_tp,
    _hcnt_ne_bp⟩
  intro op val m_h hv hmut_h hh_m hop_v hbi_v hva_v hop_lt hva_lt hvalid_entry
  have hhere_blk_m1 : (m1.blocks fr.hereBid).isSome = true := by
    rcases hhere_l7 with ⟨_, hh0⟩; rcases hh0.cell with ⟨bk, hb, _⟩; simp [hb]
  have heff_mh : fr.eff m_h := heff_m1.step_memMutRange_gen hmut_h hhere_blk_m1 (Or.inl (Or.inl rfl))
  have heff_l7_h : LocalEffect m m_h os os
      [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)]
      (fun b => b = fr.hereBid ∨ b = fr.countBid) (fun _ => False) (fun _ => False) :=
    heff_l7.step_memMutRange_gen hmut_h hhere_blk_m1 (Or.inl (Or.inl rfl))
  have htp_mh : Sem.readVal prog.tags m_h ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) :=
    (readVal_tpb_of_memMut_ne hmut_h hhere_ne_tp.symm).trans htp_m1
  have hbp_mh : Sem.readVal prog.tags m_h ctx.bpb ctx.bpo (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 ctx.root0)) :=
    (readVal_bpb_of_memMut_ne hmut_h hhere_ne_bp.symm).trans hbp_m1
  have hcnt_mh : ∀ l, 1 ≤ l → l ≤ 15 →
      readU16At prog.tags m_h fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat w.sym l) := fun l h1 h15 => by
    unfold readU16At
    rw [readVal_eq_of_blocks_eq prog.tags (hmut_h.2.1 fr.countBid fr.hhere_ne_count.symm)]
    exact hcnt_l7 l h1 h15
  have hpow_c_le : 2 ^ w.curr ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_c_pos : 1 ≤ 2 ^ w.curr := Nat.two_pow_pos w.curr
  let rest6 := (loop7BodyList prog).drop 6
  let l8 := loop8Ann prog
  have hdrop2_split : (loop7BodyList prog).drop 2 =
      ((loop7BodyList prog).drop 2).take 3 ++ (l8 :: rest6) := rfl
  rw [hdrop2_split]
  dsimp only [append_eq, loop7BodyList_eq, rawLoop7Stmts, rawInflateTableStmts, inftreesTU_fn_inflate_table,
    inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux, List.append, List.contains,
    List.elem, List.any, List.drop, List.take]
  -- [2] `incr = 1U << (len - drop);`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_lit_mk, vcExprR_var_mk,
    vcVarCont_some, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some, rv_cur,
    RegEnv.lookup, mkTableRegs_set_incr, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    Sem.ofIntCast, Sem.assignOpToBin?,
    vcBinary_u32_sub_u32 (show w.drop ≤ w.len by rcases hw_drop_cases with h | h <;> omega) (by omega),
    vcBinary_u32_shl_one (k := w.len - w.drop) (by omega),
    vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
  vc_bind
  -- [3] `fill = 1U << curr;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_var_mk,
    vcVarCont_some, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
    RegEnv.lookup, mkTableRegs_set_fill, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    Sem.ofIntCast, Sem.assignOpToBin?,
    vcBinary_u32_shl_one (k := w.curr) (by omega),
    vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
  vc_bind
  -- [4] `min = fill;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [vcExprR_var_mk, vcVarCont_some, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
    RegEnv.lookup, mkTableRegs_set_min, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    Sem.assignOpToBin?, vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
  vc_bind
  -- [5] Loop 8 (`stage3_loop8`)
  rw [vcStmtListGen_cons_of_ne_nil (drop_loop7_ne_nil prog (by omega))]
  dsimp only [l8, rest6]
  let rv_l8 : TableRegVals :=
    { rv_cur with
      v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ w.curr)),
      v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ (w.len - w.drop))),
      v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ w.curr)) }
  apply stage3_loop8 userExt ctx fr _ (rv0 := rv_l8) rfl rfl rfl rfl rfl rfl heff_mh hh_m hop_v hbi_v hva_v
    (by omega) (by omega) (by rcases hw_drop_cases with h | h <;> omega) hw_huff_lt hw_len_b.2
    (by omega) (by omega) hop_lt (by omega) hva_lt htp_mh
  · intro m_l8 hmut_l8 hwr_l8 hpres_l8
    dsimp only
    have htb_blk_mh : (m_h.blocks ctx.tb).isSome = true := by
      rcases (fr.arraySlice_tb heff_mh).blkProps with ⟨bk, hb, _⟩; simp [hb]
    have heff_l8 : fr.eff m_l8 :=
      heff_mh.step_memMutRange_gen hmut_l8 htb_blk_mh (Or.inr (mem_mutRanges_tb (by omega) (by omega)))
    have heff_l7_8 : LocalEffect m m_l8 os os
        [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)]
        (fun b => b = fr.hereBid ∨ b = fr.countBid) (fun _ => False) (fun _ => False) :=
      heff_l7_h.step_memMutRange_gen hmut_l8 htb_blk_mh
        (Or.inr ⟨⟨_, List.mem_cons_self .., rfl⟩,
          fun i h1 h2 => ⟨_, List.mem_cons_self .., rfl, by dsimp only; omega, by dsimp only; omega⟩⟩)
    have hh_l8 : StructAt prog.tags m_l8 fr.hereBid 0 codeCTySchema true hv :=
      hh_m.of_blocks_eq (hmut_l8.2.1 fr.hereBid hhere_ne_tb)
    have hcnt_l8 : ∀ l, 1 ≤ l → l ≤ 15 →
        readU16At prog.tags m_l8 fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat w.sym l) := fun l h1 h15 => by
      unfold readU16At
      rw [readVal_eq_of_blocks_eq prog.tags (hmut_l8.2.1 fr.countBid hcnt_ne_tb)]
      exact hcnt_mh l h1 h15
    have htp_l8 : Sem.readVal prog.tags m_l8 ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) := by
      rcases (fr.typedCell_tpb heff_mh) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
      injection hpt with h1 h2; subst h1 h2
      have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
      rw [hsz8] at htpin; have htpinB := inBounds_iff.mp htpin
      have htb0 : 0 ≤ ctx.toff.toInt := (inBounds_iff.mp ctx.htb_inB).1
      rw [readVal_eq_of_memMutRange_disj_bytes hmut_l8 htpbk ctx.hdisj_tp_tb htpinB.1 htb0
        (by omega) (by omega) htpinB.1 (Nat.le_refl _) (by rw [hsz8]; exact Nat.le_refl _) htpinB.2]
      exact htp_mh
    have hbp_l8 : Sem.readVal prog.tags m_l8 ctx.bpb ctx.bpo (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 ctx.root0)) := by
      rcases (fr.typedCell_bpb heff_mh) with ⟨_, _, bpbk, hpt, hbpbk, _, hbpin, _⟩
      injection hpt with h1 h2; subst h1 h2
      have hsz4 : sizeofTy prog.tags (.int .u32) = 4 := by rw [sizeofTy_int]; rfl
      rw [hsz4] at hbpin; have hbpinB := inBounds_iff.mp hbpin
      have htb0 : 0 ≤ ctx.toff.toInt := (inBounds_iff.mp ctx.htb_inB).1
      rw [readVal_eq_of_memMutRange_disj_bytes hmut_l8 hbpbk ctx.hdisj_bp_tb hbpinB.1 htb0
        (by omega) (by omega) hbpinB.1 (Nat.le_refl _) (by rw [hsz4]; exact Nat.le_refl _) hbpinB.2]
      exact hbp_mh
    -- Slot coverage in `m_l8` (advanced from `canK w.sym` to `canK (w.sym + 1)`)!
    have hslot_written : ∀ q < 2 ^ (w.curr - (w.len - w.drop)),
        let idx := w.nextOff + ((w.huff >>> w.drop) + q * 2 ^ (w.len - w.drop))
        SlotValid prog.tags m_l8 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx := by
      intro q hq
      obtain ⟨r0, r1, r2⟩ := hwr_l8 q hq
      have hhd_lt : w.huff >>> w.drop < 2 ^ (w.len - w.drop) := by
        rw [Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ w.len = 2 ^ (w.len - w.drop) * 2 ^ w.drop := by
          rw [← Nat.pow_add]; congr 1; rcases hw_drop_cases with h | h <;> omega
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w.drop)).mpr (by rw [← hpow]; exact hw_huff_lt)
      have hwb := write_idx_bounds (nextOff := w.nextOff) (hd := w.huff >>> w.drop)
        (len := w.len) (drop := w.drop) (curr := w.curr) (m := q) (cap := ctx.cap)
        (by omega) hhd_lt hq (by omega)
      refine ⟨op, w.len - w.drop, val, r0, r1, r2, hop_lt, by omega, hva_lt, ?_⟩
      apply hvalid_entry
      · intro hd0; rcases hw_drop_cases with h | h
        · rw [h.2.1, Nat.zero_add]; rw [h.2.2.1] at hwb; exact hwb.1
        · omega
      · intro hdr; rcases hw_drop_cases with h | h
        · omega
        · exact Nat.le_trans h.2.1 (Nat.le_add_right _ _)
    have hcomp_l8 := stage3_hcomp_l8 ctx fr hst hmut_h hpres_l8 hslot_written
    -- Incomplete single-code case: slot 0 is written by Loop 8!
    have hslot0_incomp : ¬ Complete ctx.f ctx.codesVal.toNat →
        SlotValid prog.tags m_l8 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) 0 := by
      intro hnc
      have hmx1 : mx = 1 := by rcases hcase with hc | ⟨_, h1⟩; exact False.elim (hnc hc); exact h1
      obtain ⟨hT1, _, _, hlen0, hval0⟩ := single_code_of_incomplete hfits hnc hT_pos (hmx_eq.symm.trans hmx1)
      change Tc ctx.f ctx.codesVal.toNat 15 = 1 at hT1
      have hsym0 : w.sym = 0 := by omega
      have hlen1 : w.len = 1 := by rw [hw_len_at, hsym0]; exact hlen0
      have hr1 : root = 1 := by omega
      have hd0 : w.drop = 0 := by rcases hw_drop_cases with h | h; exact h.1; omega
      have hno0 : w.nextOff = 0 := by rcases hw_drop_cases with h | h; exact h.2.1; omega
      have hcurr1 : w.curr = 1 := by rcases hw_drop_cases with h | h; rw [h.2.2.1, hr1]; omega
      have hu2 : w.used = 2 := by rcases hw_drop_cases with h | h; rw [h.2.2.2.2.2, hr1]; omega
      have hh0 : w.huff = 0 := by rw [hw_huff_eq, hsym0, hlen1, hval0]; rfl
      have hs0 := hslot_written 0 (by rw [hcurr1, hlen1, hd0]; decide)
      simpa [hno0, hh0, hd0, hr1, hu2] using hs0
    -- [6] `incr = 1U << (len - 1);` + [7] Loop 9 (`stage3_loop9`) + [8..11]
    let rest8 := (loop7BodyList prog).drop 8
    let l9 := loop9Ann prog
    have hdrop6_split : (loop7BodyList prog).drop 6 =
        ((loop7BodyList prog).drop 6).take 1 ++ (l9 :: rest8) := rfl
    rw [hdrop6_split]
    dsimp only [append_eq, loop7BodyList_eq, rawLoop7Stmts, rawInflateTableStmts, inftreesTU_fn_inflate_table,
      inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux, List.append, List.contains,
      List.elem, List.any, List.drop, List.take]
    -- [6] `incr = 1U << (len - 1);`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    simp only [vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_lit_mk, vcExprR_var_mk,
      vcVarCont_some, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some, rv_l8, rv_cur,
      RegEnv.lookup, mkTableRegs_set_incr, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
      List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
      Sem.ofIntCast, Sem.assignOpToBin?,
      vcBinary_u32_sub_i32_one hw_len_b.1 (by omega),
      vcBinary_u32_shl_one (k := w.len - 1) (by omega),
      vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
    vc_bind
    -- [7] Loop 9 (`stage3_loop9`)
    rw [vcStmtListGen_cons_of_ne_nil (drop_loop7_ne_nil prog (by omega))]
    dsimp only [l9, rest8]
    let rv_l9 : TableRegVals :=
      { rv_l8 with
        v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ (w.len - 1))) }
    apply stage3_loop9 userExt ctx fr _ (rv0 := rv_l9) rfl rfl rfl hw_huff_16 hw_len_b.1 hw_len_b.2
    · dsimp only
      let incr' := incrLoop w.huff (w.len - 1)
      have hincr'_le : incr' ≤ 2 ^ (w.len - 1) := incrLoop_le (w.len - 1) w.huff
      have hincr'_14 : incr' ≤ 2 ^ 14 := Nat.le_trans hincr'_le (Nat.pow_le_pow_right (by omega) (by omega))
      let huffNext : Nat := if incr' ≠ 0 then (w.huff &&& (incr' - 1)) + incr' else 0
      have hhuffNext_lt : huffNext < 2 ^ 16 := by
        dsimp only [huffNext]
        split
        · have : w.huff &&& (incr' - 1) ≤ w.huff := Nat.and_le_left
          have h15 : 2 ^ w.len ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) hw_len_b.2
          omega
        · omega
      have hhuffNext_step : w.sym + 1 < Tc ctx.f ctx.codesVal.toNat 15 →
          huffNext = rev (lenAt ctx.f ctx.codesVal.toNat (w.sym + 1))
            (Math.Inftrees.val ctx.f ctx.codesVal.toNat (w.sym + 1)) := by
        intro hsym1
        obtain ⟨e, _, hinc_e, hrev_e⟩ := huff_step hfits hsym1
        have hinc_eq : incr' = 2 ^ e := by dsimp only [incr']; rw [hw_huff_eq, hw_len_at]; exact hinc_e
        have hne0 : incr' ≠ 0 := by rw [hinc_eq]; exact Nat.ne_of_gt (Nat.two_pow_pos e)
        dsimp only [huffNext]; rw [ite_eq_left hne0, hinc_eq, Nat.and_two_pow_sub_one_eq_mod, hw_huff_eq, hw_len_at]
        exact hrev_e
      -- Continuation after `[8] if (incr != 0) ... else ...`
      have after_huff_upd :
          vcStmtListGen true prog zlibPointerConfig
            (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
            (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32)
            (mkKBlk7 userExt ctx fr k m rv_s2 n)
            ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
              ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
              { rv_l9 with
                v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits incr'),
                v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext) },
             mkTableStack fr.hereBid fr.countBid fr.offsBid, m_l8, os⟩
            ((loop7BodyList prog).drop 9) :=
        stage3_after_huff_upd userExt ctx fr k hk_ret mn mx root matchV leftVal baseV extraV
          m m1 n w hst hmut_h heff_mh hmut_l8 heff_l8 heff_l7_8 hh_l8 hcnt_l8 htp_l8 hbp_l8
          hcomp_l8 hslot0_incomp hhuffNext_lt hhuffNext_step
      -- Evaluate `[8] if (incr != 0) { huff &= incr - 1; huff += incr; } else huff = 0;`
      let rest9 := (loop7BodyList prog).drop 9
      have hdrop8 : (loop7BodyList prog).drop 8 =
          ((loop7BodyList prog).drop 8).headD .nop :: rest9 := rfl
      rw [hdrop8]
      dsimp only [loop7BodyList_eq, rawLoop7Stmts, rawInflateTableStmts, inftreesTU_fn_inflate_table,
        inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux, List.append, List.contains,
        List.elem, List.any, List.drop, List.headD]
      rw [vcStmtListGen_cons_of_ne_nil (drop_loop7_ne_nil prog (by omega)), vcStmtGen_ifStmt_some_mk]
      simp only [vcExprR_binary_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some, rv_l9, rv_l8, rv_cur,
        RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        isScalarPlaceTy, CTy.unqual, CTy.decay,
        List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
        Sem.ofIntCast, vcBinary_u32_ne_i32 (a := incrLoop w.huff (w.len - 1)) (by omega) (b := 0) (by omega) (by omega)]
      vc_split
      · intro hinc_nz
        have hinc_ne0 : incr' ≠ 0 := by omega
        have hhn_eq : huffNext = (w.huff &&& (incr' - 1)) + incr' := by
          dsimp only [huffNext]; exact ite_eq_left hinc_ne0
        unfold vcStmtGen
        -- `huff &= incr - 1;`
        rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
        simp only [vcExprR_binary_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some,
          vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
          RegEnv.lookup, mkTableRegs_set_huff, string_beq_eq_decide, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
          isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
          List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
          Sem.ofIntCast, Sem.assignOpToBin?,
          vcBinary_u32_sub_i32_one (a := incrLoop w.huff (w.len - 1)) (by omega) (by omega),
          vcBinary_u32_bitAnd_u32 (show w.huff < 2 ^ 32 by omega)
            (show incrLoop w.huff (w.len - 1) - 1 < 2 ^ 32 by omega),
          vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
        vc_bind
        -- `huff += incr;`
        rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
        simp only [vcExprR_var_mk, vcVarCont_some, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
          RegEnv.lookup, mkTableRegs_set_huff, string_beq_eq_decide, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
          isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
          List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
          Sem.assignOpToBin?,
          vcBinary_u32_add_u32 (a := w.huff &&& (incrLoop w.huff (w.len - 1) - 1)) (b := incrLoop w.huff (w.len - 1))
            (by have : w.huff &&& (incrLoop w.huff (w.len - 1) - 1) ≤ w.huff := Nat.and_le_left; omega),
          vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
        vc_bind
        rw [exitBlock_table_noop _ _ _ rfl rfl rfl]
        have ha := after_huff_upd; rw [hhn_eq] at ha; exact ha
      · intro hinc_z
        have hinc0 : incr' = 0 := by omega
        have hhn_eq : huffNext = 0 := by dsimp only [huffNext]; simp [hinc0]
        rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
        simp only [vcExprR_lit_mk, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
          RegEnv.lookup, mkTableRegs_set_huff, string_beq_eq_decide, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, CTy.isConst,
          List.not_mem_nil, not_false_eq_true, true_and,
          Sem.ofIntCast, Sem.assignOpToBin?, vcCast_int,
          show vcPureCast? (.int .u32) (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) =
            some (.int .u32 (BitVec.ofNat IntKind.u32.bits 0)) from rfl,
          valScalarTyped_int_eq]
        vc_bind
        have ha := after_huff_upd; rw [hhn_eq] at ha; exact ha


end Zlib.Proof.InftreesStage3
