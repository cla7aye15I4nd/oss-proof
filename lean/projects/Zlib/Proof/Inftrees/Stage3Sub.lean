import Zlib.Proof.Inftrees.Stage3Loops

/-!
# `inflate_table` Stage 3 Loop 10 & Subtable Allocation/Switch (`Zlib.Proof.InftreesStage3Sub`)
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

/-- Loop 10: `while (curr + drop < max) { left -= count[curr + drop]; if (left <= 0) break; curr++; left <<= 1; }` -/
theorem stage3_loop10 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (fr : TableFrame ctx) (k : ContPost)
    {m : Mem} {rv0 : TableRegVals} {mx drop curr0 symNext : Nat}
    (hv_max : rv0.v_max = .int .u32 (BitVec.ofNat IntKind.u32.bits mx))
    (hv_drop : rv0.v_drop = .int .u32 (BitVec.ofNat IntKind.u32.bits drop))
    (hv_sym : rv0.v_sym = .int .u32 (BitVec.ofNat IntKind.u32.bits symNext))
    (hv_curr : rv0.v_curr = .int .u32 (BitVec.ofNat IntKind.u32.bits curr0))
    (hv_left : rv0.v_left = .int .i32 (BitVec.ofInt IntKind.i32.bits ((2 ^ curr0 : Nat) : Int)))
    (heff : fr.eff m)
    (hc0_1 : 1 ≤ curr0) (hc0_le : curr0 + drop ≤ mx) (hmx15 : mx ≤ 15) (hsym_lt : symNext < 2 ^ 16)
    (hcnt : ∀ l, 1 ≤ l → l ≤ 15 → readU16At prog.tags m fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat symNext l))
    (hk_norm : ∀ (currOut : Nat) (leftOut : Int),
      1 ≤ currOut → currOut + drop ≤ mx →
      currOut = (SL (rem ctx.f ctx.codesVal.toNat symNext) drop mx curr0 ((2 ^ curr0 : Nat) : Int)).1 →
      k.normal ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { rv0 with
          v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits currOut),
          v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits leftOut) },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩) :
    vcStmtGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv0,
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
      (loop10Ann prog) := by
  have hcodesB := ctx.codes_bounds
  have hcnt_sl := fr.arraySlice_count heff
  have hcnt_blk : ∃ blk, m.blocks fr.countBid = some blk := by
    rcases hcnt_sl.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have hf_m : lenFn prog.tags m ctx.lb ctx.loff ctx.codesVal.toNat = ctx.f :=
    lenFn_eq_of_read_eq fun i hi => (fr.read_lens heff hi).trans (ctx.f_spec hi).1.symm
  have hcurr0_reg : regNat ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv0,
      mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩ "curr" = curr0 := by
    simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hv_curr,
      BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show curr0 < 2 ^ 32 by omega)]
  dsimp only [loop10Ann, subtableBlockList, loop7BodyList, inflateTableBodyList,
    inftreesTU_fn_inflate_table, inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux,
    List.append, List.contains, List.elem, List.any, List.drop, List.headD]
  apply vcStmtGen_whileLoop_intro
  · -- Init `loop10Inv`
    refine ⟨⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
      ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid,
      rv0, mx, drop, curr0, symNext, ((2 ^ curr0 : Nat) : Int)⟩,
      rfl, rfl, hv_max, hv_drop, hv_sym, hsym_lt, rfl, rfl, rfl, ?_,
      hc0_1, hc0_le, hmx15, ?_, Int.natCast_pos.mpr (Nat.two_pow_pos curr0),
      by dsimp only; simp [Int.natCast_pow], ?_⟩
    · cases rv0; dsimp only at hv_curr hv_left; subst hv_curr hv_left; rfl
    · simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hv_max, hv_curr, hv_drop,
        BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show curr0 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show drop < 2 ^ 32 by omega)]
    · dsimp only; rw [hcurr0_reg]
  · -- Step `loop10Inv`
    intro n s1 ⟨w, hs0r, hs0s, hwmx, hwdr, hwsym, hwsym_lt, hos1, hst1, hm1, hr1,
      hwc1, hwc_le, hwmx15, hn_eq, hwl_pos, hwl_le, hsl_eq⟩
    rcases s1 with ⟨r1, stk1, m1, os1⟩
    dsimp only at hs0r hs0s hos1 hst1 hm1 hr1 hsl_eq
    simp only [val_u32_ofNat_eq] at hwmx hwdr hwsym
    simp only [val_u32_ofNat_eq, val_i32_ofInt_eq] at hr1
    subst os1 stk1 m1 r1
    obtain ⟨htc_w, hcv_w, hlb_w, hloff_w, htpb_w, htpo_w, hbpb_w, hbpo_w, hwb_w, hwoff_w, hrv0_w⟩ :=
      mkTableRegs_inj hs0r.symm
    clear hs0s
    rw [hrv0_w] at hwmx hwdr hwsym
    rw [hlb_w, hloff_w, hcv_w] at hsl_eq
    rw [htc_w, hcv_w, hlb_w, hloff_w, htpb_w, htpo_w, hbpb_w, hbpo_w, hwb_w, hwoff_w, hrv0_w]
    clear htc_w hcv_w hlb_w hloff_w htpb_w htpo_w hbpb_w hbpo_w hwb_w hwoff_w hrv0_w
    have hmx_eq : w.mx = mx := by
      rw [hv_max] at hwmx; injection hwmx with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show w.mx < 2 ^ 32 by omega)] at htn; exact htn.symm
    have hdr_eq : w.drop = drop := by
      rw [hv_drop] at hwdr; injection hwdr with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show drop < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show w.drop < 2 ^ 32 by omega)] at htn; exact htn.symm
    have hsym_eq : w.symNext = symNext := by
      rw [hv_sym] at hwsym; injection hwsym with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show symNext < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show w.symNext < 2 ^ 32 by omega)] at htn; exact htn.symm
    rw [hmx_eq, hdr_eq] at hwc_le hn_eq
    rw [hmx_eq] at hwmx15
    rw [hmx_eq, hdr_eq, hsym_eq, hf_m, hcurr0_reg] at hsl_eq
    have hpow_wc : (2 ^ w.curr : Nat) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_wc_int : (2 : Int) ^ w.curr ≤ 2 ^ 15 := by exact_mod_cast hpow_wc
    -- Condition `curr + drop < max`
    rw [vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_var_mk]
    simp only [vcExprR_var_mk, vcVarCont_some, hv_drop, hv_max,
      RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay,
      List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
      vcBinary_u32_add_u32 (show w.curr + drop < 2 ^ 32 by omega),
      vcBinary_u32_lt_u32 (show w.curr + drop < 2 ^ 32 by omega) (show mx < 2 ^ 32 by omega)]
    vc_split
    · intro hlt_mx
      let lIdx := w.curr + drop
      let remV := rem ctx.f ctx.codesVal.toNat symNext lIdx
      have hrem_le : remV ≤ 286 := by
        have hc_le := cnt_le (f := ctx.f) lIdx ctx.codesVal.toNat
        have ht_le := Tc_le (f := ctx.f) lIdx ctx.codesVal.toNat
        dsimp only [remV]; unfold rem; dsimp only; (split <;> try split) <;> omega
      have hadd_c := evalPtrAdd_u16 (cfg := zlibPointerConfig) hcnt_sl (show lIdx ≤ 16 by omega)
      have hrd_c : Sem.readVal prog.tags m fr.countBid (Int64.ofInt ((0 : Int64).toInt + 2 * (lIdx : Int))) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 remV)) := hcnt lIdx (by omega) (by omega)
      dsimp only [lIdx] at hadd_c hrd_c
      simp only [val_u16_ofNat_eq] at hrd_c
      have hpow_14 : (2 : Int) ^ w.curr ≤ 2 ^ 14 := by
        exact_mod_cast Nat.pow_le_pow_right (n := 2) (by omega) (show w.curr ≤ 14 by omega)
      unfold vcStmtGen
      -- 1. `left -= count[curr + drop];`
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
      simp only [vcExprR_index_mk, vcExprR_binary_mk, vcExprR_var_mk, vcVarCont_some, vcVarCont_none,
        vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
        RegEnv.lookup, mkTableRegs_set_left, List.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
        List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
        vcReadHeapPlace, isNonAggRvalTy,
        vcBinary_u32_add_u32 (show w.curr + drop < 2 ^ 32 by omega),
        valAsInt_u32_bits (w.curr + drop) (by omega), hadd_c, hcnt_blk, hrd_c,
        Sem.assignOpToBin?,
        vcBinary_i32_sub_u16 (z := w.leftVal) (c := remV) (by omega) (by omega) (by omega),
        vcCast_int, vcPureCast_i32_of_i32, valScalarTyped_int_eq]
      vc_bind
      let left' : Int := w.leftVal - (remV : Int)
      -- 2. `if (left <= 0) break;`
      rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
      simp only [vcExprR_binary_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some,
        RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        isScalarPlaceTy, CTy.unqual, CTy.decay,
        List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
        Sem.ofIntCast, vcBinary_i32_le_zero (z := w.leftVal - (remV : Int)) (by omega) (by omega)]
      vc_split
      · intro hle0
        rw [vcStmtGen_breakStmt_mk]; dsimp only
        rw [exitBlock_table_noop _ _ _ rfl rfl rfl]
        have hsl_lt := SL_lt (r := rem ctx.f ctx.codesVal.toNat symNext) (R := drop) (mx := mx)
          (curr := w.curr) (left := w.leftVal) (by omega)
        have hsl_cur : (SL (rem ctx.f ctx.codesVal.toNat symNext) drop mx curr0 ((2 ^ curr0 : Nat) : Int)).1 = w.curr := by
          rw [← hsl_eq, hsl_lt]
          have hcm : drop + w.curr = lIdx := by dsimp only [lIdx]; omega
          rw [hcm, ite_eq_left hle0]
        cases rv0; dsimp only at hv_max hv_drop; subst hv_max hv_drop
        exact hk_norm w.curr left' hwc1 (by omega) hsl_cur.symm
      · intro hgt0
        -- 3. `curr++;`
        rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_incDec_mk, vcExprR_incDec_var_mk]
        simp only [vcIncDecVarCont_some, RegEnv.lookup, mkTableRegs_set_curr, string_beq_eq_decide, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, CTy.isConst,
          List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and]
        rw [vcBinary_u32_add_i32_one (a := w.curr) (by omega)]
        simp only [vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq, true_and]
        vc_bind
        -- 4. `left <<= 1;`
        rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
        simp only [vcExprR_lit_mk, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
          RegEnv.lookup, mkTableRegs_set_left, string_beq_eq_decide, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, CTy.isConst,
          List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
          Sem.ofIntCast, Sem.assignOpToBin?,
          vcBinary_i32_shl_one (z := w.leftVal - (remV : Int)) (by omega) (by omega),
          vcCast_int, vcPureCast_i32_of_i32, valScalarTyped_int_eq]
        vc_bind
        rw [exitBlock_table_noop _ _ _ rfl rfl rfl]
        change (let s_next : SymState :=
            ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
              { rv0 with
                v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
                v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits drop),
                v_curr := .int .u32 (BitVec.ofNat 32 (w.curr + 1)),
                v_left := .int .i32 (BitVec.ofInt 32 (2 * left')) },
             mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
          regNat s_next "max" - (regNat s_next "curr" + regNat s_next "drop") < n ∧
          loop10Inv prog
            ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv0,
             mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
            (regNat s_next "max" - (regNat s_next "curr" + regNat s_next "drop")) s_next)
        have hrv_l10 :
            { rv0 with
              v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
              v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits drop),
              v_curr := .int .u32 (BitVec.ofNat 32 (w.curr + 1)),
              v_left := .int .i32 (BitVec.ofInt 32 (2 * left')) } =
            { rv0 with
              v_curr := .int .u32 (BitVec.ofNat 32 (w.curr + 1)),
              v_left := .int .i32 (BitVec.ofInt 32 (2 * left')) } := by
          cases rv0; dsimp only at hv_max hv_drop; subst hv_max hv_drop; rfl
        dsimp only; rw [hrv_l10]
        have hmeas : regNat ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
              ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
              { rv0 with
                v_curr := .int .u32 (BitVec.ofNat 32 (w.curr + 1)),
                v_left := .int .i32 (BitVec.ofInt 32 (2 * left')) },
            mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩ "max" -
            (regNat ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
              ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
              { rv0 with
                v_curr := .int .u32 (BitVec.ofNat 32 (w.curr + 1)),
                v_left := .int .i32 (BitVec.ofInt 32 (2 * left')) },
            mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩ "curr" +
             regNat ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
              ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
              { rv0 with
                v_curr := .int .u32 (BitVec.ofNat 32 (w.curr + 1)),
                v_left := .int .i32 (BitVec.ofInt 32 (2 * left')) },
            mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩ "drop") =
            mx - (w.curr + 1 + drop) := by
          simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
            decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hv_max, hv_drop,
            BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show mx < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show w.curr + 1 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show drop < 2 ^ 32 by omega)]
        refine ⟨by rw [hmeas]; omega, ?_⟩
        refine ⟨⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.wb,
          ctx.loff, ctx.tpo, ctx.bpo, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid,
          rv0, mx, drop, w.curr + 1, symNext, 2 * left'⟩,
          rfl, rfl, hv_max, hv_drop, hv_sym, hsym_lt, rfl, rfl, rfl, rfl,
          by dsimp only; omega, by dsimp only; omega, hmx15, hmeas, by dsimp only [left']; omega, ?_, ?_⟩
        · dsimp only [left']; rw [Int.pow_succ]; omega
        · dsimp only
          rw [hf_m, hcurr0_reg, ← hsl_eq, SL_lt (curr := w.curr) (by omega)]
          have hcm : drop + w.curr = lIdx := by dsimp only [lIdx]; omega
          rw [hcm, ite_eq_right hgt0]
          congr 1; dsimp only [left', remV]; omega
    · intro hge_mx
      have hsl_ge := SL_ge (r := rem ctx.f ctx.codesVal.toNat symNext) (R := drop) (mx := mx)
        (curr := w.curr) (left := w.leftVal) (by omega)
      have hsl_cur : (SL (rem ctx.f ctx.codesVal.toNat symNext) drop mx curr0 ((2 ^ curr0 : Nat) : Int)).1 = w.curr := by
        rw [← hsl_eq, hsl_ge]
      cases rv0; dsimp only at hv_max hv_drop; subst hv_max hv_drop
      exact hk_norm w.curr w.leftVal hwc1 hwc_le hsl_cur.symm

/-- Subtable switch block (`if (len > root && (huff & mask) != low) { ... }`). -/
theorem stage3_subtable_switch {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (fr : TableFrame ctx) (k : ContPost)
    (hk_ret : ∀ rv m_ret os_ret,
      FrozenInflateTablePost prog gEnv m0 os0 m_init os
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
    (halign : val ctx.f ctx.codesVal.toNat symNext % 2 ^ (lenNext - root) = 0)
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
  let rv : TableRegVals :=
    { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits lenNext),
      v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits symNext),
      v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ curr)),
      v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
      v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
      v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits curr),
      v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits drop),
      v_left := v_left0,
      v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits used),
      v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext),
      v_incr := v_incr0,
      v_fill := v_fill0,
      v_low := v_low0,
      v_mask := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root - 1)),
      v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * nextOff)),
      v_base := v_base0,
      v_extra := v_extra0,
      v_match := v_match0 }
  have hcodesB := ctx.codes_bounds
  have hT_le : Tc ctx.f ctx.codesVal.toNat 15 ≤ ctx.codesVal.toNat := Tc_le (f := ctx.f) 15 ctx.codesVal.toNat
  have hpow_c_le : 2 ^ curr ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) hcurr15
  have hpow_r_le : 2 ^ root ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_r_pos : 1 ≤ 2 ^ root := Nat.two_pow_pos root
  have htbl0 := fr.arraySlice_tb heff
  have hadd_next : Sem.evalPtrAdd zlibPointerConfig prog.tags m
      (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * nextOff))) codeCTy ((2 ^ curr : Nat) : Int) =
      some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * used))) := by
    have h1 := evalPtrAdd_codeCTy_from (cfg := zlibPointerConfig) htbl0
      (start := nextOff) (idx := 2 ^ curr) (by omega)
    rwa [← Int.natCast_add, hnext_used] at h1
  -- Continuation after `[0] if (drop == 0) drop = root;`
  have after_drop :
      vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
        (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
          { rv with v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits root) },
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
        ((subtableBlockList prog).drop 1) := by
    let rest5 := (subtableBlockList prog).drop 5
    let l10 := loop10Ann prog
    have hdrop1_split : (subtableBlockList prog).drop 1 =
        ((subtableBlockList prog).drop 1).take 3 ++ (l10 :: rest5) := rfl
    rw [hdrop1_split]
    dsimp only [append_eq, subtableBlockList_eq, rawSubtableStmts, rawLoop7Stmts, rawInflateTableStmts,
      inftreesTU_fn_inflate_table, inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux,
      List.append, List.contains, List.elem, List.any, List.drop, List.take]
    -- [1] `next += min;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    simp only [vcExprR_var_mk, vcVarCont_some, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some, rv,
      RegEnv.lookup, mkTableRegs_set_next, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
      List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
      Sem.assignOpToBin?, vcBinary_ptr_add_u32 (show 2 ^ curr < 2 ^ 32 by omega) hadd_next,
      vcCast_ptr, vcPureCast_ptr, valScalarTyped_ptr_eq]
    vc_bind
    -- [2] `curr = len - drop;`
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
    -- [3] `left = (int)(1 << curr);`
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
    -- [4] Loop 10 (`stage3_loop10`)
    rw [vcStmtListGen_cons_of_ne_nil (drop_subtable_ne_nil prog (by omega))]
    dsimp only [l10, rest5]
    let rv_l10 : TableRegVals :=
      { rv with
        v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
        v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * used)),
        v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits curr0),
        v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits ((2 ^ curr0 : Nat) : Int)) }
    apply stage3_loop10 userExt ctx fr _ (rv0 := rv_l10) rfl rfl rfl rfl rfl heff
      (by dsimp only [curr0]; omega) (by dsimp only [curr0]; omega) hmx15 (by omega) hcnt
    · intro currOut leftOut hco1 hco_le hco_sl
      dsimp only
      have hco_eq : currOut = currOf ctx.f ctx.codesVal.toNat root symNext := by
        unfold currOf; rw [← hlen_at, ← hmx_eq]; exact hco_sl
      subst hco_eq
      let currOut := currOf ctx.f ctx.codesVal.toNat root symNext
      have hbb := block_bound (f := ctx.f) (n := ctx.codesVal.toNat) (R := root) (i0 := symNext)
        hsym_lt (by rw [← hlen_at]; exact hr_lt) (by rw [← hlen_at]; exact halign)
      have hno_ov := used_step_no_overflow (used := used) (curr := currOut)
        (by unfold ENOUGH_LENS; omega) (by unfold MAXBITS; omega)
      let used' := used + 2 ^ currOut
      let low' := huffNext % 2 ^ root
      have hmask_and := mask_and_mod_lt huffNext root
      -- Helper for `return 1;` from `m`
      have ret_pos1 : k.onReturn (.int .i32 (BitVec.ofInt 32 1))
          (m.freeStack [fr.offsBid, fr.countBid, fr.hereBid]) os := by
        apply hk_ret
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
      -- Continuation after `[6]` guard (`[7..10]`): `low = huff & mask; (*table)[low].op/bits/val = ...;`
      have after_guard :
          (ctx.typeCode.toNat = 1 → used' ≤ 1332) →
          (ctx.typeCode.toNat = 2 → used' ≤ 400) →
          vcStmtListGen true prog zlibPointerConfig
            (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
            (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
            ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
              ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
              { rv_l10 with
                v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits currOut),
                v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits leftOut),
                v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits used') },
             mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
            ((subtableBlockList prog).drop 7) := by
        intro hu1 hu2
        have hu_cap' : used' ≤ ctx.cap := by
          have hle := ctx.htc_le; have hmin := ctx.hcap_min
          rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with
            h0 | h1 | h2
          · have := hcodes_ok h0; rw [h0] at hmin; simp only [inflateTableMinCap] at hmin
            dsimp only [used', currOut]; omega
          · have := hu1 h1; rw [h1] at hmin; simp only [inflateTableMinCap] at hmin; omega
          · have := hu2 h2; rw [h2] at hmin; simp only [inflateTableMinCap] at hmin; omega
        have hlow_cap : low' < ctx.cap := by have := hmask_and.2; omega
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
        -- Write `op`, `bits`, `val` into `(*table)[low']`
        obtain ⟨m1, hwr_op, htbl1, hmut_op, hrd_op⟩ :=
          arraySlice_write_code_u8 htbl0 hlow_cap (Or.inl rfl) (BitVec.ofNat 8 currOut)
        obtain ⟨m2, hwr_bi, htbl2, hmut_bi, hrd_bi⟩ :=
          arraySlice_write_code_u8 htbl1 hlow_cap (Or.inr rfl) (BitVec.ofNat 8 root)
        obtain ⟨m3, hwr_va, htbl3, hmut_va, hrd_va⟩ :=
          arraySlice_write_code_u16 htbl2 hlow_cap (BitVec.ofNat 16 used)
        have hmut_all : MemMutRange m m3 ctx.tb
            (ctx.toff.toInt.toNat + 4 * low') (ctx.toff.toInt.toNat + 4 * (low' + 1)) :=
          ((hmut_op.widen (by omega) (by omega)).trans (hmut_bi.widen (by omega) (by omega))).trans
            (hmut_va.widen (by omega) (by omega))
        have htp_m1 : Sem.readVal prog.tags m1 ctx.tpb ctx.tpo codeCTy.ptr = some (.ptr ctx.tb ctx.toff) := by
          rcases (fr.typedCell_tpb heff) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
          injection hpt with h1 h2; subst h1 h2
          have htpinB := inBounds_iff.mp htpin
          have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
          rw [hsz8] at htpinB
          have hEq := readVal_eq_of_memMutRange_disj_bytes hmut_op htpbk ctx.hdisj_tp_tb htpinB.1 hbin.1
            (by omega) (by omega) htpinB.1 (Nat.le_refl _) (by rw [hsz8]; exact Nat.le_refl _) htpinB.2
          exact hEq.trans htp
        have htp_m2 : Sem.readVal prog.tags m2 ctx.tpb ctx.tpo codeCTy.ptr = some (.ptr ctx.tb ctx.toff) := by
          have heff1 : fr.eff m1 := heff.step_memMutRange_gen hmut_op
            (by rcases htbl0.blkProps with ⟨bk, hb, _⟩; simp [hb]) (Or.inr (mem_mutRanges_tb (by omega) (by omega)))
          rcases (fr.typedCell_tpb heff1) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
          injection hpt with h1 h2; subst h1 h2
          have htpinB := inBounds_iff.mp htpin
          have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
          rw [hsz8] at htpinB
          have hEq := readVal_eq_of_memMutRange_disj_bytes hmut_bi htpbk ctx.hdisj_tp_tb htpinB.1 hbin.1
            (by omega) (by omega) htpinB.1 (Nat.le_refl _) (by rw [hsz8]; exact Nat.le_refl _) htpinB.2
          exact hEq.trans htp_m1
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
          have heff1 : fr.eff m1 := heff.step_memMutRange_gen hmut_op
            (by rcases htbl0.blkProps with ⟨bk, hb, _⟩; simp [hb]) (Or.inr (mem_mutRanges_tb (by omega) (by omega)))
          rcases (fr.typedCell_tpb heff1) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; exact ⟨bk, hb⟩
        have htp_blk2 : ∃ blk, m2.blocks ctx.tpb = some blk := by
          have heff2 : fr.eff m2 := (heff.step_memMutRange_gen hmut_op
            (by rcases htbl0.blkProps with ⟨bk, hb, _⟩; simp [hb]) (Or.inr (mem_mutRanges_tb (by omega) (by omega)))).step_memMutRange_gen
            hmut_bi (by rcases htbl1.blkProps with ⟨bk, hb, _⟩; simp [hb]) (Or.inr (mem_mutRanges_tb (by omega) (by omega)))
          rcases (fr.typedCell_tpb heff2) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; exact ⟨bk, hb⟩
        have htb_blk0 : ∃ blk, m.blocks ctx.tb = some blk := by rcases htbl0.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
        have htb_blk1 : ∃ blk, m1.blocks ctx.tb = some blk := by rcases htbl1.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
        have htb_blk2 : ∃ blk, m2.blocks ctx.tb = some blk := by rcases htbl2.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
        have htp0' : Sem.readVal prog.tags m ctx.tpb ctx.tpo codeCTy.ptr = some (.ptr ctx.tb ctx.toff) := htp
        have hslot_low : SlotValid prog.tags m3 ctx.tb ctx.toff root used' (decide (ctx.typeCode.toNat = 2)) low' := by
          have ho1 : (Int64.ofInt (ctx.toff.toInt + 4 * (low' : Int) + 1)).toInt = ctx.toff.toInt + 4 * (low' : Int) + 1 :=
            int64_ofInt_toInt (by omega) (by omega)
          have h0_eq : Int64.ofInt (ctx.toff.toInt + 4 * (low' : Int) + (0 : Nat)) =
              Int64.ofInt (ctx.toff.toInt + 4 * (low' : Int)) := by congr 1; omega
          have h1_eq : Int64.ofInt (ctx.toff.toInt + 4 * (low' : Int) + (1 : Nat)) =
              Int64.ofInt (ctx.toff.toInt + 4 * (low' : Int) + 1) := by congr 1
          rcases htbl1.blkProps with ⟨tbk1, htbk1, _, htin1, _⟩
          rcases htbl2.blkProps with ⟨tbk2, htbk2, _, htin2, _⟩
          rw [sizeofTy_codeCTy, Nat.mul_comm] at htin1 htin2
          have hb1 := inBounds_iff.mp htin1; have hb2 := inBounds_iff.mp htin2
          have hrd_op_m2 : Sem.readVal prog.tags m2 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low')) (.int .u8) =
              some (.int .u8 (BitVec.ofNat 8 currOut)) := by
            rw [readVal_eq_of_memMutRange_disj_u hmut_bi htbk1 (by rw [ho_base]; omega)
              (by rw [ho_base]; simp only [IntKind.bytes, IntKind.bits]; omega)
              (by rw [ho_base]; simp only [IntKind.bytes, IntKind.bits]; omega)]
            rwa [h0_eq] at hrd_op
          have hrd_op_m3 : Sem.readVal prog.tags m3 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low')) (.int .u8) =
              some (.int .u8 (BitVec.ofNat 8 currOut)) := by
            rw [readVal_eq_of_memMutRange_disj_u hmut_va htbk2 (by rw [ho_base]; omega)
              (by rw [ho_base]; simp only [IntKind.bytes, IntKind.bits]; omega)
              (by rw [ho_base]; simp only [IntKind.bytes, IntKind.bits]; omega)]
            exact hrd_op_m2
          have hrd_bi_m3 : Sem.readVal prog.tags m3 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * low' + 1)) (.int .u8) =
              some (.int .u8 (BitVec.ofNat 8 root)) := by
            rw [readVal_eq_of_memMutRange_disj_u hmut_va htbk2 (by rw [ho1]; omega)
              (by rw [ho1]; simp only [IntKind.bytes, IntKind.bits]; omega)
              (by rw [ho1]; simp only [IntKind.bytes, IntKind.bits]; omega)]
            rwa [h1_eq] at hrd_bi
          refine ⟨currOut, root, used, hrd_op_m3, hrd_bi_m3, hrd_va, by omega, by omega, by omega, ?_⟩
          have hdec : decide (low' < 2 ^ root) = true := decide_eq_true hmask_and.2
          rw [hdec]
          exact codeSlotEntryValid_subtable h1r hco1 (by omega) h2r_used (Nat.le_refl _)
        simp only [val_u8_ofNat_eq] at hwr_op hwr_bi
        simp only [val_u16_ofNat_eq] at hwr_va
        dsimp only [subtableBlockList_eq, rawSubtableStmts, rawLoop7Stmts, rawInflateTableStmts,
          inftreesTU_fn_inflate_table, inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux,
          List.append, List.contains, List.elem, List.any, List.drop]
        -- [7] `low = huff & mask;`
        rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
        simp only [vcExprR_binary_mk, vcExprR_var_mk, vcVarCont_some,
          vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some, rv_l10, rv,
          RegEnv.lookup, mkTableRegs_set_low, string_beq_eq_decide, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
          isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
          List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
          Sem.assignOpToBin?,
          vcBinary_u32_bitAnd_u32 (show huffNext < 2 ^ 32 by omega) (show 2 ^ root - 1 < 2 ^ 32 by omega),
          hmask_and.1, vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
        vc_bind
        dsimp only [low'] at hadd_low0 hadd_low1 hadd_low2 hoff0 hoff1 hoff2 hwr_op hwr_bi hwr_va
        -- [8] `(*table)[low].op = (unsigned char)curr;`
        rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
        simp only [vcExprL_member_mk, vcExprL_index_mk, vcExprR_paren_mk, vcExprR_deref_mk,
          vcExprR_var_mk, vcExprR_cast_mk, vcVarCont_some,
          RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
          isScalarPlaceTy, CTy.unqual, CTy.decay, isAggTy, isNonAggRvalTy,
          List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
          vcReadDerefPlace, htp_blk0, htp0', valAsInt_u32_bits (huffNext % 2 ^ root) (by omega), hadd_low0,
          hfl_op, hoff0, vcCast_int, vcPureCast_u8_of_u32 (n := currOut) (by omega), vcPureCast_u8_of_u8,
          vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, htb_blk0, hwr_op]
        -- [9] `(*table)[low].bits = (unsigned char)root;`
        rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
        simp only [vcExprL_member_mk, vcExprL_index_mk, vcExprR_paren_mk, vcExprR_deref_mk,
          vcExprR_var_mk, vcExprR_cast_mk, vcVarCont_some,
          RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
          decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
          isScalarPlaceTy, CTy.unqual, CTy.decay, isAggTy, isNonAggRvalTy,
          List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
          vcReadDerefPlace, htp_blk1, htp_m1, valAsInt_u32_bits (huffNext % 2 ^ root) (by omega), hadd_low1,
          hfl_bi, hoff1, vcCast_int, vcPureCast_u8_of_u32 (n := root) (by omega), vcPureCast_u8_of_u8,
          vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, htb_blk1, hwr_bi]
        -- [10] `(*table)[low].val = (unsigned short)(next - *table);`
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
        exact hk_norm leftOut m3 hcodes_ok hu1 hu2 hmut_all hslot_low
      -- Now run `[5] used += 1U << curr;` and `[6] if ((type == LENS && used > 1332) || (type == DISTS && used > 400)) return 1;`
      let rest7 := (subtableBlockList prog).drop 7
      have hdrop5 : (subtableBlockList prog).drop 5 =
          ((subtableBlockList prog).drop 5).take 2 ++ rest7 := rfl
      rw [hdrop5]
      dsimp only [append_eq, subtableBlockList_eq, rawSubtableStmts, rawLoop7Stmts, rawInflateTableStmts,
        inftreesTU_fn_inflate_table, inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux,
        List.append, List.contains, List.elem, List.any, List.drop, List.take]
      rw [← append_eq]
      -- [5] `used += 1U << curr;`
      dsimp only [currOut] at hno_ov
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
      simp only [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_var_mk, vcVarCont_some,
        vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some, rv_l10, rv,
        RegEnv.lookup, mkTableRegs_set_used, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
        List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
        Sem.ofIntCast, Sem.assignOpToBin?,
        vcBinary_u32_shl_one (k := currOf ctx.f ctx.codesVal.toNat root symNext) (by omega),
        vcBinary_u32_add_u32 (a := used) (b := 2 ^ currOf ctx.f ctx.codesVal.toNat root symNext) hno_ov.2.2,
        vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
      vc_bind
      -- [6] `if ((type == LENS && used > 1332) || (type == DISTS && used > 400)) return 1;`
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
          · intro _; exact after_guard (fun _ => by dsimp only [used', currOut]; omega) (fun h => by omega)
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
            simp only [vcExprR_lit_mk, Sem.ofIntCast, vcCast_int, vcPureCast_i32_of_i32]
            exact ret_pos1
          · intro hle_400
            exact after_guard (fun h => by omega) (fun _ => by dsimp only [used', currOut]; omega)
        · intro htc_ne2
          exact after_guard (fun h => by omega) (fun h => by omega)
  -- [0] `if (drop == 0) drop = root;`
  let rest1 := (subtableBlockList prog).drop 1
  have hsub0 : subtableBlockList prog =
      (subtableBlockList prog).headD .nop :: rest1 := rfl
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


end Zlib.Proof.InftreesStage3
