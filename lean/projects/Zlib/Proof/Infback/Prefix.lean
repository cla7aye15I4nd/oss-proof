import Zlib.Proof.Infback.PrefixLen

/-!
# `Zlib.Proof.InfbackPrefix` — Main Loop 7 VC & `infbackInflateTableSpec`

Completes the Stage 3 main Loop 7 VC (`p_stage3_vc`), stitches Stages 0–3 into
`inflate_table_infback_vcFn`, and exports `infbackInflateTableSpec` proving `InfbackTablePost`.
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inftrees Zlib.Proof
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

/-! ## 1. Loop 7 Statements `[9..10]`, `[2..8]`, & `[0..1]` -/

private theorem p_stage3_break_complete {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState}
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx)
    {mn mx root matchV : Nat} {baseV extraV : Val} {m m1 m_l8 m_c : Mem} {n : Nat} {w : Loop7Wit}
    (hst : PStage3StepProps ctx fr mn mx root matchV baseV extraV m m1 n w)
    (heff_mc : fr.eff m_c)
    (htb_eq_mc : m_c.blocks ctx.tb = m_l8.blocks ctx.tb)
    (hsym1_T : w.sym + 1 = Tc ctx.f ctx.codesVal.toNat 15)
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
    (hh0 : (if incrLoop w.huff (w.len - 1) ≠ 0 then
        (w.huff &&& (incrLoop w.huff (w.len - 1) - 1)) + incrLoop w.huff (w.len - 1) else 0) = 0) :
    (∀ i < w.used, SlotValid prog.tags m_c ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) i) ∧
    TableBitsPrefix prog.tags m_c (.ptr ctx.tb ctx.toff) root w.used := by
  rcases hst with ⟨hmn1, hmn_r, hr_mx, hmx15, _, _, _, _, _, hT_pos, hmx_eq, hfits, hcase,
    _, _, _, _, _, _, _, _, hw_sym_lt, _, hw_len_at, hw_huff_eq, _, hw_dc_le, _, hw_no_used,
    _, _, _, _, hw_drop_cases, _, _, _, _, hw_used_cap, hw_used_1332, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hcomp : Complete ctx.f ctx.codesVal.toNat := by
    by_contra hnc
    have hmx1 : mx = 1 := by rcases hcase with hc | ⟨_, h1⟩; exact False.elim (hnc hc); exact h1
    obtain ⟨hT1, _, _, hlen0, hval0⟩ := single_code_of_incomplete hfits hnc hT_pos (hmx_eq.symm.trans hmx1)
    change Tc ctx.f ctx.codesVal.toNat 15 = 1 at hT1
    have hsym0 : w.sym = 0 := by omega
    have hlen1 : w.len = 1 := by rw [hw_len_at, hsym0]; exact hlen0
    have hh_cur0 : w.huff = 0 := by rw [hw_huff_eq, hsym0, hlen1, hval0]; rfl
    have hinc1 : incrLoop w.huff (w.len - 1) = 1 := by rw [hh_cur0, hlen1]; decide
    rw [hinc1, hh_cur0] at hh0; simp at hh0
  obtain ⟨hcr, hcp, hcs⟩ := hcomp_l8 hcomp
  have hK_end : canK ctx.f ctx.codesVal.toNat (w.sym + 1) = 2 ^ 15 := by rw [hsym1_T]; exact canK_end
  have hsub_all : w.drop = root → ∀ offset < 2 ^ w.curr,
      SubSlotExact prog.tags m_c ctx.tb ctx.toff ctx.f ctx.codesVal.toNat root w.used w.nextOff w.curr
        (pre ctx.f ctx.codesVal.toNat root w.sym) (decide (ctx.typeCode.toNat = 2)) offset := by
    intro hdr offset hoff
    refine (hcs hdr offset hoff ?_).congr_block htb_eq_mc
    rw [hK_end]
    have hpl := pre_lt hfits (R := root) hw_sym_lt (by rw [← hw_len_at]; rcases hw_drop_cases with h | h <;> omega)
    have hrl := rev_lt w.curr offset
    have h1 : pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ w.curr + rev w.curr offset <
        2 ^ root * 2 ^ w.curr := by
      have hle : (pre ctx.f ctx.codesVal.toNat root w.sym + 1) * 2 ^ w.curr ≤ 2 ^ root * 2 ^ w.curr :=
        Nat.mul_le_mul_right _ hpl
      rw [Nat.add_mul, Nat.one_mul] at hle; omega
    have hpow : 2 ^ 15 = 2 ^ root * 2 ^ w.curr * 2 ^ (15 - (root + w.curr)) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [hpow]; exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
  have hroot_all : ∀ idx < 2 ^ root,
      RootSlotExact prog.tags m_c ctx.tb ctx.toff ctx.f ctx.codesVal.toNat root w.used w.nextOff w.drop w.low w.curr
        (decide (ctx.typeCode.toNat = 2)) idx := by
    intro idx hlt_r
    refine (hcr idx hlt_r (Or.inl ?_)).congr_block htb_eq_mc
    rw [hK_end]
    have hpow : 2 ^ 15 = 2 ^ root * 2 ^ (15 - root) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]; exact Nat.mul_lt_mul_of_pos_right (rev_lt root idx) (Nat.two_pow_pos _)
  rcases (fr.arraySlice_tb heff_mc).blkProps with ⟨tbk_mc, htbk_mc, _, htin_mc, _⟩
  rw [sizeofTy_codeCTy, Nat.mul_comm] at htin_mc
  refine ⟨?_, ?_⟩
  · intro idx hidx_lt
    by_cases hlt_r : idx < 2 ^ root
    · exact (hroot_all idx hlt_r).1
    · by_cases hlt_no : idx < w.nextOff
      · exact (hcp idx (by omega) hlt_no).of_blocks_eq htb_eq_mc
      · rcases hw_drop_cases with ⟨_, hno0, hcr_eq, _, _, hu_eq⟩ | ⟨hdr, _, _, _, _, _, _, _, _, _⟩
        · omega
        · have hidx_eq : w.nextOff + (idx - w.nextOff) = idx := by omega
          rw [← hidx_eq]; exact (hsub_all hdr (idx - w.nextOff) (by omega)).1
  · refine tableBitsPrefix_of_rootSlots (isDist := decide (ctx.typeCode.toNat = 2)) hcomp hfits (by omega) (by omega) (by omega) fun idx hidx => ?_
    rcases hw_drop_cases with ⟨hd0, _⟩ | ⟨hdr, _⟩
    · exact (hroot_all idx hidx).step_inactive (by omega) (Nat.le_refl w.used) (by omega)
    · exact (hroot_all idx hidx).close_active hcomp htbk_mc htin_mc hw_no_used
        (Nat.le_refl w.used) (Nat.le_refl w.used) hw_used_cap (by omega) hsub_all

private theorem p_stage3_rem_zero_branch {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    {hv : FieldVals} {m_h m_l8 m_c : Mem}
    (hmut_h : MemMutRange m1 m_h fr.hereBid 0 4)
    (heff_mh : fr.eff m_h)
    (hmut_l8 : MemMutRange m_h m_l8 ctx.tb
      (ctx.toff.toInt.toNat + 4 * w.nextOff) (ctx.toff.toInt.toNat + 4 * (w.nextOff + 2 ^ w.curr)))
    (hmut_c : MemMutRange m_l8 m_c fr.countBid (0 + 2 * w.len) (0 + 2 * w.len + 2))
    (heff_mc : fr.eff m_c)
    (hh_mc : StructAt prog.tags m_c fr.hereBid 0 codeCTySchema true hv)
    (htp_mc : Sem.readVal prog.tags m_c ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (htb_eq_mc : m_c.blocks ctx.tb = m_l8.blocks ctx.tb)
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
    (hslot0_incomp : ¬ Complete ctx.f ctx.codesVal.toNat →
      SlotValid prog.tags m_l8 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) 0)
    (hhuffNext_lt : (if incrLoop w.huff (w.len - 1) ≠ 0 then
        (w.huff &&& (incrLoop w.huff (w.len - 1) - 1)) + incrLoop w.huff (w.len - 1) else 0) < 2 ^ 16)
    (hsym1_Tc : w.sym + 1 = Tc ctx.f ctx.codesVal.toNat w.len) :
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
    (∀ lenNext : Nat, w.sym + 1 < Tc ctx.f ctx.codesVal.toNat 15 →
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
        ((loop7BodyList prog).drop 11)) →
    ∀ (kp : ContPost),
      kp.normal = (fun s1 =>
        vcStmtListGen true prog zlibPointerConfig
          (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
          (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32)
          (mkPKBlk7 userExt ctx fr k m rv_s2 n) s1 ((loop7BodyList prog).drop 11)) →
      kp.onBreak = (mkPKBlk7 userExt ctx fr k m rv_s2 n).onBreak →
    vcStmtGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) kp
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { rv_s2 with
          v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits (w.sym + 1)),
          v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits w.len),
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
      (.block [AnnStmt.ifStmt (CExpr.binary BinOp.eq (CExpr.var "len") (CExpr.var "max")) AnnStmt.breakStmt none,
        AnnStmt.expr (CExpr.assign AssignOp.eq (CExpr.var "len")
          ((CExpr.var "lens").index ((CExpr.var "work").index (CExpr.var "sym"))))]) := by
  intro rv_s2 incr' huffNext after_len_upd kp hkp_norm hkp_brk
  rcases id hst with ⟨hmn1, hmn_r, hr_mx, hmx15, hr_r0, _, _, _, _, hT_pos, hmx_eq, hfits,
    hcase, _, _, _, _, _, _, _, _, hw_sym_lt, _, hw_len_at, hw_huff_eq, _, _, _, _,
    hw_2r_used, hw_c0, hw_c1, hw_c2, hw_drop_cases, _, _, _, _, hw_used_cap, _, hw_len_b,
    _, _, _, _, _, hwork_m1, _, _, _, hhere_ne_wb, _, _, _, hcnt_ne_wb, _, _⟩
  have hv_max_s2 : rv_s2.v_max = .int .u32 (BitVec.ofNat IntKind.u32.bits mx) := rfl
  unfold vcStmtGen
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  simp only [vcExprR_binary_mk, vcExprR_var_mk, vcVarCont_some, hv_max_s2,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    vcBinary_u32_eq_u32 (show w.len < 2 ^ 32 by omega) (show mx < 2 ^ 32 by omega)]
  vc_split
  · intro hlen_mx_eq
    rw [vcStmtGen_breakStmt_mk]; dsimp only; rw [hkp_brk]; dsimp only [mkPKBlk7, mkPKLoop7]
    rw [exitBlock_table_noop _ _ _ rfl rfl rfl, exitBlock_table_24_3 _ rfl]
    have hTc_mx : Tc ctx.f ctx.codesVal.toNat mx = Tc ctx.f ctx.codesVal.toNat 15 := by
      have _ := (lenAt_eq_iff (f := ctx.f) (n := ctx.codesVal.toNat) (l := mx)
        (by omega) hmx15 (show Tc ctx.f ctx.codesVal.toNat 15 - 1 < Tc ctx.f ctx.codesVal.toNat 15 by omega)).mp
        (by change mxl ctx.f ctx.codesVal.toNat = mx; exact hmx_eq.symm)
      have _ := Tc_mono (f := ctx.f) (n := ctx.codesVal.toNat) hmx15; omega
    have hsym1_T : w.sym + 1 = Tc ctx.f ctx.codesVal.toNat 15 := by rw [hsym1_Tc, hlen_mx_eq, hTc_mx]
    apply p_stage3_post_loop7 userExt ctx fr k hk_ret
      rfl rfl rfl rfl rfl rfl heff_mc (by omega) hr_r0 (by omega)
      hw_2r_used hw_used_cap (fun h0 => (hw_c0 h0).1) hw_c1 hw_c2 (by dsimp only [huffNext, incr']; omega) ⟨hv, hh_mc⟩ htp_mc
    · exact fun hh0 => p_stage3_break_complete ctx fr hst heff_mc htb_eq_mc hsym1_T hcomp_l8 hh0
    · intro hh_nz
      have hnc : ¬ Complete ctx.f ctx.codesVal.toNat := by
        intro hcomp
        have h0 : incr' = 0 := by dsimp only [incr']; rw [hw_huff_eq, hw_len_at]; exact huff_last hcomp hsym1_T.symm
        exact hh_nz (by dsimp only [huffNext]; simp [h0])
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
      exact ⟨hhn1, hno0, hu2, hr1, hlen1, hd0, (hslot0_incomp hnc).of_blocks_eq htb_eq_mc⟩
  · intro hlen_ne_mx
    have hlen_lt_mx : w.len < mx := by
      have : w.len ≤ mx := by rw [hw_len_at, hmx_eq]; exact lenAt_le_mxl hw_sym_lt
      omega
    have hsym1_lt : w.sym + 1 < Tc ctx.f ctx.codesVal.toNat 15 := by
      have _ := (lenAt_eq_iff (f := ctx.f) (n := ctx.codesVal.toNat) (l := mx)
        (by omega) hmx15 (show Tc ctx.f ctx.codesVal.toNat 15 - 1 < Tc ctx.f ctx.codesVal.toNat 15 by omega)).mp
        (by change mxl ctx.f ctx.codesVal.toNat = mx; exact hmx_eq.symm)
      have _ := Tc_mono (f := ctx.f) (n := ctx.codesVal.toNat) (show w.len ≤ mx - 1 by omega); omega
    obtain ⟨hrd_w1, hw1_lt, hfw1⟩ := hwork_m1 (w.sym + 1) hsym1_lt
    let w1 := (wsAux ctx.f ctx.codesVal.toNat 15).getD (w.sym + 1) 0
    let lenNext := lenAt ctx.f ctx.codesVal.toNat (w.sym + 1)
    have hlenNext_b : 1 ≤ lenNext ∧ lenNext ≤ 15 := lenAt_bounds (f := ctx.f) (n := ctx.codesVal.toNat) hsym1_lt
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
      have hdisj_wb_tb : DisjointByteRanges ctx.wb ctx.woff (2 * 288) ctx.tb ctx.toff (4 * ctx.cap) := by
        rcases ctx.hdisj_tb_wb with hne | h1 | h2
        · exact Or.inl hne.symm
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)
      rw [readVal_eq_of_memMutRange_disj_bytes hmut_l8 hwbk hdisj_wb_tb hwinB.1 (inBounds_iff.mp ctx.htb_inB).1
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
    rw [hkp_norm, exitBlock_table_noop _ _ _ rfl rfl rfl]
    exact after_len_upd lenNext hsym1_lt rfl

theorem p_stage3_after_huff_upd {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
        RootSlotExact prog.tags m_l8 ctx.tb ctx.toff ctx.f ctx.codesVal.toNat root w.used w.nextOff w.drop w.low w.curr
          (decide (ctx.typeCode.toNat = 2)) idx) ∧
      (∀ idx, 2 ^ root ≤ idx → idx < w.nextOff →
        SlotValid prog.tags m_l8 ctx.tb ctx.toff root w.used (decide (ctx.typeCode.toNat = 2)) idx) ∧
      (w.drop = root → ∀ offset < 2 ^ w.curr,
        (pre ctx.f ctx.codesVal.toNat root w.sym * 2 ^ w.curr + rev w.curr offset) *
          2 ^ (15 - (root + w.curr)) < canK ctx.f ctx.codesVal.toNat (w.sym + 1) →
        SubSlotExact prog.tags m_l8 ctx.tb ctx.toff ctx.f ctx.codesVal.toNat root w.used w.nextOff w.curr
          (pre ctx.f ctx.codesVal.toNat root w.sym) (decide (ctx.typeCode.toNat = 2)) offset))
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
        v_base := baseV, v_extra := extraV,
        v_match := .int .u32 (BitVec.ofNat IntKind.u32.bits matchV) }
    let incr' := incrLoop w.huff (w.len - 1)
    let huffNext : Nat := if incr' ≠ 0 then (w.huff &&& (incr' - 1)) + incr' else 0
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32)
      (mkPKBlk7 userExt ctx fr k m rv_s2 n)
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { rv_s2 with
          v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits w.sym),
          v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits w.len),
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
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m_l8, os⟩
      ((loop7BodyList prog).drop 9) := by
  intro rv_s2 incr' huffNext
  rcases id hst with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw_sym_lt, _,
    hw_len_at, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw_len_b, _, _, _, _, _, _, _, _, _,
    _, _, _, hcnt_ne_tb, _, hcnt_ne_tp, hcnt_ne_bp⟩
  let remV := rem ctx.f ctx.codesVal.toNat w.sym w.len
  have hblk_sym := (lenAt_eq_iff (f := ctx.f) (n := ctx.codesVal.toNat) hw_len_b.1 hw_len_b.2 hw_sym_lt).mp hw_len_at.symm
  have hrem_eq : remV = Tc ctx.f ctx.codesVal.toNat w.len - w.sym := by
    dsimp only [remV]; unfold rem; dsimp only
    by_cases hle : w.sym ≤ Tc ctx.f ctx.codesVal.toNat (w.len - 1)
    · rw [ite_eq_left hle, show w.sym = Tc ctx.f ctx.codesVal.toNat (w.len - 1) by omega, Tc_succ' hw_len_b.1]
    · rw [ite_eq_right hle, ite_eq_left hblk_sym.2]
  have hrem_pos : 1 ≤ remV := by omega
  have hrem_le : remV ≤ 286 := by have := Tc_le (f := ctx.f) w.len ctx.codesVal.toNat; omega
  have hcnt_sl8 := fr.arraySlice_count heff_l8
  have hcnt_blk8 : ∃ blk, m_l8.blocks fr.countBid = some blk := by
    rcases hcnt_sl8.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have hadd_c := evalPtrAdd_u16 (cfg := zlibPointerConfig) hcnt_sl8 (show w.len ≤ 16 by omega)
  have hrd_c := hcnt_l8 w.len hw_len_b.1 hw_len_b.2
  unfold readU16At at hrd_c
  obtain ⟨m_c, hwr_c, _, hmut_c, hrd_c', hpres_c⟩ :=
    arraySlice_write_u16 hcnt_sl8 (show w.len < 16 by omega) (BitVec.ofNat 16 (remV - 1))
  have hwr_c_i32 : Sem.writeVal m_l8 fr.countBid
      (Int64.ofInt ((0 : Int64).toInt + 2 * (w.len : Int))) (.int .u16)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits ((remV - 1 : Nat) : Int))) = some m_c := by
    rw [writeVal_u16_of_i32, bv16_ofInt_i32_bits_toInt (by omega)]; exact hwr_c
  have heff_mc : fr.eff m_c :=
    heff_l8.step_memMutRange_gen hmut_c (by rcases hcnt_blk8 with ⟨bk, hb⟩; simp [hb]) (Or.inl (Or.inr (Or.inl rfl)))
  have heff_l7_c : LocalEffect m m_c os os
      [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)]
      (fun b => b = fr.hereBid ∨ b = fr.countBid) (fun _ => False) (fun _ => False) :=
    heff_l7_8.step_memMutRange_gen hmut_c (by rcases hcnt_blk8 with ⟨bk, hb⟩; simp [hb]) (Or.inl (Or.inr rfl))
  have hcnt_mc : ∀ l, 1 ≤ l → l ≤ 15 → readU16At prog.tags m_c fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat (w.sym + 1) l) := by
    intro l hl1 hl15
    rw [rem_succ hl1 (by unfold MAXBITS; exact hl15) hw_sym_lt, ← hw_len_at]
    by_cases hll : w.len = l
    · subst hll; rw [ite_eq_left rfl]; exact hrd_c'
    · rw [ite_eq_right hll, Nat.sub_zero]; unfold readU16At
      rw [hpres_c l (by omega) (fun h => hll h.symm)]; exact hcnt_l8 l hl1 hl15
  have hh_mc : StructAt prog.tags m_c fr.hereBid 0 codeCTySchema true hv :=
    hh_l8.of_blocks_eq (hmut_c.2.1 fr.hereBid fr.hhere_ne_count)
  have htp_mc : Sem.readVal prog.tags m_c ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) :=
    (readVal_tpb_of_memMut_ne hmut_c hcnt_ne_tp.symm).trans htp_l8
  have hbp_mc : Sem.readVal prog.tags m_c ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0)) :=
    (readVal_bpb_of_memMut_ne hmut_c hcnt_ne_bp.symm).trans hbp_l8
  have htb_eq_mc : m_c.blocks ctx.tb = m_l8.blocks ctx.tb := hmut_c.2.1 ctx.tb hcnt_ne_tb.symm
  have after_len_upd := p_stage3_after_len_upd userExt ctx fr k hk_ret mn mx root matchV leftVal baseV extraV
    m m1 n w hst hcomp_l8 hhuffNext_lt hhuffNext_step heff_mc heff_l7_c hcnt_mc hh_mc htp_mc hbp_mc htb_eq_mc
  let rest11 := (loop7BodyList prog).drop 11
  have hdrop9_split : (loop7BodyList prog).drop 9 = ((loop7BodyList prog).drop 9).take 2 ++ rest11 := rfl
  rw [hdrop9_split]
  dsimp only [append_eq, loop7BodyList_eq, rawLoop7Stmts, rawInflateTableStmts, inftreesTU_fn_inflate_table,
    inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux, List.append, List.contains,
    List.elem, List.any, List.drop, List.take]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_incDec_mk, vcExprR_incDec_var_mk]
  simp only [vcIncDecVarCont_some, RegEnv.lookup, mkTableRegs_set_sym, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, CTy.isConst,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and]
  rw [vcBinary_u32_add_i32_one (a := w.sym) (by omega)]
  simp only [vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq, true_and]
  vc_bind
  dsimp only [remV] at hrem_pos hrem_le hrd_c hwr_c_i32
  rw [vcStmtListGen_cons_of_ne_nil (drop_loop7_ne_nil prog (by omega)), vcStmtGen_ifStmt_none_mk]
  rw [vcExprR_binary_mk, vcExprR_incDec_paren_mk, vcExprL_paren_mk, vcExprL_index_mk]
  simp only [vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some, vcVarCont_none,
    RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay,
    List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
    vcReadHeapPlace, valAsInt_u32_bits w.len (by omega), hadd_c, vcIncDecPlaceFinish, hcnt_blk8, hrd_c,
    vcBinary_u16_add_neg_one hrem_pos (by omega), hwr_c_i32,
    Sem.ofIntCast, vcBinary_i32_u16_eq_zero (n := rem ctx.f ctx.codesVal.toNat w.sym w.len - 1) (by omega)]
  vc_split
  · intro hrem_z
    exact p_stage3_rem_zero_branch userExt ctx fr k hk_ret mn mx root matchV leftVal baseV extraV
      m m1 n w hst hmut_h heff_mh hmut_l8 hmut_c heff_mc hh_mc htp_mc htb_eq_mc hcomp_l8 hslot0_incomp
      hhuffNext_lt (by omega) after_len_upd _ rfl rfl
  · intro hrem_nz
    have hsym1_Tc : w.sym + 1 < Tc ctx.f ctx.codesVal.toNat w.len := by omega
    have hsym1_lt : w.sym + 1 < Tc ctx.f ctx.codesVal.toNat 15 := Nat.lt_of_lt_of_le hsym1_Tc (Tc_mono hw_len_b.2)
    have hlen1_eq : w.len = lenAt ctx.f ctx.codesVal.toNat (w.sym + 1) :=
      ((lenAt_eq_iff (f := ctx.f) (n := ctx.codesVal.toNat) hw_len_b.1 hw_len_b.2 hsym1_lt).mpr
        ⟨by omega, hsym1_Tc⟩).symm
    exact after_len_upd w.len hsym1_lt hlen1_eq

private theorem p_stage3_incr_branch {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init m_l8 : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx)
    (kB : ContPost) (rv_l8 : TableRegVals) {huff len : Nat}
    (hv_huff : rv_l8.v_huff = .int .u32 (BitVec.ofNat IntKind.u32.bits huff))
    (hhuff_16 : huff < 2 ^ 16) (hlen1 : 1 ≤ len) (hlen15 : len ≤ 15)
    (hafter :
      let incr' := incrLoop huff (len - 1)
      let huffNext := if incr' ≠ 0 then (huff &&& (incr' - 1)) + incr' else 0
      vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
        (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) kB
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
          { rv_l8 with
            v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
            v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits incr'),
            v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huffNext) },
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m_l8, os⟩
        ((loop7BodyList prog).drop 9)) :
    let incr' := incrLoop huff (len - 1)
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) kB
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { rv_l8 with
          v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
          v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits incr') },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m_l8, os⟩
      ((loop7BodyList prog).drop 8) := by
  intro incr'
  have hincr'_14 : incr' ≤ 2 ^ 14 :=
    Nat.le_trans (incrLoop_le (len - 1) huff) (Nat.pow_le_pow_right (by omega) (by omega))
  let huffNext : Nat := if incr' ≠ 0 then (huff &&& (incr' - 1)) + incr' else 0
  let rest9 := (loop7BodyList prog).drop 9
  have hdrop8 : (loop7BodyList prog).drop 8 =
      ((loop7BodyList prog).drop 8).headD .nop :: rest9 := rfl
  rw [hdrop8]
  dsimp only [loop7BodyList_eq, rawLoop7Stmts, rawInflateTableStmts, inftreesTU_fn_inflate_table,
    inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux, List.append, List.contains,
    List.elem, List.any, List.drop, List.headD]
  rw [vcStmtListGen_cons_of_ne_nil (drop_loop7_ne_nil prog (by omega)), vcStmtGen_ifStmt_some_mk]
  simp only [vcExprR_binary_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some, hv_huff,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    Sem.ofIntCast, vcBinary_u32_ne_i32 (a := incr') (by omega) (b := 0) (by omega) (by omega)]
  vc_split
  · intro hinc_nz
    have hinc_ne0 : incr' ≠ 0 := by omega
    have hhn_eq : huffNext = (huff &&& (incr' - 1)) + incr' := ite_eq_left hinc_ne0
    unfold vcStmtGen
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    simp only [vcExprR_binary_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some,
      vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
      RegEnv.lookup, mkTableRegs_set_huff, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
      List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
      Sem.ofIntCast, Sem.assignOpToBin?,
      vcBinary_u32_sub_i32_one (a := incr') (by omega) (by omega),
      vcBinary_u32_bitAnd_u32 (show huff < 2 ^ 32 by omega) (show incr' - 1 < 2 ^ 32 by omega),
      vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
    vc_bind
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    simp only [vcExprR_var_mk, vcVarCont_some, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
      RegEnv.lookup, mkTableRegs_set_huff, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
      List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
      Sem.assignOpToBin?,
      vcBinary_u32_add_u32 (a := huff &&& (incr' - 1)) (b := incr')
        (by have : huff &&& (incr' - 1) ≤ huff := Nat.and_le_left; omega),
      vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
    vc_bind
    rw [exitBlock_table_noop _ _ _ rfl rfl rfl]
    dsimp only at hafter; dsimp only [huffNext, incr'] at hhn_eq ⊢
    rwa [hhn_eq] at hafter
  · intro hinc_z
    have hhn_eq : huffNext = 0 := by dsimp only [huffNext]; simp [show incr' = 0 by omega]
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
    dsimp only at hafter; dsimp only [huffNext, incr'] at hhn_eq ⊢
    rwa [hhn_eq] at hafter

set_option maxHeartbeats 2400000 in
theorem p_stage3_after_here {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    (hst : PStage3StepProps ctx fr mn mx root matchV baseV extraV m m1 n w) :
    let rv_s2 : TableRegVals :=
      { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits mn), v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits mn), v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
        v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits root), v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
        v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits 0), v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits leftVal),
        v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root)), v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ 32 - 1)),
        v_mask := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root - 1)),
        v_next := .ptr ctx.tb ctx.toff, v_base := baseV, v_extra := extraV,
        v_match := .int .u32 (BitVec.ofNat IntKind.u32.bits matchV) }
    let rv_cur : TableRegVals :=
      { rv_s2 with
        v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits w.sym), v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits w.len),
        v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits w.minV), v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits w.curr),
        v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits w.drop), v_left := w.leftV,
        v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits w.used), v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits w.huff),
        v_incr := w.incrV, v_fill := w.fillV, v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits w.low),
        v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * w.nextOff)) }
    ∀ (op val : Nat) (m_h : Mem) (hv : FieldVals),
      MemMutRange m1 m_h fr.hereBid 0 4 → StructAt prog.tags m_h fr.hereBid 0 codeCTySchema true hv →
      hv "op" = some (.int .u8 (BitVec.ofNat 8 op)) →
      hv "bits" = some (.int .u8 (BitVec.ofNat 8 (w.len - w.drop))) →
      hv "val" = some (.int .u16 (BitVec.ofNat 16 val)) →
      op < 256 → val < 65536 → (w.drop = 0 → op = 0 ∨ op &&& 16 ≠ 0 ∨ op &&& 64 ≠ 0) →
      (∀ idx, (w.drop = 0 → idx < 2 ^ root) → (w.drop = root → 2 ^ root ≤ idx) →
        CodeSlotEntryValid (decide (idx < 2 ^ root)) (decide (ctx.typeCode.toNat = 2)) w.used root op (w.len - w.drop) val) →
      vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
        (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) (mkPKBlk7 userExt ctx fr k m rv_s2 n)
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_cur,
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m_h, os⟩
        ((pLoop7BodyList prog).drop 2) := by
  intro rv_s2 rv_cur
  rcases id hst with ⟨_, _, _, hmx15, _, _, _, _, _, hT_pos, hmx_eq, hfits, hcase, _, _, _,
    _, _, _, _, _, _, _, hw_len_at, hw_huff_eq, _, hw_dc_le, hw_len_le, hw_no_used, _, _, _, _,
    hw_drop_cases, heff_l7, hcnt_l7, hhere_l7, _, hw_used_cap, hw_used_1332, hw_len_b, _, _,
    hw_huff_lt, hw_huff_16, heff_m1, _, htp_m1, hbp_m1, hhere_ne_tb, _, hhere_ne_tp, hhere_ne_bp,
    hcnt_ne_tb, _, _, _⟩
  intro op val m_h hv hmut_h hh_m hop_v hbi_v hva_v hop_lt hva_lt hlf_op hvalid_entry
  have hhere_blk_m1 : (m1.blocks fr.hereBid).isSome = true := by
    rcases hhere_l7 with ⟨_, hh0⟩; rcases hh0.cell with ⟨bk, hb, _⟩; simp [hb]
  have heff_mh : fr.eff m_h := heff_m1.step_memMutRange_gen hmut_h hhere_blk_m1 (Or.inl (Or.inl rfl))
  have heff_l7_h := heff_l7.step_memMutRange_gen hmut_h hhere_blk_m1 (Or.inl (Or.inl rfl))
  have htp_mh := (readVal_tpb_of_memMut_ne hmut_h hhere_ne_tp.symm).trans htp_m1
  have hbp_mh := (readVal_bpb_of_memMut_ne hmut_h hhere_ne_bp.symm).trans hbp_m1
  have hcnt_mh : ∀ l, 1 ≤ l → l ≤ 15 →
      readU16At prog.tags m_h fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat w.sym l) := fun l h1 h15 => by
    unfold readU16At; rw [readVal_eq_of_blocks_eq prog.tags (hmut_h.2.1 fr.countBid fr.hhere_ne_count.symm)]
    exact hcnt_l7 l h1 h15
  let rest6 := (loop7BodyList prog).drop 6
  let l8 := pLoop8Ann prog
  rw [pLoop7_drop2_eq prog]
  change vcStmtListGen _ _ _ _ _ _ _ _ (((loop7BodyList prog).drop 2).take 3 ++ (l8 :: rest6))
  dsimp only [append_eq, loop7BodyList_eq, rawLoop7Stmts, rawInflateTableStmts, inftreesTU_fn_inflate_table,
    inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux, List.append, List.contains,
    List.elem, List.any, List.drop, List.take]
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
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [vcExprR_var_mk, vcVarCont_some, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
    RegEnv.lookup, mkTableRegs_set_min, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    Sem.assignOpToBin?, vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
  vc_bind
  have hrest6_ne : rest6 ≠ [] := drop_loop7_ne_nil prog (by omega)
  rw [vcStmtListGen_cons_of_ne_nil hrest6_ne]
  dsimp only [l8, rest6]
  let rv_l8 : TableRegVals :=
    { rv_cur with
      v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ w.curr)),
      v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ (w.len - w.drop))),
      v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ w.curr)) }
  apply p_stage3_loop8 userExt ctx fr _ (rv0 := rv_l8) rfl rfl rfl rfl rfl rfl heff_mh hh_m hop_v hbi_v hva_v
    (by omega) (by omega) (by rcases hw_drop_cases with h | h <;> omega) hw_huff_lt hw_len_b.2
    (by omega) (by have := Nat.two_pow_pos w.curr; omega) hop_lt (by omega) hva_lt htp_mh
  · intro m_l8 hmut_l8 hwr_l8 hpres_l8
    dsimp only
    have htb_blk_mh : (m_h.blocks ctx.tb).isSome = true := by
      rcases (fr.arraySlice_tb heff_mh).blkProps with ⟨bk, hb, _⟩; simp [hb]
    have heff_l8 : fr.eff m_l8 :=
      heff_mh.step_memMutRange_gen hmut_l8 htb_blk_mh (Or.inr (mem_mutRanges_tb (by omega) (by omega)))
    have heff_l7_8 := heff_l7_h.step_memMutRange_gen hmut_l8 htb_blk_mh
      (Or.inr ⟨⟨_, List.mem_cons_self .., rfl⟩,
        fun i h1 h2 => ⟨_, List.mem_cons_self .., rfl, by dsimp only; omega, by dsimp only; omega⟩⟩)
    have hh_l8 := hh_m.of_blocks_eq (hmut_l8.2.1 fr.hereBid hhere_ne_tb)
    have hcnt_l8 : ∀ l, 1 ≤ l → l ≤ 15 →
        readU16At prog.tags m_l8 fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat w.sym l) := fun l h1 h15 => by
      unfold readU16At; rw [readVal_eq_of_blocks_eq prog.tags (hmut_l8.2.1 fr.countBid hcnt_ne_tb)]
      exact hcnt_mh l h1 h15
    have htp_l8 : Sem.readVal prog.tags m_l8 ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) := by
      rcases (fr.typedCell_tpb heff_mh) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
      injection hpt with h1 h2; subst h1 h2
      have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
      rw [hsz8] at htpin; have htpinB := inBounds_iff.mp htpin
      rw [readVal_eq_of_memMutRange_disj_bytes hmut_l8 htpbk ctx.hdisj_tp_tb htpinB.1 (inBounds_iff.mp ctx.htb_inB).1
        (by omega) (by omega) htpinB.1 (Nat.le_refl _) (by rw [hsz8]; exact Nat.le_refl _) htpinB.2]
      exact htp_mh
    have hbp_l8 : Sem.readVal prog.tags m_l8 ctx.bpb ctx.bpo (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 ctx.root0)) := by
      rcases (fr.typedCell_bpb heff_mh) with ⟨_, _, bpbk, hpt, hbpbk, _, hbpin, _⟩
      injection hpt with h1 h2; subst h1 h2
      have hsz4 : sizeofTy prog.tags (.int .u32) = 4 := by rw [sizeofTy_int]; rfl
      rw [hsz4] at hbpin; have hbpinB := inBounds_iff.mp hbpin
      rw [readVal_eq_of_memMutRange_disj_bytes hmut_l8 hbpbk ctx.hdisj_bp_tb hbpinB.1 (inBounds_iff.mp ctx.htb_inB).1
        (by omega) (by omega) hbpinB.1 (Nat.le_refl _) (by rw [hsz4]; exact Nat.le_refl _) hbpinB.2]
      exact hbp_mh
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
      refine ⟨op, w.len - w.drop, val, r0, r1, r2, hop_lt, by omega, hva_lt, hvalid_entry _ ?_ ?_⟩
      · intro hd0; rcases hw_drop_cases with h | h
        · rw [h.2.1, Nat.zero_add]; rw [h.2.2.1] at hwb; exact hwb.1
        · omega
      · intro hdr; rcases hw_drop_cases with h | h; · omega
        · exact Nat.le_trans h.2.1 (Nat.le_add_right _ _)
    have hcomp_l8 := p_stage3_hcomp_l8 ctx fr hst hmut_h heff_mh hmut_l8 hlf_op hwr_l8 hpres_l8 hslot_written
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
      simpa [hno0, hh0, hd0, hr1, hu2] using hslot_written 0 (by rw [hcurr1, hlen1, hd0]; decide)
    let rest8 := (loop7BodyList prog).drop 8
    let l9 := loop9Ann prog
    have hdrop6_split : (loop7BodyList prog).drop 6 =
        ((loop7BodyList prog).drop 6).take 1 ++ (l9 :: rest8) := rfl
    rw [hdrop6_split]
    dsimp only [append_eq, loop7BodyList_eq, rawLoop7Stmts, rawInflateTableStmts, inftreesTU_fn_inflate_table,
      inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux, List.append, List.contains,
      List.elem, List.any, List.drop, List.take]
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
    rw [vcStmtListGen_cons_of_ne_nil (drop_loop7_ne_nil prog (by omega))]
    dsimp only [l9, rest8]
    let rv_l9 : TableRegVals :=
      { rv_l8 with
        v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ (w.len - 1))) }
    apply stage3_loop9 userExt ctx fr _ (rv0 := rv_l9) rfl rfl rfl hw_huff_16 hw_len_b.1 hw_len_b.2
    · dsimp only
      let incr' := incrLoop w.huff (w.len - 1)
      have hincr'_14 : incr' ≤ 2 ^ 14 :=
        Nat.le_trans (incrLoop_le (w.len - 1) w.huff) (Nat.pow_le_pow_right (by omega) (by omega))
      let huffNext : Nat := if incr' ≠ 0 then (w.huff &&& (incr' - 1)) + incr' else 0
      have hhuffNext_lt : huffNext < 2 ^ 16 := by
        dsimp only [huffNext]; split
        · have : w.huff &&& (incr' - 1) ≤ w.huff := Nat.and_le_left
          have h15 : 2 ^ w.len ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) hw_len_b.2; omega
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
      exact p_stage3_incr_branch userExt ctx fr _ rv_l8 rfl hw_huff_16 hw_len_b.1 hw_len_b.2
        (p_stage3_after_huff_upd userExt ctx fr k hk_ret mn mx root matchV leftVal baseV extraV
          m m1 n w hst hmut_h heff_mh hmut_l8 heff_l8 heff_l7_8 hh_l8 hcnt_l8 htp_l8 hbp_l8
          hcomp_l8 hslot0_incomp hhuffNext_lt hhuffNext_step)

private theorem p_stage3_branch2_static {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init m_b : Mem} {os : OSState}
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx)
    {root matchV w_sym bits : Nat} {baseV extraV : Val}
    (heff_mb : fr.eff m_b)
    (hc0_s2 : ctx.typeCode.toNat = 0 → ∃ mx, mx ≤ 7 ∧ 2 ^ root ≤ 128 ∧ matchV = 20)
    (hc1_s2 : ctx.typeCode.toNat = 1 → 2 ^ root ≤ 1332 ∧ matchV = 257 ∧ baseV = .ptr ctx.b_lb 0 ∧ extraV = .ptr ctx.b_le 0)
    (hc2_s2 : ctx.typeCode.toNat = 2 → 2 ^ root ≤ 400 ∧ matchV = 0 ∧ baseV = .ptr ctx.b_db 0 ∧ extraV = .ptr ctx.b_de 0)
    (hws_lt : w_sym < ctx.codesVal.toNat) (hge_m : matchV ≤ w_sym)
    (hb1 : 1 ≤ bits) (hb15 : bits ≤ 15)
    (hbr_cond : ∀ idx, (bits ≤ root → idx < 2 ^ root) → True)
    {drop used : Nat}
    (hbr : ∀ idx, (drop = 0 → idx < 2 ^ root) → (drop = root → 2 ^ root ≤ idx) →
      if decide (idx < 2 ^ root) = true then bits ≤ root else root + bits ≤ 15) :
    let idx := w_sym - matchV
    ∃ (b_ex b_ba : BlockId) (bv_ex bv_ba : BitVec IntKind.u16.bits),
      extraV = .ptr b_ex 0 ∧ baseV = .ptr b_ba 0 ∧
      (∃ blk_ex, m_b.blocks b_ex = some blk_ex ∧ 2 * idx ≤ blk_ex.size) ∧
      (∃ blk_ba, m_b.blocks b_ba = some blk_ba ∧ 2 * idx ≤ blk_ba.size) ∧
      Sem.readVal prog.tags m_b b_ex (Int64.ofNat (2 * idx)) (.int .u16) = some (.int .u16 bv_ex) ∧
      Sem.readVal prog.tags m_b b_ba (Int64.ofNat (2 * idx)) (.int .u16) = some (.int .u16 bv_ba) ∧
      ((BitVec.ofNat 8 bv_ex.toNat).toNat = 0 ∨
       (BitVec.ofNat 8 bv_ex.toNat).toNat &&& 16 ≠ 0 ∨
       (BitVec.ofNat 8 bv_ex.toNat).toNat &&& 64 ≠ 0) ∧
      (∀ i, (drop = 0 → i < 2 ^ root) → (drop = root → 2 ^ root ≤ i) →
        CodeSlotEntryValid (decide (i < 2 ^ root)) (decide (ctx.typeCode.toNat = 2)) used root
          (BitVec.ofNat 8 bv_ex.toNat).toNat bits bv_ba.toNat) := by
  let _ := hbr_cond
  intro idx
  have htc_ne0 : ctx.typeCode.toNat ≠ 0 := by
    intro h0; obtain ⟨_, _, _, hm0⟩ := hc0_s2 h0; have := (ctx.hcodes0 h0).2; omega
  have hle := ctx.htc_le
  rcases (by omega : ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with h1 | h2
  · obtain ⟨_, hm1, hba1, hex1⟩ := hc1_s2 h1
    have hidx29 : idx < 29 := by have := (ctx.hcodes1 h1).2; dsimp only [idx]; omega
    obtain ⟨hb_le, bv_le, hrd_le, hbv_le, _, _⟩ := fr.read_lext heff_mb (show idx < 31 by omega)
    obtain ⟨hb_lb, bv_lb, hrd_lb, hbv_lb, _⟩ := fr.read_lbase heff_mb (show idx < 31 by omega)
    refine ⟨ctx.b_le, ctx.b_lb, bv_le, bv_lb, hex1, hba1,
      ⟨ctx.blk_le, hb_le, by rw [ctx.hsz_le]; omega⟩,
      ⟨ctx.blk_lb, hb_lb, by rw [ctx.hsz_lb]; omega⟩, hrd_le, hrd_lb, ?_, fun i h0 hr => ?_⟩
    · dsimp only [IntKind.bits]; rw [hbv_le]
      exact Or.inr (Or.inl (lbase_lext_entry_valid ⟨idx, hidx29⟩).1)
    · dsimp only [IntKind.bits]; rw [decide_eq_false (show ctx.typeCode.toNat ≠ 2 by omega), hbv_le, hbv_lb]
      exact codeSlotEntryValid_lbase hb1 hb15 (hbr i h0 hr) hidx29
  · obtain ⟨_, hm2, hba2, hex2⟩ := hc2_s2 h2
    have hidx32 : idx < 32 := by have := (ctx.hcodes2 h2).2; dsimp only [idx]; omega
    obtain ⟨hb_de, bv_de, hrd_de, hbv_de, _, _⟩ := fr.read_dext heff_mb hidx32
    obtain ⟨hb_db, bv_db, hrd_db, hbv_db, _⟩ := fr.read_dbase heff_mb hidx32
    refine ⟨ctx.b_de, ctx.b_db, bv_de, bv_db, hex2, hba2,
      ⟨ctx.blk_de, hb_de, by rw [ctx.hsz_de]; omega⟩,
      ⟨ctx.blk_db, hb_db, by rw [ctx.hsz_db]; omega⟩, hrd_de, hrd_db, ?_, fun i h0 hr => ?_⟩
    · dsimp only [IntKind.bits]; rw [hbv_de]
      rcases dbase_dext_entry_valid ⟨idx, hidx32⟩ with ⟨h16, _⟩ | ⟨_, h64⟩
      · exact Or.inr (Or.inl h16)
      · exact Or.inr (Or.inr h64)
    · dsimp only [IntKind.bits]; rw [decide_eq_true h2, hbv_de, hbv_db]
      exact codeSlotEntryValid_dbase hb1 hb15 (hbr i h0 hr) hidx32

private theorem vcBinary_add_32_64 {cfg tags m} :
    vcBinary cfg tags m .add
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
  change K (.int .i32 (BitVec.ofInt 32 32 + BitVec.ofInt 32 64)) (.int .i32) ↔ _; rw [h5]

private theorem p_stage3_here_nonlit_branch {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx)
    (mn mx root matchV : Nat) (leftVal : Int) (baseV extraV : Val)
    (m m1 m_b : Mem) (n : Nat) (w : Loop7Wit)
    (hst : PStage3StepProps ctx fr mn mx root matchV baseV extraV m m1 n w)
    {hereVals_b : FieldVals} {kB : ContPost}
    (hh_b : StructAt prog.tags m_b fr.hereBid 0 codeCTySchema true hereVals_b)
    (hbi_b : hereVals_b "bits" = some (.int .u8 (BitVec.ofNat IntKind.u8.bits (w.len - w.drop))))
    (hmut_b0 : MemMutRange m1 m_b fr.hereBid 0 4)
    (heff_mb : fr.eff m_b)
    (hbr_cond : ∀ idx, (w.drop = 0 → idx < 2 ^ root) → (w.drop = root → 2 ^ root ≤ idx) →
      if decide (idx < 2 ^ root) = true then w.len - w.drop ≤ root else root + (w.len - w.drop) ≤ 15)
    (after_here : ∀ (op val : Nat) (m_h : Mem) (hv : FieldVals),
      MemMutRange m1 m_h fr.hereBid 0 4 →
      StructAt prog.tags m_h fr.hereBid 0 codeCTySchema true hv →
      hv "op" = some (.int .u8 (BitVec.ofNat 8 op)) →
      hv "bits" = some (.int .u8 (BitVec.ofNat 8 (w.len - w.drop))) →
      hv "val" = some (.int .u16 (BitVec.ofNat 16 val)) →
      op < 256 → val < 65536 →
      (w.drop = 0 → op = 0 ∨ op &&& 16 ≠ 0 ∨ op &&& 64 ≠ 0) →
      (∀ idx, (w.drop = 0 → idx < 2 ^ root) → (w.drop = root → 2 ^ root ≤ idx) →
        CodeSlotEntryValid (decide (idx < 2 ^ root)) (decide (ctx.typeCode.toNat = 2)) w.used root op (w.len - w.drop) val) →
      vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
        (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) kB
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
          { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits w.len), v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits w.sym),
            v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits w.minV), v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
            v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits root), v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits w.curr),
            v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits w.drop), v_left := w.leftV,
            v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits w.used), v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits w.huff),
            v_incr := w.incrV, v_fill := w.fillV, v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits w.low),
            v_mask := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root - 1)),
            v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * w.nextOff)),
            v_base := baseV, v_extra := extraV, v_match := .int .u32 (BitVec.ofNat IntKind.u32.bits matchV) },
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m_h, os⟩
        ((pLoop7BodyList prog).drop 2)) :
    let rv_s2 : TableRegVals :=
      { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits mn), v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits mn), v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
        v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits root), v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits root),
        v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits 0), v_left := .int .i32 (BitVec.ofInt IntKind.i32.bits leftVal),
        v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root)), v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
        v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ 32 - 1)),
        v_mask := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ root - 1)),
        v_next := .ptr ctx.tb ctx.toff, v_base := baseV, v_extra := extraV,
        v_match := .int .u32 (BitVec.ofNat IntKind.u32.bits matchV) }
    let rv_cur : TableRegVals :=
      { rv_s2 with
        v_sym := .int .u32 (BitVec.ofNat IntKind.u32.bits w.sym), v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits w.len),
        v_min := .int .u32 (BitVec.ofNat IntKind.u32.bits w.minV), v_curr := .int .u32 (BitVec.ofNat IntKind.u32.bits w.curr),
        v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits w.drop), v_left := w.leftV,
        v_used := .int .u32 (BitVec.ofNat IntKind.u32.bits w.used), v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits w.huff),
        v_incr := w.incrV, v_fill := w.fillV, v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits w.low),
        v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * w.nextOff)) }
    ∀ (kp : ContPost),
      kp.normal = (fun s1 =>
        vcStmtListGen true prog zlibPointerConfig
          (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
          (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) kB s1 ((pLoop7BodyList prog).drop 2)) →
    vcStmtGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) kp
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_cur,
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m_b, os⟩
      (AnnStmt.ifStmt (CExpr.binary BinOp.ge ((CExpr.var "work").index (CExpr.var "sym")) (CExpr.var "match"))
        (AnnStmt.block
          [AnnStmt.expr (CExpr.assign AssignOp.eq ((CExpr.var "here").member "op")
              (CExpr.cast (CTy.int IntKind.u8)
                ((CExpr.var "extra").index (CExpr.binary BinOp.sub ((CExpr.var "work").index (CExpr.var "sym")) (CExpr.var "match"))).paren)),
           AnnStmt.expr (CExpr.assign AssignOp.eq ((CExpr.var "here").member "val")
              ((CExpr.var "base").index (CExpr.binary BinOp.sub ((CExpr.var "work").index (CExpr.var "sym")) (CExpr.var "match"))))])
        (some (AnnStmt.block
          [AnnStmt.expr (CExpr.assign AssignOp.eq ((CExpr.var "here").member "op")
              (CExpr.cast (CTy.int IntKind.u8) (CExpr.binary BinOp.add (CExpr.lit 32) (CExpr.lit 64)).paren)),
           AnnStmt.expr (CExpr.assign AssignOp.eq ((CExpr.var "here").member "val") (CExpr.lit 0))]))) := by
  intro rv_s2 rv_cur kp hkp_norm
  rcases id hst with ⟨_, _, _, hmx15, _, _, hc0_s2, hc1_s2, hc2_s2, _, _, _, _, _, _, _, _,
    hmatch_lt, _, _, _, hw_sym_lt, _, _, _, _, hw_dc_le, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hw_ld_pos, _, _, _, hwork_m1, _, _, _, hhere_ne_wb, _, _, _, _, _, _⟩
  have hhh_blk_b : ∃ blk, m_b.blocks fr.hereBid = some blk := by rcases hh_b.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have hfl_op : fieldLayout? prog.tags codeCTy "op" = some (0, .int .u8) :=
    hh_b.layoutOK.fieldLayoutSome ⟨"op", 0, .int .u8, 1, 1⟩ (by simp [codeCTySchema, codeSchema])
  have hfl_va : fieldLayout? prog.tags codeCTy "val" = some (2, .int .u16) :=
    hh_b.layoutOK.fieldLayoutSome ⟨"val", 2, .int .u16, 2, 2⟩ (by simp [codeCTySchema, codeSchema])
  obtain ⟨hrd_ws, hws_lt, _⟩ := hwork_m1 w.sym hw_sym_lt
  let w_sym := (wsAux ctx.f ctx.codesVal.toNat 15).getD w.sym 0
  have hwb_slb := fr.arraySlice_wb heff_mb
  have hwb_blkb : ∃ blk, m_b.blocks ctx.wb = some blk := by rcases hwb_slb.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have hadd_ws := evalPtrAdd_u16 (cfg := zlibPointerConfig) hwb_slb (show w.sym ≤ 288 by omega)
  have hrd_ws_b : Sem.readVal prog.tags m_b ctx.wb
      (Int64.ofInt (ctx.woff.toInt + 2 * (w.sym : Int))) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 w_sym)) := by
    rw [readVal_eq_of_blocks_eq prog.tags (hmut_b0.2.1 ctx.wb hhere_ne_wb.symm)]; exact hrd_ws
  have hv_match_s2 : rv_s2.v_match = .int .u32 (BitVec.ofNat IntKind.u32.bits matchV) := rfl
  have hv_extra_s2 : rv_s2.v_extra = extraV := rfl
  have hv_base_s2 : rv_s2.v_base = baseV := rfl
  rw [vcStmtGen_ifStmt_some_mk]
  simp only [vcExprR_binary_mk, vcExprR_index_mk, vcExprR_var_mk, vcVarCont_some, rv_cur, hv_match_s2,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay,
    List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
    vcReadHeapPlace, isNonAggRvalTy, valAsInt_u32_bits w.sym (by omega), hadd_ws, hwb_blkb, hrd_ws_b,
    vcBinary_u16_ge_u32 (a := w_sym) (b := matchV) (by omega) hmatch_lt]
  vc_split
  · intro hge_m
    obtain ⟨b_ex, b_ba, bv_ex, bv_ba, hex_eq, hba_eq,
      ⟨blk_ex, hb_ex, hsz_ex⟩, ⟨blk_ba, hb_ba, hsz_ba⟩, hrd_ex, hrd_ba, hlf_st, hvalid_st⟩ :=
      p_stage3_branch2_static ctx fr heff_mb
        (fun h0 => ⟨mx, hc0_s2 h0⟩) hc1_s2 hc2_s2 hws_lt hge_m hw_ld_pos (by omega)
        (fun _ _ => trivial) (used := w.used) hbr_cond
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
    have heff_mo := heff_mb.step_memMutRange_gen hmut_o (by rcases hhh_blk_b with ⟨bk, hb⟩; simp [hb]) (Or.inl (Or.inl rfl))
    have hwb_slo := fr.arraySlice_wb heff_mo
    have hwb_blko : ∃ blk, m_o.blocks ctx.wb = some blk := by rcases hwb_slo.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    have hadd_wso := evalPtrAdd_u16 (cfg := zlibPointerConfig) hwb_slo (show w.sym ≤ 288 by omega)
    have hrd_ws_o : Sem.readVal prog.tags m_o ctx.wb
        (Int64.ofInt (ctx.woff.toInt + 2 * (w.sym : Int))) (.int .u16) = some (.int .u16 (BitVec.ofNat 16 w_sym)) := by
      rw [readVal_eq_of_blocks_eq prog.tags (hmut_o.2.1 ctx.wb hhere_ne_wb.symm)]; exact hrd_ws_b
    have hba_ne_here : b_ba ≠ fr.hereBid := by
      intro heq; subst heq
      have _ : ctx.typeCode.toNat ≠ 0 := fun h0 => by have := (hc0_s2 h0).2.2; have := (ctx.hcodes0 h0).2; omega
      have := ctx.htc_le
      rcases (by omega : ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with h1 | h2
      · rw [(hc1_s2 h1).2.2.1] at hba_eq; injection hba_eq with h _
        exact fr.not_stk_of_init_some (ctx.m_init_ro_static ctx.hm0_lb (by rw [ctx.hsz_lb]; omega)) (Or.inl h)
      · rw [(hc2_s2 h2).2.2.1] at hba_eq; injection hba_eq with h _
        exact fr.not_stk_of_init_some (ctx.m_init_ro_static ctx.hm0_db (by rw [ctx.hsz_db]; omega)) (Or.inl h)
    have hb_ba_o : m_o.blocks b_ba = some blk_ba := (hmut_o.2.1 b_ba hba_ne_here).trans hb_ba
    have hrd_ba_o : Sem.readVal prog.tags m_o b_ba (Int64.ofNat (2 * (w_sym - matchV))) (.int .u16) = some (.int .u16 bv_ba) := by
      rw [readVal_eq_of_blocks_eq prog.tags (hmut_o.2.1 b_ba hba_ne_here)]; exact hrd_ba
    have hadd_ex := evalPtrAdd_const_u16 (cfg := zlibPointerConfig) (tags := prog.tags) hb_ex hsz_ex
    have hadd_ba := evalPtrAdd_const_u16 (cfg := zlibPointerConfig) (tags := prog.tags) hb_ba_o hsz_ba
    dsimp only [w_sym] at hws_lt hge_m hrd_ws_b hrd_ws_o hrd_ex hrd_ba_o hadd_ex hadd_ba
    dsimp only at hwr_o hwr_v; unfold vcStmtGen
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
    simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_index_mk,
      vcExprR_binary_mk, vcExprR_var_mk, vcVarCont_some, hv_extra_s2, hex_eq,
      RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_op, isAggTy, isScalarPlaceTy,
      CTy.unqual, CTy.decay, ne_eq, reduceCtorEq, not_false_eq_true, vcReadHeapPlace, isNonAggRvalTy,
      valAsInt_u32_bits w.sym (by omega), hadd_ws, hwb_blkb, hrd_ws_b,
      vcBinary_u16_sub_u32 hge_m (by omega),
      valAsInt_u32_bits ((wsAux ctx.f ctx.codesVal.toNat 15).getD w.sym 0 - matchV) (by omega),
      hadd_ex, hb_ex, Option.some.injEq, exists_eq', readVal_u16_of_const_u16, hrd_ex,
      vcCast_int, vcPureCast_u8_of_u16_bv, vcPureCast_u8_of_u8,
      vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, hhh_blk_b,
      List.not_mem_nil, false_implies, forall_const, true_and]
    simp only [val_u8_ofNat_eq] at hwr_o; rw [hwr_o]; dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
    simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_index_mk, vcExprR_binary_mk,
      vcExprR_var_mk, vcVarCont_some, hv_base_s2, hba_eq,
      RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_va, isAggTy, isScalarPlaceTy,
      CTy.unqual, CTy.decay, ne_eq, reduceCtorEq, not_false_eq_true, vcReadHeapPlace, isNonAggRvalTy,
      valAsInt_u32_bits w.sym (by omega), hadd_wso, hwb_blko, hrd_ws_o,
      vcBinary_u16_sub_u32 hge_m (by omega),
      valAsInt_u32_bits ((wsAux ctx.f ctx.codesVal.toNat 15).getD w.sym 0 - matchV) (by omega),
      hadd_ba, hb_ba_o, Option.some.injEq, exists_eq', readVal_u16_of_const_u16, hrd_ba_o,
      vcAssignPlaceFinish, Sem.assignOpToBin?, vcCast_int, vcPureCast_u16_of_u16,
      valScalarTyped_u16_eq, hhh_blk_o, List.not_mem_nil, false_implies, forall_const, true_and]
    rw [hwr_v]; dsimp only; rw [hkp_norm, exitBlock_table_noop _ _ _ rfl rfl rfl]
    dsimp only; rw [← hex_eq, ← hba_eq]
    exact after_here opNat bv_ba.toNat m_v _ hmut_ov hh_v
      (by simp [FieldVals.set, hop_bv]) (by simp [FieldVals.set, hbi_b, val_u8_ofNat_eq])
      (by
        have h16 : Val.int .u16 bv_ba = Val.int .u16 (BitVec.ofNat 16 bv_ba.toNat) := by
          rw [val_u16_ofNat_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        simp [FieldVals.set, h16])
      (BitVec.isLt (BitVec.ofNat 8 bv_ex.toNat)) (BitVec.isLt bv_ba) (fun _ => hlf_st) hvalid_st
  · intro _
    obtain ⟨m_o, hwr_o, hh_o, hmut_o⟩ := hh_b.writeField_some (fld := "op")
      (fd := ⟨"op", 0, .int .u8, 1, 1⟩) rfl rfl ⟨BitVec.ofNat 8 96, rfl⟩
    obtain ⟨m_v, hwr_v, hh_v, hmut_v⟩ := hh_o.writeField_some (fld := "val")
      (fd := ⟨"val", 2, .int .u16, 2, 2⟩) rfl rfl ⟨BitVec.ofNat 16 0, rfl⟩
    have hmut_ov : MemMutRange m1 m_v fr.hereBid 0 4 := by
      dsimp only at hmut_o hmut_v; have h0i : (0 : Int64).toInt = 0 := rfl; rw [h0i] at hmut_o hmut_v
      exact (hmut_b0.trans (hmut_o.widen (by omega) (by omega))).trans (hmut_v.widen (by omega) (by omega))
    have hhh_blk_o : ∃ blk, m_o.blocks fr.hereBid = some blk := by rcases hh_o.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    dsimp only at hwr_o hwr_v; unfold vcStmtGen
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
    simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_paren_mk,
      vcExprR_binary_mk, vcExprR_lit_mk, RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_op, isAggTy, CTy.unqual,
      Sem.ofIntCast, vcBinary_add_32_64, vcCast_int,
      show vcPureCast? (.int .u8) (.int .i32 (BitVec.ofInt IntKind.i32.bits 96)) =
        some (.int .u8 (BitVec.ofNat IntKind.u8.bits 96)) from rfl,
      vcPureCast_u8_of_u8, vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, hhh_blk_b,
      List.not_mem_nil, false_implies, forall_const, true_and]
    simp only [val_u8_ofNat_eq] at hwr_o; rw [hwr_o]; dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
    simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_lit_mk,
      RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_va, isAggTy, CTy.unqual,
      Sem.ofIntCast, vcAssignPlaceFinish, Sem.assignOpToBin?, vcCast_int,
      show vcPureCast? (.int .u16) (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) =
        some (.int .u16 (BitVec.ofNat IntKind.u16.bits 0)) from rfl,
      valScalarTyped_u16_eq, hhh_blk_o, List.not_mem_nil, false_implies, forall_const, true_and]
    simp only [val_u16_ofNat_eq] at hwr_v; rw [hwr_v]; dsimp only; rw [hkp_norm, exitBlock_table_noop _ _ _ rfl rfl rfl]
    exact after_here 96 0 m_v _ hmut_ov hh_v
      (by simp [FieldVals.set]) (by simp [FieldVals.set, hbi_b, val_u8_ofNat_eq]) (by simp [FieldVals.set])
      (by omega) (by omega) (fun _ => Or.inr (Or.inr (by decide)))
      (fun idx h0 hr => codeSlotEntryValid_eob hw_ld_pos (by omega) (hbr_cond idx h0 hr))

theorem p_stage3_here_branches {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    (hst : PStage3StepProps ctx fr mn mx root matchV baseV extraV m m1 n w) :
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
        v_incr := w.incrV, v_fill := w.fillV,
        v_low := .int .u32 (BitVec.ofNat IntKind.u32.bits w.low),
        v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * w.nextOff)) }
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32)
      (mkPKBlk7 userExt ctx fr k m rv_s2 n)
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_cur,
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m1, os⟩
      (pLoop7BodyList prog) := by
  intro rv_s2 rv_cur
  rcases id hst with ⟨_, _, _, hmx15, _, _, hc0_s2, hc1_s2, hc2_s2, _, _, _, _, _, _, _, _,
    hmatch_lt, _, _, _, hw_sym_lt, _, _, _, _, hw_dc_le, hw_len_le, _, _, _, _, _, hw_drop_cases,
    _, _, hhere_l7, _, _, _, hw_len_b, _, hw_ld_pos, _, _, heff_m1, hwork_m1, _, _, _,
    hhere_ne_wb, _, _, _, _, _, _⟩
  have after_here := p_stage3_after_here userExt ctx fr k hk_ret mn mx root matchV leftVal baseV extraV m m1 n w hst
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
    rcases hw_drop_cases with ⟨hd0, _, _, _, _, _⟩ | ⟨hdr, _, _, _, _, _, _, _, _, _⟩
    · simp only [decide_eq_true (h0 hd0), ↓reduceIte]; omega
    · simp only [decide_eq_false (show ¬ idx < 2 ^ root by have := hr hdr; omega), Bool.false_eq_true, ↓reduceIte]; omega
  let rest2 := (pLoop7BodyList prog).drop 2
  have hrest2_ne : rest2 ≠ [] := drop_pLoop7_ne_nil prog (by omega)
  have hstep_split : pLoop7BodyList prog =
      (loop7BodyList prog).take 2 ++ rest2 := by
    rw [← pLoop7_take2_eq]; exact (List.take_append_drop 2 _).symm
  rw [hstep_split]
  dsimp only [append_eq, loop7BodyList_eq, rawLoop7Stmts, rawInflateTableStmts, inftreesTU_fn_inflate_table,
    inflateTableAnnCfg, annotateCStmtAux, annotateCStmtListAux, List.append, List.contains,
    List.elem, List.any, List.take, List.drop]
  have hv_match_s2 : rv_s2.v_match = .int .u32 (BitVec.ofNat IntKind.u32.bits matchV) := rfl
  have hv_extra_s2 : rv_s2.v_extra = extraV := rfl
  have hv_base_s2 : rv_s2.v_base = baseV := rfl
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
  simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk,
    vcExprR_var_mk, vcVarCont_some, rv_cur,
    RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_bi, isAggTy, isScalarPlaceTy,
    CTy.unqual, CTy.decay, ne_eq, reduceCtorEq, not_false_eq_true,
    vcBinary_u32_sub_u32 (show w.drop ≤ w.len by rcases hw_drop_cases with h | h <;> omega) (by omega),
    vcCast_int, vcPureCast_u8_of_u32 (n := w.len - w.drop) (by omega), vcPureCast_u8_of_u8,
    vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, hhere_blk0,
    List.not_mem_nil, false_implies, forall_const, true_and]
  simp only [val_u8_ofNat_eq] at hwr_b; rw [hwr_b]; dsimp only
  rw [vcStmtListGen_cons_of_ne_nil hrest2_ne, vcStmtGen_ifStmt_some_mk]
  simp only [vcExprR_binary_mk, vcExprR_index_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some,
    hv_match_s2,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay,
    List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
    vcReadHeapPlace, isNonAggRvalTy,
    valAsInt_u32_bits w.sym (by omega), hadd_ws, hwb_blkb, hrd_ws_b, Sem.ofIntCast,
    vcBinary_u16_add_u32_one (v := w_sym) (by omega),
    vcBinary_u32_lt_u32 (show w_sym + 1 < 2 ^ 32 by omega) hmatch_lt]
  vc_split
  · intro hlt_m
    have htc_ne2 : ctx.typeCode.toNat ≠ 2 := fun h2 => by have := (hc2_s2 h2).2.1; omega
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
    have heff_mo := heff_mb.step_memMutRange_gen hmut_o (by rcases hhh_blk_b with ⟨bk, hb⟩; simp [hb]) (Or.inl (Or.inl rfl))
    have hwb_slo := fr.arraySlice_wb heff_mo
    have hwb_blko : ∃ blk, m_o.blocks ctx.wb = some blk := by rcases hwb_slo.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    have hadd_wso := evalPtrAdd_u16 (cfg := zlibPointerConfig) hwb_slo (show w.sym ≤ 288 by omega)
    have hrd_ws_o : Sem.readVal prog.tags m_o ctx.wb
        (Int64.ofInt (ctx.woff.toInt + 2 * (w.sym : Int))) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 w_sym)) := by
      rw [readVal_eq_of_blocks_eq prog.tags (hmut_o.2.1 ctx.wb hhere_ne_wb.symm)]; exact hrd_ws_b
    unfold vcStmtGen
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
    dsimp only at hwr_o hwr_v; simp only [val_u8_ofNat_eq] at hwr_o; simp only [val_u16_ofNat_eq] at hwr_v
    rw [hwr_o]; dsimp only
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
      (by omega) (by omega) (fun _ => Or.inl rfl)
      (fun idx h0 hr => by
        rw [decide_eq_false htc_ne2]
        exact codeSlotEntryValid_literal hw_ld_pos (by omega) (hbr_cond idx h0 hr) hw_le258)
  · intro _
    exact p_stage3_here_nonlit_branch userExt ctx fr mn mx root matchV leftVal baseV extraV
      m m1 m_b n w hst hh_b (by simp [FieldVals.set, IntKind.bits]) hmut_b0 heff_mb hbr_cond after_here _ rfl

/-! ## 2. Stage 3 Main Loop 7 VC (`p_stage3_vc`) -/

private theorem p_stage3_mk_stepProps {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init m m1 : Mem} {os : OSState}
    (ctx : TableCtx prog gEnv m0 os0 m_init os) (fr : TableFrame ctx)
    {mn mx root matchV n : Nat} {baseV extraV : Val} {w : Loop7Wit}
    (heff_s2 : fr.eff m)
    (hmn1 : 1 ≤ mn) (hmn_r : mn ≤ root) (hr_mx : root ≤ mx) (hmx15 : mx ≤ 15)
    (hr_r0 : root ≤ ctx.root0) (hr_clamp : root = clampRoot ctx.root0 mn mx)
    (hc0_s2 : ctx.typeCode.toNat = 0 → mx ≤ 7 ∧ 2 ^ root ≤ 128 ∧ matchV = 20)
    (hc1_s2 : ctx.typeCode.toNat = 1 → 2 ^ root ≤ 1332 ∧ matchV = 257 ∧ baseV = .ptr ctx.b_lb 0 ∧ extraV = .ptr ctx.b_le 0)
    (hc2_s2 : ctx.typeCode.toNat = 2 → 2 ^ root ≤ 400 ∧ matchV = 0 ∧ baseV = .ptr ctx.b_db 0 ∧ extraV = .ptr ctx.b_de 0)
    (hT_pos : 0 < Tc ctx.f ctx.codesVal.toNat 15) (hmx_eq : mx = mxl ctx.f ctx.codesVal.toNat)
    (hfits : Fits ctx.f ctx.codesVal.toNat)
    (hcase : Complete ctx.f ctx.codesVal.toNat ∨ (ctx.typeCode.toNat ≠ 0 ∧ mx = 1))
    (hwork_s2 : ∀ i < Tc ctx.f ctx.codesVal.toNat 15,
      let wv := (wsAux ctx.f ctx.codesVal.toNat 15).getD i 0
      readU16At prog.tags m ctx.wb ctx.woff i wv ∧ wv < ctx.codesVal.toNat ∧ ctx.f wv = lenAt ctx.f ctx.codesVal.toNat i)
    (htp_s2 : Sem.readVal prog.tags m ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (hbp_s2 : Sem.readVal prog.tags m ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0)))
    (hf_m : lenFn prog.tags m ctx.lb ctx.loff ctx.codesVal.toNat = ctx.f)
    (hwr15 : w.root ≤ 15) (hwmx15 : w.maxV ≤ 15)
    (hw_sym_lt : w.sym < Tc ctx.f ctx.codesVal.toNat 15) (hn_eq : n = 288 - w.sym)
    (hw_len_at : w.len = lenAt ctx.f ctx.codesVal.toNat w.sym)
    (hw_huff_eq : w.huff = rev w.len (Math.Inftrees.val ctx.f ctx.codesVal.toNat w.sym))
    (hw_curr1 : 1 ≤ w.curr) (hw_dc_le : w.drop + w.curr ≤ mx) (hw_len_le : w.len ≤ w.drop + w.curr)
    (hw_no_used : w.nextOff + 2 ^ w.curr = w.used) (hw_2r_used : 2 ^ root ≤ w.used)
    (hw_c0 : ctx.typeCode.toNat = 0 → w.used ≤ 128 ∧ w.used ≤ 2 ^ root + w.subtables * 2 ^ (mx - root) ∧
      (w.drop = 0 → w.subtables = 0) ∧
      (w.drop = root → 1 ≤ w.subtables ∧ 2 * (w.subtables - 1) ≤ w.grpStart ∧
        w.grpStart ≤ w.sym ∧ w.grpStart + 1 < Tc ctx.f ctx.codesVal.toNat 15 ∧
        pre ctx.f ctx.codesVal.toNat root (w.grpStart + 1) = pre ctx.f ctx.codesVal.toNat root w.grpStart ∧
        pre ctx.f ctx.codesVal.toNat root w.sym = pre ctx.f ctx.codesVal.toNat root w.grpStart))
    (hw_c1 : ctx.typeCode.toNat = 1 → w.used ≤ 1332) (hw_c2 : ctx.typeCode.toNat = 2 → w.used ≤ 400)
    (hw_drop_cases : (w.drop = 0 ∧ w.nextOff = 0 ∧ w.curr = root ∧ w.low = 2 ^ 32 - 1 ∧ w.len ≤ root ∧ w.used = 2 ^ root) ∨
      (w.drop = root ∧ 2 ^ root ≤ w.nextOff ∧ root < w.len ∧
       w.low = w.huff % 2 ^ root ∧ w.low = rev root (pre ctx.f ctx.codesVal.toNat root w.sym) ∧
       w.curr = currOf ctx.f ctx.codesVal.toNat root w.grpStart ∧ w.grpStart ≤ w.sym ∧
       pre ctx.f ctx.codesVal.toNat root w.sym = pre ctx.f ctx.codesVal.toNat root w.grpStart ∧
       root < lenAt ctx.f ctx.codesVal.toNat w.grpStart ∧
       Math.Inftrees.val ctx.f ctx.codesVal.toNat w.grpStart % 2 ^ (lenAt ctx.f ctx.codesVal.toNat w.grpStart - root) = 0))
    (heff_l7 : LocalEffect m m1 os os
      [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)]
      (fun b => b = fr.hereBid ∨ b = fr.countBid) (fun _ => False) (fun _ => False))
    (hcnt_l7 : ∀ l, 1 ≤ l → l ≤ 15 → readU16At prog.tags m1 fr.countBid 0 l (rem ctx.f ctx.codesVal.toNat w.sym l))
    (hhere_l7 : ∃ hereVals, StructAt prog.tags m1 fr.hereBid 0 codeCTySchema true hereVals)
    (hcomp_l7 : Complete ctx.f ctx.codesVal.toNat →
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
          (pre ctx.f ctx.codesVal.toNat root w.sym) (decide (ctx.typeCode.toNat = 2)) offset)) :
    PStage3StepProps ctx fr mn mx root matchV baseV extraV m m1 n w := by
  have hcodesB := ctx.codes_bounds
  have hT_le : Tc ctx.f ctx.codesVal.toNat 15 ≤ ctx.codesVal.toNat := Tc_le (f := ctx.f) 15 ctx.codesVal.toNat
  have hpow_r_le : 2 ^ root ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_r_pos : 1 ≤ 2 ^ root := Nat.two_pow_pos root
  have hmatch_lt : matchV < 2 ^ 32 := by
    have := ctx.htc_le
    rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with h0 | h1 | h2
    · have := (hc0_s2 h0).2.2; omega
    · have := (hc1_s2 h1).2.1; omega
    · have := (hc2_s2 h2).2.1; omega
  have hw_used_cap : w.used ≤ ctx.cap := by
    have hle := ctx.htc_le; have hmin := ctx.hcap_min
    rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with h0 | h1 | h2
    · have := (hw_c0 h0).1; rw [h0] at hmin; simp only [inflateTableMinCap] at hmin; omega
    · have := hw_c1 h1; rw [h1] at hmin; simp only [inflateTableMinCap] at hmin; omega
    · have := hw_c2 h2; rw [h2] at hmin; simp only [inflateTableMinCap] at hmin; omega
  have hw_used_1332 : w.used ≤ 1332 := by
    have hle := ctx.htc_le
    rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with h0 | h1 | h2
    · have := (hw_c0 h0).1; omega
    · exact hw_c1 h1
    · have := hw_c2 h2; omega
  have hw_len_b : 1 ≤ w.len ∧ w.len ≤ 15 := by
    rw [hw_len_at]; exact lenAt_bounds (f := ctx.f) (n := ctx.codesVal.toNat) hw_sym_lt
  have hw_drop_cases' : w.drop = 0 ∨ w.drop = root := by
    rcases hw_drop_cases with h | h; exact Or.inl h.1; exact Or.inr h.1
  have hw_ld_pos : 1 ≤ w.len - w.drop := by rcases hw_drop_cases with h | h <;> omega
  have hw_huff_lt : w.huff < 2 ^ w.len := by rw [hw_huff_eq]; exact rev_lt _ _
  have hw_huff_16 : w.huff < 2 ^ 16 := Nat.lt_of_lt_of_le hw_huff_lt (Nat.pow_le_pow_right (by omega) (by omega))
  have heff_m1 : fr.eff m1 := by
    have ht := (heff_s2.trans heff_l7).mono
      (mr2 := ctx.mutRanges) (mb2 := fr.stkSet) (a2 := fun _ => False)
      (fun b i hi => by
        rcases inMutRanges_append.mp hi with h | ⟨r, hr, rfl, h1, h2⟩
        · exact h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only at h1 h2 ⊢
          exact (mem_mutRanges_tb (Nat.le_refl _) (by omega)).2 i h1 h2)
      (fun b hb => by
        rcases touchesBlock_append.mp hb with h | ⟨r, hr, hrb⟩
        · exact h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only at hrb; rw [← hrb]
          exact (mem_mutRanges_tb (Nat.le_refl _) (Nat.le_add_right _ _)).1)
      (fun b hb => by
        rcases hb with h | (rfl | rfl) | ⟨_, hf⟩
        · exact h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact False.elim hf)
      (fun _ h => by rcases h with ⟨hf, _⟩ | hf <;> exact False.elim hf)
    simpa only [false_and, false_or] using ht
  have hwork_m1 : ∀ i < Tc ctx.f ctx.codesVal.toNat 15,
      let wv := (wsAux ctx.f ctx.codesVal.toNat 15).getD i 0
      readU16At prog.tags m1 ctx.wb ctx.woff i wv ∧ wv < ctx.codesVal.toNat ∧ ctx.f wv = lenAt ctx.f ctx.codesVal.toNat i := by
    intro i hi; obtain ⟨hrd, hlt, hfw⟩ := hwork_s2 i hi; refine ⟨?_, hlt, hfw⟩
    unfold readU16At at hrd ⊢
    rcases (fr.arraySlice_wb heff_s2).blkProps with ⟨wbk, hwbk, _, hwin, _⟩
    have hsz2 : sizeofTy prog.tags (.int .u16) = 2 := by rw [sizeofTy_int]; rfl
    rw [hsz2, Nat.mul_comm] at hwin; have hwinB := inBounds_iff.mp hwin
    have hszlt := wbk.sizeLt; rw [ptrDiffLimit_val] at hszlt
    have ho : (Int64.ofInt (ctx.woff.toInt + 2 * (i : Int))).toInt = ctx.woff.toInt + 2 * (i : Int) :=
      int64_ofInt_toInt (by omega) (by omega)
    have hnm : ¬ (ctx.wb = fr.hereBid ∨ ctx.wb = fr.countBid) := fun h =>
      fr.not_stk_of_init_some ctx.hwb_blk (by rcases h with h | h <;> simp [TableFrame.stkSet, h])
    have hdisj : ∀ j, (Int64.ofInt (ctx.woff.toInt + 2 * (i : Int))).toInt.toNat ≤ j →
        j < (Int64.ofInt (ctx.woff.toInt + 2 * (i : Int))).toInt.toNat + sizeofTy prog.tags (.int .u16) →
        ¬ InMutRanges [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)] ctx.wb j := by
      intro j hj1 hj2 ⟨r, hr, hrb, hlo, hhi⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only at hrb hlo hhi; rw [hsz2] at hj2
      rcases ctx.hdisj_tb_wb with hne | h1 | h2
      · exact hne hrb
      · have := (inBounds_iff.mp ctx.htb_inB).1; omega
      · have := (inBounds_iff.mp ctx.htb_inB).1; omega
    rw [readVal_eq_of_localEffect_disj heff_l7 hwbk hnm (by omega) (by rw [hsz2]; omega) hdisj]; exact hrd
  have htp_m1 : Sem.readVal prog.tags m1 ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) := by
    rcases (fr.typedCell_tpb heff_s2) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩; injection hpt with h1 h2; subst h1 h2
    have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
    rw [hsz8] at htpin; have htpinB := inBounds_iff.mp htpin
    have hnm : ¬ (ctx.tpb = fr.hereBid ∨ ctx.tpb = fr.countBid) := fun h =>
      fr.not_stk_of_init_some ctx.htpb_blk (by rcases h with h | h <;> simp [TableFrame.stkSet, h])
    have hdisj : ∀ j, ctx.tpo.toInt.toNat ≤ j → j < ctx.tpo.toInt.toNat + sizeofTy prog.tags huffCodeCTy.ptr →
        ¬ InMutRanges [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)] ctx.tpb j := by
      intro j hj1 hj2 ⟨r, hr, hrb, hlo, hhi⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only at hrb hlo hhi; rw [hsz8] at hj2
      rcases ctx.hdisj_tp_tb with hne | h1 | h2
      · exact hne hrb.symm
      · have := (inBounds_iff.mp ctx.htb_inB).1; omega
      · have := (inBounds_iff.mp ctx.htb_inB).1; omega
    rw [readVal_eq_of_localEffect_disj heff_l7 htpbk hnm htpinB.1 (by rw [hsz8]; exact htpinB.2) hdisj]; exact htp_s2
  have hbp_m1 : Sem.readVal prog.tags m1 ctx.bpb ctx.bpo (.int .u32) = some (.int .u32 (BitVec.ofNat 32 ctx.root0)) := by
    rcases (fr.typedCell_bpb heff_s2) with ⟨_, _, bpbk, hpt, hbpbk, _, hbpin, _⟩; injection hpt with h1 h2; subst h1 h2
    have hsz4 : sizeofTy prog.tags (.int .u32) = 4 := by rw [sizeofTy_int]; rfl
    rw [hsz4] at hbpin; have hbpinB := inBounds_iff.mp hbpin
    have hnm : ¬ (ctx.bpb = fr.hereBid ∨ ctx.bpb = fr.countBid) := fun h =>
      fr.not_stk_of_init_some ctx.hbpb_blk (by rcases h with h | h <;> simp [TableFrame.stkSet, h])
    have hdisj : ∀ j, ctx.bpo.toInt.toNat ≤ j → j < ctx.bpo.toInt.toNat + sizeofTy prog.tags (.int .u32) →
        ¬ InMutRanges [(ctx.tb, ctx.toff.toInt.toNat, ctx.toff.toInt.toNat + 4 * w.used)] ctx.bpb j := by
      intro j hj1 hj2 ⟨r, hr, hrb, hlo, hhi⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only at hrb hlo hhi; rw [hsz4] at hj2
      rcases ctx.hdisj_bp_tb with hne | h1 | h2
      · exact hne hrb.symm
      · have := (inBounds_iff.mp ctx.htb_inB).1; omega
      · have := (inBounds_iff.mp ctx.htb_inB).1; omega
    rw [readVal_eq_of_localEffect_disj heff_l7 hbpbk hnm hbpinB.1 (by rw [hsz4]; exact hbpinB.2) hdisj]; exact hbp_s2
  exact ⟨hmn1, hmn_r, hr_mx, hmx15, hr_r0, hr_clamp, hc0_s2, hc1_s2, hc2_s2, hT_pos, hmx_eq, hfits, hcase, hcodesB,
    hT_le, hpow_r_le, hpow_r_pos, hmatch_lt, hf_m, hwr15, hwmx15, hw_sym_lt, hn_eq, hw_len_at, hw_huff_eq,
    hw_curr1, hw_dc_le, hw_len_le, hw_no_used, hw_2r_used, hw_c0, hw_c1, hw_c2, hw_drop_cases, heff_l7,
    hcnt_l7, hhere_l7, hcomp_l7, hw_used_cap, hw_used_1332, hw_len_b, hw_drop_cases', hw_ld_pos,
    hw_huff_lt, hw_huff_16, heff_m1, hwork_m1, htp_m1, hbp_m1,
    fun h => fr.not_stk_of_init_some ctx.htb_blk (h ▸ Or.inl rfl),
    fun h => fr.not_stk_of_init_some ctx.hwb_blk (h ▸ Or.inl rfl),
    fun h => fr.not_stk_of_init_some ctx.htpb_blk (h ▸ Or.inl rfl),
    fun h => fr.not_stk_of_init_some ctx.hbpb_blk (h ▸ Or.inl rfl),
    fun h => fr.not_stk_of_init_some ctx.htb_blk (h ▸ Or.inr (Or.inl rfl)),
    fun h => fr.not_stk_of_init_some ctx.hwb_blk (h ▸ Or.inr (Or.inl rfl)),
    fun h => fr.not_stk_of_init_some ctx.htpb_blk (h ▸ Or.inr (Or.inl rfl)),
    fun h => fr.not_stk_of_init_some ctx.hbpb_blk (h ▸ Or.inr (Or.inl rfl))⟩

theorem p_stage3_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (k : ContPost)
    (hk_ret : ∀ rv m_ret os_ret,
      InfbackTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    {s : SymState} (hs2 : Stage2Post ctx s) :
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k s
      ((infbackTableBodyList prog).drop 49) := by
  rcases hs2 with ⟨fr, mn, mx, root, matchV, leftVal, baseV, extraV, hos, hstk, hregs, heff_s2,
    hmn1, hmn_r, hr_mx, hmx15, hr_r0, hr_clamp, hc0_s2, hc1_s2, hc2_s2,
    hT_pos, hmn_eq, hmx_eq, hfits, hcase, hcnts_s2, hwork_s2, hhere_s2, htp_s2, hbp_s2⟩
  rcases s with ⟨regs, stk, m, os'⟩
  dsimp only at hos hstk hregs heff_s2 hcnts_s2 hwork_s2 hhere_s2 htp_s2 hbp_s2
  simp only [val_u32_ofNat_eq, val_i32_ofInt_eq] at hregs
  subst os' stk regs
  have hpow_r_le : 2 ^ root ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_r_pos : 1 ≤ 2 ^ root := Nat.two_pow_pos root
  have hmatch_lt : matchV < 2 ^ 32 := by
    have := ctx.htc_le
    rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with h0 | h1 | h2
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
      v_base := baseV, v_extra := extraV,
      v_match := .int .u32 (BitVec.ofNat IntKind.u32.bits matchV) }
  rw [infbackTable_drop49_eq prog, vcStmtListGen_cons_of_ne_nil (drop50_ne_nil prog)]
  dsimp only [findGoto_drop50]
  apply vcStmtGen_forLoop_intro
  · have htoff0 : Int64.ofInt (ctx.toff.toInt + 4 * (0 : Nat)) = ctx.toff := by simp [Int64.ofInt_toInt]
    have hmeas0 : 288 - regNat ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_s2,
        mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩ "sym" = 288 := by
      simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, rv_s2, BitVec.toNat_ofNat, IntKind.bits]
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
      fun h1 => (hc1_s2 h1).1, fun h2 => (hc2_s2 h2).1,
      Or.inl ⟨rfl, rfl, rfl, rfl, hmn_r, rfl⟩,
      (LocalEffect.refl m os).mono (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
        (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => False.elim h) (fun _ h => False.elim h),
      fun l hl1 hl15 => by rw [rem_init hl1]; exact hcnts_s2 l hl1 hl15,
      ⟨FieldVals.empty, hhere_s2⟩,
      fun _ => ⟨fun idx _ hlt => by
          rcases hlt with h1 | ⟨h2, _⟩
          · rw [canK_zero hT_pos] at h1; omega
          · omega,
        fun _ h1 h2 => by omega, fun h => by omega⟩⟩
  · intro n s1 ⟨w, hs0r, hs0s, hwr, hwmx, _, _, hwnext, hwr15, hwmx15, _, _,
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
    rw [htc_w] at hw_c1 hw_c2; rw [hhere_w, hcnt_w] at heff_l7
    rw [hcnt_w, hlb_w, hloff_w, hcv_w] at hcnt_l7; rw [hhere_w] at hhere_l7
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
    rw [hmx_eq'] at hw_dc_le; rw [hr_eq] at hw_2r_used
    rw [hr_eq, hmx_eq', hf_m] at hw_c0; rw [hr_eq, hf_m] at hw_drop_cases
    rw [hwtb, hwtoff] at heff_l7 ⊢; rw [hf_m, hr_eq, hwtb, hwtoff] at hcomp_l7
    have hst := p_stage3_mk_stepProps ctx fr heff_s2 hmn1 hmn_r hr_mx hmx15 hr_r0 hr_clamp
      hc0_s2 hc1_s2 hc2_s2 hT_pos hmx_eq hfits hcase hwork_s2 htp_s2 hbp_s2 hf_m
      hwr15 hwmx15 hw_sym_lt hn_eq hw_len_at hw_huff_eq hw_curr1 hw_dc_le hw_len_le
      hw_no_used hw_2r_used hw_c0 hw_c1 hw_c2 hw_drop_cases heff_l7 hcnt_l7 hhere_l7 hcomp_l7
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
    unfold vcStmtGen
    change vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32)
      (mkPKBlk7 userExt ctx fr k m rv_s2 n)
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv_cur,
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m1, os⟩
      (pLoop7BodyList prog)
    exact p_stage3_here_branches userExt ctx fr k hk_ret mn mx root matchV leftVal baseV extraV m m1 n w hst

/-! ## 3. Framing & `infbackInflateTableSpec` -/

private theorem infbackTablePost_ext {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {m0' m1 m2 : Mem} {os0' os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hp : InfbackTablePost prog gEnv m0 os0 m0' os0' args rv m1 os') :
    InfbackTablePost prog gEnv m0 os0 m0' os0' args rv m2 os' := by
  let _ := h
  let _ := userExt
  have hfp1 : FrozenInflateTablePost prog gEnv m0 os0 m0' os0' args rv m2 os' := by
    rcases hp.1 with ⟨⟨hos, hlib, r, hret, hr, tc, cv, lp, tp, bp, wp, lb, tpb, bpb, tb, wb,
      loff, tpo, bpo, toff, woff, cap, root0, hargs, hlp, htp, hbp, htp_rd, hbp_rd, hwp, hcapE,
      hfp, hsp, hout, herr, hok⟩,
      tc2, lp2, cv2, tp2, bp2, wp2, tpb2, bpb2, tb2, wb2, tpo2, bpo2, toff2, woff2, cap2,
      hargs2, htp2, htp_rd2, hbp2, hwp2, hcap2, heff⟩
    have hlib2 : LibGlobalsOk prog gEnv m0 os0 m2 os' := by
      rcases hlib with ⟨hall, hnon, hbase⟩
      obtain ⟨eb, heb, hrest⟩ := hbase.errnoValid
      exact ⟨hall, hnon, fun b hm0 hne => (hblks b).trans (hbase.roGlobals b hm0 hne),
        hbase.errnoBlkEq, ⟨eb, (hblks _).trans heb, hrest⟩,
        fun _ hf => False.elim hf, fun _ _ hf => False.elim hf, fun _ _ hf => nomatch hf⟩
    exact ⟨⟨hos, hlib2, r, hret, hr, tc, cv, lp, tp, bp, wp, lb, tpb, bpb, tb, wb,
      loff, tpo, bpo, toff, woff, cap, root0, hargs, hlp, htp, hbp, htp_rd, hbp_rd, hwp, hcapE,
      ⟨fun b hs hna => (hblks b).trans (hfp.1 b hs hna),
       fun b blk hn hs hna => hfp.2 b blk hn ((hblks b).symm.trans hs) hna⟩,
      ⟨Nat.le_trans hsp.1 hle, fun b blk hb hk =>
        ⟨fun hnm => (hblks b).trans ((hsp.2 b blk hb hk).1 hnm),
         let ⟨blk', hb', hk'⟩ := (hsp.2 b blk hb hk).2; ⟨blk', (hblks b).trans hb', hk'⟩⟩⟩,
      fun b hb off v ho hex =>
        let ⟨blk', hblk', hby⟩ := hout b hb off v ho hex
        ⟨blk', (hblks b).trans hblk', hby⟩,
      fun hne => by
        obtain ⟨e1, e2⟩ := herr hne
        exact ⟨(readVal_eq_of_blocks_eq prog.tags (hblks tpb) tpo _).trans e1,
               (readVal_eq_of_blocks_eq prog.tags (hblks bpb) bpo _).trans e2⟩,
      fun h0 => by
        obtain ⟨no, r', u, r1, r2, hno, h1, h2, h3, h4, h5, h6, h7, h8, hctv⟩ := hok h0
        exact ⟨no, r', u,
          (readVal_eq_of_blocks_eq prog.tags (hblks tpb) tpo _).trans r1,
          (readVal_eq_of_blocks_eq prog.tags (hblks bpb) bpo _).trans r2,
          hno, h1, h2, h3, h4, h5, h6, h7, h8,
          CodeTableValid.congr_block rfl (hblks tb) hctv⟩⟩,
      tc2, lp2, cv2, tp2, bp2, wp2, tpb2, bpb2, tb2, wb2, tpo2, bpo2, toff2, woff2, cap2,
      hargs2, htp2, htp_rd2, hbp2, hwp2, hcap2, heff.post_ext hle hblks⟩
  refine ⟨hfp1,
    fun r tc cv lp wp tpb bpb tb tpo bpo toff newOff root' used hrv hr0 hargs hrd_in hrd_out hbp_out hnewOff => ?_⟩
  rw [readVal_eq_of_blocks_eq prog.tags (hblks tpb)] at hrd_out
  rw [readVal_eq_of_blocks_eq prog.tags (hblks bpb)] at hbp_out
  exact (hp.2 r tc cv lp wp tpb bpb tb tpo bpo toff newOff root' used
    hrv hr0 hargs hrd_in hrd_out hbp_out hnewOff).congr_block rfl (hblks tb)

private theorem infbackTablePost_drop {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {m_clean m m_after : Mem} {os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hpre : InflateTablePre prog gEnv m0 os0 m_clean os args)
    (hpost : InfbackTablePost prog gEnv m0 os0 m os args rv m_after os') :
    InfbackTablePost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  let base := (frozenInftreesSpecs h userExt).inflate_table.spec
  have hslot' := hslot
  rcases hslot' with ⟨hs1, hs2, hs3, hs4, hs5⟩
  refine ⟨base.post_drop bs hs1 hs2 hs3 hs4 hs5 hpre hpost.1,
    fun r tc cv lp wp tpb bpb tb tpo bpo toff newOff root' used hrv hr0 hargs hrd_in_c hrd_out_d hbp_out_d hnewOff => ?_⟩
  rcases hpre with ⟨_, tc0, lp0, cv0, tp0, bp0, wp0, _, tpb0, bpb0, tb0, _,
    _, tpo0, bpo0, toff0, _, _, _, _, _,
    hargs0, _, _, _, _, _, _, _, _, _, _, _, htp0, htc_tp0, htp_rd0, htb0, _, _, _, _,
    hbp0, htc_bp0, _, _, _, _⟩
  rw [hargs0] at hargs
  injection hargs with htc_eq hargs; injection hargs with hlp_eq hargs; injection hargs with hcv_eq hargs
  injection hargs with htp_eq hargs; injection hargs with hbp_eq hargs; injection hargs with hwp_eq _
  subst htc_eq hlp_eq hcv_eq hwp_eq
  rw [htp0] at htp_eq; injection htp_eq with e1 e2; subst e1 e2
  rw [hbp0] at hbp_eq; injection hbp_eq with e1 e2; subst e1 e2
  rcases htc_tp0 with ⟨_, _, _, hpt_tp, htpb0, _⟩
  rw [htp0] at hpt_tp; injection hpt_tp with e1 e2; subst e1 e2
  rcases htc_bp0 with ⟨_, _, _, hpt_bp, hbpb0, _⟩
  rw [hbp0] at hpt_bp; injection hpt_bp with e1 e2; subst e1 e2
  rw [htp_rd0] at hrd_in_c; injection hrd_in_c with hp; injection hp with e1 e2; subst e1 e2
  have hnot_tp := hslot.not_mem_of_some htpb0
  have hnot_bp := hslot.not_mem_of_some hbpb0
  have hnot_tb := hslot.not_mem_of_some htb0
  have hrd_in_m : Sem.readVal prog.tags m tpb0 tpo0 huffCodeCTy.ptr = some (.ptr tb0 toff0) :=
    hslot.readVal_of_some (by simp [htpb0]) htp_rd0
  rw [readVal_eq_of_blocks_eq prog.tags (dropBlks_blocks_not_mem m_after bs hnot_tp)] at hrd_out_d
  rw [readVal_eq_of_blocks_eq prog.tags (dropBlks_blocks_not_mem m_after bs hnot_bp)] at hbp_out_d
  exact (hpost.2 r (.int .u32 tc0) (.int .u32 cv0) lp0 wp0 tpb0 bpb0 tb0 tpo0 bpo0 toff0 newOff root' used
    hrv hr0 (by rw [hargs0, htp0, hbp0]) hrd_in_m hrd_out_d hbp_out_d hnewOff).congr_block
    rfl (dropBlks_blocks_not_mem m_after bs hnot_tb)

private theorem inflate_table_infback_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      inftreesTU_fn_inflate_table (infbackTableAnn prog)
      (InflateTablePre prog gEnv m0 os0) (InfbackTablePost prog gEnv m0 os0) := by
  intro m os args _ _ hpre
  obtain ⟨ctx, rfl⟩ := TableCtx.of_pre h hpre
  rw [infbackTableAnn_eq_block]
  unfold vcStmt vcStmtGen
  have hsplit1 : infbackTableBodyList prog =
      (infbackTableBodyList prog).take 28 ++ (infbackTableBodyList prog).drop 28 :=
    (List.take_append_drop 28 _).symm
  have hsplit2 : (infbackTableBodyList prog).drop 28 =
      ((infbackTableBodyList prog).drop 28).take 7 ++ (infbackTableBodyList prog).drop 35 := by
    simpa only [List.drop_drop] using (List.take_append_drop 7 ((infbackTableBodyList prog).drop 28)).symm
  have hsplit3 : (infbackTableBodyList prog).drop 35 =
      ((infbackTableBodyList prog).drop 35).take 14 ++ (infbackTableBodyList prog).drop 49 := by
    simpa only [List.drop_drop] using (List.take_append_drop 14 ((infbackTableBodyList prog).drop 35)).symm
  have hnolbl := annHasLabel_infbackTableBody prog
  rw [hsplit1]
  apply vcStmtListGen_append (J := Stage0Post ctx)
    (fun lbl => annHasLabelList_take 28 _ (hnolbl lbl))
    (fun lbl => annHasLabelList_drop 28 _ (hnolbl lbl))
  · rw [infbackTable_take28_eq]
    exact stage0_vc userExt ctx _ (fun _ hs => hs)
  · intro s0 hs0
    rw [hsplit2]
    apply vcStmtListGen_append (J := Stage1Post ctx)
      (fun lbl => annHasLabelList_take 7 _ (annHasLabelList_drop 28 _ (hnolbl lbl)))
      (fun lbl => annHasLabelList_drop 35 _ (hnolbl lbl))
    · exact p_stage1_vc userExt ctx _ (fun _ _ _ hp => hp) (fun _ hs => hs) hs0
    · intro s1 hs1
      rw [hsplit3]
      apply vcStmtListGen_append (J := Stage2Post ctx)
        (fun lbl => annHasLabelList_take 14 _ (annHasLabelList_drop 35 _ (hnolbl lbl)))
        (fun lbl => annHasLabelList_drop 49 _ (hnolbl lbl))
      · exact p_stage2_vc userExt ctx _ (fun _ _ _ hp => hp) (fun _ hs => hs) hs1
      · intro s2 hs2
        exact p_stage3_vc userExt ctx _ (fun _ _ _ hp => hp) hs2

/-- Strengthened `FrozenCallSpec` for `inflate_table` establishing `InfbackTablePost` (`TableBitsPrefix`). -/
noncomputable def infbackInflateTableSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      inftreesTU_fn_inflate_table
      (InflateTablePre prog gEnv m0 os0) (InfbackTablePost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_local (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
    inftreesTU_fn_inflate_table (infbackTableAnn prog)
    (InflateTablePre prog gEnv m0 os0) (InfbackTablePost prog gEnv m0 os0)
    h.prog_fns_inflate_table (infbackTableAnn_erase prog)
    (fun p hp => by
      simp only [inftreesTU_fn_inflate_table, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (Or.inl rfl)
    (fun hle hblks hp => infbackTablePost_ext h userExt hle hblks hp)
    (fun ⟨hs1, hs2, hs3, hs4, hs5⟩ hpre =>
      (frozenInftreesSpecs h userExt).inflate_table.spec.pre_mono _ hs1 hs2 hs3 hs4 hs5 hpre)
    (fun ⟨hs1, hs2, hs3, hs4, hs5⟩ hpre hpost =>
      (frozenInftreesSpecs h userExt).inflate_table.spec.post_stack _ hs1 hs2 hs3 hs4 hs5 hpre hpost.1)
    (fun hslot hpre hpost => infbackTablePost_drop h userExt hslot hpre hpost)
    (inflate_table_infback_vcFn h userExt)

end Zlib.Proof.Infback
