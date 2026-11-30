import Zlib.Proof.Infback.PrefixMath
import Zlib.Proof.Inftrees.Basic

/-!
# `Zlib.Proof.InfbackPrefixSub` — Sub-Loops & Stages 1–2 for `InfbackTablePost`

Provides the strengthened `pLoop7Inv` / `pLoop8Inv` annotations for `inflate_table`,
Stages 1–2 (`p_stage1_vc`, `p_stage2_vc`), post-Loop-7 exit (`p_stage3_post_loop7`),
and Loop 8 with `SlotUnchanged` (`p_stage3_loop8`).
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inftrees Zlib.Proof
open Zlib.Proof.Math.Inftrees Zlib.Proof.InftreesStage3

local macro "vc_tstep" : tactic => `(tactic| (
  try refine vcStmtGen_expr_mk.mpr ?_
  try dsimp only [mkTableRegs]
  try simp only [val_u32_ofNat_eq, val_i32_ofInt_eq, val_u32_ofInt_eq, val_u32_ne_undef]
  try simp only [
    vcExprR_paren_mk, vcExprR_lit_mk, vcExprR_var_mk, vcExprR_unary_mk, vcExprR_cast_mk,
    vcExprR_binary_mk, vcExprR_assign_var_mk, vcExprDiscard_assign_var_mk,
    vcExprDiscard_incDec_mk, vcExprR_incDec_var_mk,
    RegEnv.lookup_cons, RegEnv.lookup_nil, RegEnv.set_cons, regEnv_set_nil,
    string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    vcVarCont_some, vcVarCont_none, vcAssignVarCont_some, vcAssignStepCont_some,
    vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some, vcIncDecVarCont_some,
    isScalarPlaceTy_int, isScalarPlaceTy_typedef, isScalarPlaceTy_ptr,
    CTy.isConst, CTy.unqual, CTy.decay, Bool.not_false,
    symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk, contPost_normal_mk]
  try simp only [
    vcVarCont_some, vcAssignVarCont_some, vcAssignStepCont_some,
    vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some, vcIncDecVarCont_some,
    isScalarPlaceTy_int, isScalarPlaceTy_typedef, isScalarPlaceTy_ptr,
    CTy.isConst, CTy.unqual, CTy.decay, Bool.not_false,
    RegEnv.lookup_cons, RegEnv.lookup_nil, RegEnv.set_cons, regEnv_set_nil,
    string_beq_eq_decide, String.reduceEq,
    vcCast_int, vcPureCast?, vcBinary_int_mk, vcBinaryIntCont_some, intKind_beq_eq_decide,
    vcArithBody_i32, vcArithBody_u32, vcShiftBody_i32, vcShiftBody_u32,
    binOp_beq_shl, binOp_beq_shr, binOp_beq_eq, binOp_beq_ne,
    vcUnary_int_mk, vcUnBody_i32, vcUnBody_u32,
    promote_i32, promote_u32, usualArith_u32_u32, usualArith_u32_i32, usualArith_i32_i32,
    intKind?_int, intKind?_typedef, isVoid_int, isPtr_int, isFnCTy_int,
    Sem.valAsInt?, Sem.ofIntCast, Sem.assignOpToBin?, Sem.cmpOrd,
    IntKind.signed, IntKind.inRange,
    val_int_ne_undef, val_u32_ne_undef, val_ptr_ne_undef, val_null_ne_undef,
    bv_ofInt_valIntNum, ofIntCast_valIntNum, valIntNum, bv_ofInt_zero, bv_toNat_zero,
    bitVec_ofInt_toNat, bitVec_ofInt_toInt, bv_toInt_zero,
    valScalarTyped_int_eq, valScalarTyped_ptr_eq, valScalarTyped_null_eq,
    vcBindVal_int, vcBindVal_ptr, vcBranch_int,
    List.not_mem_nil, not_false_eq_true, true_and, and_true,
    decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false,
    Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
    Bool.or_false, Bool.false_or, ↓reduceIte, beq_self_eq_true,
    Nat.reduceAdd, Nat.reduceSub, Int.reduceAdd, Int.reduceSub, Int.reduceNeg]
  try simp only [
    vcAssignStepCont_some, vcDiscardAssignStepCont_some, vcBinary_int_mk, vcBinaryIntCont_some,
    intKind_beq_eq_decide, vcArithBody_i32, vcArithBody_u32, vcCast_int, vcPureCast?,
    promote_i32, promote_u32, usualArith_u32_u32, usualArith_u32_i32, usualArith_i32_i32,
    intKind?_int, intKind?_typedef, isVoid_int, isPtr_int, isFnCTy_int,
    Sem.valAsInt?, Sem.ofIntCast, Sem.assignOpToBin?, Sem.cmpOrd,
    IntKind.signed, IntKind.inRange,
    val_int_ne_undef, val_u32_ne_undef,
    bv_ofInt_valIntNum, ofIntCast_valIntNum, valIntNum, bv_ofInt_zero, bv_toNat_zero,
    bitVec_ofInt_toNat, bitVec_ofInt_toInt, bv_toInt_zero,
    valScalarTyped_int_eq, valScalarTyped_ptr_eq, valScalarTyped_null_eq,
    vcBindVal_int, vcBindVal_ptr, vcBranch_int,
    List.not_mem_nil, not_false_eq_true, true_and, and_true,
    decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false,
    Bool.and_true, Bool.true_and, Bool.or_false, Bool.false_or, ↓reduceIte, beq_self_eq_true]))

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

/-! ## 1. Slot-Exactness Helpers & `InfbackTablePost` Constructors -/

theorem SubSlotExact.congr_block {tags : TypeEnv} {m1 m2 : Mem}
    {tb : BlockId} {toff : Int64} {f : Nat → Nat} {codes root used nextOff curr grpP : Nat}
    {isDist : Bool} {offset : Nat}
    (heq : m2.blocks tb = m1.blocks tb)
    (h : SubSlotExact tags m1 tb toff f codes root used nextOff curr grpP isDist offset) :
    SubSlotExact tags m2 tb toff f codes root used nextOff curr grpP isDist offset :=
  h.of_slotUnchanged (SlotUnchanged.of_blocks_eq heq)

theorem RootSlotExact.congr_block {tags : TypeEnv} {m1 m2 : Mem}
    {tb : BlockId} {toff : Int64} {f : Nat → Nat}
    {codes root used nextOff drop low curr : Nat} {isDist : Bool} {idx : Nat}
    (heq : m2.blocks tb = m1.blocks tb)
    (h : RootSlotExact tags m1 tb toff f codes root used nextOff drop low curr isDist idx) :
    RootSlotExact tags m2 tb toff f codes root used nextOff drop low curr isDist idx := by
  have hu : SlotUnchanged tags m1 m2 tb toff idx := SlotUnchanged.of_blocks_eq heq
  rcases h with ⟨hsv, hor⟩
  refine ⟨SlotValid.of_slotUnchanged hu hsv, ?_⟩
  rcases hor with ⟨op, val, sym, hs, hle, hlf, hdiv, r0, r1, r2⟩ |
      ⟨subC, subO, grpS, h1, h2, h3, h4, h5, h6, h7, r0, r1, r2, hact⟩
  · exact Or.inl ⟨op, val, sym, hs, hle, hlf, hdiv, hu.1.trans r0, hu.2.1.trans r1, hu.2.2.trans r2⟩
  · refine Or.inr ⟨subC, subO, grpS, h1, h2, h3, h4, h5, h6, h7,
      hu.1.trans r0, hu.2.1.trans r1, hu.2.2.trans r2, ?_⟩
    rcases hact with hcur | ⟨hfit, hsubP⟩
    · exact Or.inl hcur
    · exact Or.inr ⟨hfit, hsubP.congr_block heq⟩

theorem RootSlotExact.of_slotUnchanged_same_mem_sub {tags : TypeEnv} {m1 m2 : Mem}
    {tb : BlockId} {toff : Int64} {blk : Block} {f : Nat → Nat}
    {codes root used nextOff drop low curr cap lo hi : Nat} {isDist : Bool} {idx : Nat}
    (hb : m1.blocks tb = some blk) (hin : Mem.inBounds blk toff (4 * cap) = true)
    (hmut : MemMutRange m1 m2 tb lo hi)
    (hu : SlotUnchanged tags m1 m2 tb toff idx)
    (hnext_cap : nextOff ≤ cap)
    (hdisj_prev : hi ≤ toff.toInt.toNat + 4 * 2 ^ root ∨ toff.toInt.toNat + 4 * nextOff ≤ lo)
    (h : RootSlotExact tags m1 tb toff f codes root used nextOff drop low curr isDist idx) :
    RootSlotExact tags m2 tb toff f codes root used nextOff drop low curr isDist idx := by
  rcases h with ⟨hsv, hor⟩
  refine ⟨SlotValid.of_slotUnchanged hu hsv, ?_⟩
  rcases hor with ⟨op, val, sym, hs, hle, hlf, hdiv, r0, r1, r2⟩ |
      ⟨subC, subO, grpS, h1, h2, h3, h4, h5, h6, h7, r0, r1, r2, hact⟩
  · exact Or.inl ⟨op, val, sym, hs, hle, hlf, hdiv, hu.1.trans r0, hu.2.1.trans r1, hu.2.2.trans r2⟩
  · refine Or.inr ⟨subC, subO, grpS, h1, h2, h3, h4, h5, h6, h7,
      hu.1.trans r0, hu.2.1.trans r1, hu.2.2.trans r2, ?_⟩
    rcases hact with hcur | ⟨hfit, hsubP⟩
    · exact Or.inl hcur
    · refine Or.inr ⟨hfit, hsubP.of_memMut_disj hb hin hmut (Nat.le_trans hfit hnext_cap) ?_⟩
      rcases hdisj_prev with hlo | hhi
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))

theorem RootSlotExact.step_inactive {tags : TypeEnv} {m : Mem}
    {tb : BlockId} {toff : Int64} {f : Nat → Nat}
    {codes root used1 used2 nextOff1 nextOff2 drop1 drop2 low1 low2 curr1 curr2 : Nat}
    {isDist : Bool} {idx : Nat}
    (hnot_act : ¬ (drop1 = root ∧ idx = low1))
    (hused : used1 ≤ used2) (hnext : nextOff1 ≤ nextOff2)
    (h : RootSlotExact tags m tb toff f codes root used1 nextOff1 drop1 low1 curr1 isDist idx) :
    RootSlotExact tags m tb toff f codes root used2 nextOff2 drop2 low2 curr2 isDist idx := by
  rcases h with ⟨hsv, hor⟩
  refine ⟨hsv.mono_used hused, ?_⟩
  rcases hor with hleaf | ⟨subC, subO, grpS, h1, h2, h3, h4, h5, h6, h7, r0, r1, r2, hact⟩
  · exact Or.inl hleaf
  · refine Or.inr ⟨subC, subO, grpS, h1, h2, h3, h4, h5, h6, h7, r0, r1, r2, ?_⟩
    rcases hact with ⟨hdr, hlow, _, _⟩ | ⟨hfit, hsubP⟩
    · exact False.elim (hnot_act ⟨hdr, hlow⟩)
    · exact Or.inr ⟨Nat.le_trans hfit hnext, hsubP⟩

theorem rootLeaf_rev_div_of_loop8 {f : Nat → Nat} {codes root sym q : Nat}
    (hfits : Fits f codes) (hsym : sym < Tc f codes 15)
    (hle : lenAt f codes sym ≤ root) (hq : q < 2 ^ (root - lenAt f codes sym)) :
    let l := lenAt f codes sym
    let idx := rev l (Math.Inftrees.val f codes sym) + q * 2 ^ l
    idx < 2 ^ root ∧
    rev root idx / 2 ^ (root - l) = Math.Inftrees.val f codes sym := by
  let l := lenAt f codes sym
  let v := Math.Inftrees.val f codes sym
  let idx := rev l v + q * 2 ^ l
  have hrv_lt : rev l v < 2 ^ l := rev_lt l v
  have hpow : 2 ^ (root - l) * 2 ^ l = 2 ^ root := by rw [← Nat.pow_add]; congr 1; omega
  have hidx_lt : idx < 2 ^ root := by
    have h1 : (q + 1) * 2 ^ l ≤ 2 ^ root := by rw [← hpow]; exact Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul, Nat.one_mul] at h1
    dsimp only [idx]; omega
  refine ⟨hidx_lt, ?_⟩
  have hmod_l : idx % 2 ^ l = rev l v := by
    dsimp only [idx]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrv_lt]
  have hrm := rev_mod_pow (root - l) l (rev root idx)
  rw [show l + (root - l) = root by omega, rev_rev root idx, Nat.mod_eq_of_lt hidx_lt, hmod_l] at hrm
  have hpow2 : 2 ^ root = 2 ^ l * 2 ^ (root - l) := by rw [← Nat.pow_add]; congr 1; omega
  have hdiv_lt : rev root idx / 2 ^ (root - l) < 2 ^ l :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (hpow2 ▸ rev_lt root idx)
  have hv_lt : v < 2 ^ l := val_lt_of_Fits hfits (by unfold MAXBITS; exact hsym)
  exact rev_inj_lt hdiv_lt hv_lt hrm.symm

theorem subSlot_rev_div_of_loop8 {f : Nat → Nat} {codes root curr sym q : Nat}
    (_hsym : sym < Tc f codes 15)
    (hgt : root < lenAt f codes sym) (hle : lenAt f codes sym ≤ root + curr)
    (hq : q < 2 ^ (curr - (lenAt f codes sym - root))) :
    let l := lenAt f codes sym
    let d := l - root
    let offset := (rev l (Math.Inftrees.val f codes sym) >>> root) + q * 2 ^ d
    offset < 2 ^ curr ∧
    rev curr offset / 2 ^ (curr - d) = Math.Inftrees.val f codes sym % 2 ^ d := by
  let l := lenAt f codes sym
  let d := l - root
  let v := Math.Inftrees.val f codes sym
  have hsh : rev l v >>> root = rev d (v % 2 ^ d) := by
    rw [Nat.shiftRight_eq_div_pow, show l = root + d by omega, rev_div_pow d root v]
  let offset := (rev l v >>> root) + q * 2 ^ d
  have hrv_lt : rev d (v % 2 ^ d) < 2 ^ d := rev_lt d _
  have hpow : 2 ^ (curr - d) * 2 ^ d = 2 ^ curr := by rw [← Nat.pow_add]; congr 1; omega
  have hoff_lt : offset < 2 ^ curr := by
    have h1 : (q + 1) * 2 ^ d ≤ 2 ^ curr := by rw [← hpow]; exact Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul, Nat.one_mul] at h1
    dsimp only [offset]; rw [hsh]; omega
  refine ⟨hoff_lt, ?_⟩
  have hmod_d : offset % 2 ^ d = rev d (v % 2 ^ d) := by
    dsimp only [offset]; rw [hsh, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrv_lt]
  have hrm := rev_mod_pow (curr - d) d (rev curr offset)
  rw [show d + (curr - d) = curr by omega, rev_rev curr offset, Nat.mod_eq_of_lt hoff_lt, hmod_d] at hrm
  have hpow2 : 2 ^ curr = 2 ^ d * 2 ^ (curr - d) := by rw [← Nat.pow_add]; congr 1; omega
  have hdiv_lt : rev curr offset / 2 ^ (curr - d) < 2 ^ d :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (hpow2 ▸ rev_lt curr offset)
  have hvm_lt : v % 2 ^ d < 2 ^ d := Nat.mod_lt v (Nat.two_pow_pos d)
  exact rev_inj_lt hdiv_lt hvm_lt hrm.symm

theorem infbackTablePost_of_nonzero {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {rv : Val} {m' : Mem} {os' : OSState}
    (hne : rv ≠ .int .i32 0)
    (hp : FrozenInflateTablePost prog gEnv m0 os0 m os args rv m' os') :
    InfbackTablePost prog gEnv m0 os0 m os args rv m' os' := by
  refine ⟨hp, fun r _ _ _ _ _ _ _ _ _ _ _ _ _ hrv hr0 _ _ _ _ _ => ?_⟩
  exfalso
  apply hne
  rw [hrv]
  congr 1
  exact BitVec.eq_of_toInt_eq (hr0.trans (by decide))

theorem post_infback_ok_of_exit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init m_ret : Mem} {os : OSState}
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    {newOff0 : Int64} {root0' used0 : Nat}
    (heff : LocalEffect m_init m_ret os os ctx.mutRanges (fun _ => False) (fun _ => False) (fun _ => False))
    (htp : Sem.readVal prog.tags m_ret ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb newOff0))
    (hbp : Sem.readVal prog.tags m_ret ctx.bpb ctx.bpo (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 root0')))
    (hnewOff0 : newOff0.toInt = ctx.toff.toInt + 4 * used0)
    (h1r : 1 ≤ root0') (hr0 : root0' ≤ ctx.root0) (hr15 : root0' ≤ 15)
    (hpow : 2 ^ root0' ≤ used0) (hcap : used0 ≤ ctx.cap)
    (hc0 : ctx.typeCode.toNat = 0 → used0 ≤ 128)
    (hc1 : ctx.typeCode.toNat = 1 → used0 ≤ 1332)
    (hc2 : ctx.typeCode.toNat = 2 → used0 ≤ 400)
    (hslots : ∀ i < used0, SlotValid prog.tags m_ret ctx.tb ctx.toff root0' used0 (decide (ctx.typeCode.toNat = 2)) i)
    (hpref : TableBitsPrefix prog.tags m_ret (.ptr ctx.tb ctx.toff) root0' used0) :
    InfbackTablePost prog gEnv m0 os0 m_init os
      [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
       .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
      (.int .i32 0) m_ret os := by
  have hfrozen := ctx.post_ok_of_exit heff htp hbp hnewOff0 h1r hr0 hr15 hpow hcap hc0 hc1 hc2 hslots
  refine ⟨hfrozen, fun r tc cv lp wp tpb bpb tb tpo bpo toff newOff root' used _ _ hargs hrd_in hrd_out hbp_out hnewOff => ?_⟩
  injection hargs with _ hargs; injection hargs with _ hargs; injection hargs with _ hargs
  injection hargs with htp_eq hargs; injection hargs with hbp_eq _
  injection htp_eq with e1 e2; subst e1 e2
  injection hbp_eq with e1 e2; subst e1 e2
  rw [ctx.htpb_rd] at hrd_in
  injection hrd_in with hp_in; injection hp_in with e1 e2; subst e1 e2
  rw [htp] at hrd_out
  injection hrd_out with hp_out; injection hp_out with _ e2; subst e2
  rw [hbp] at hbp_out
  injection hbp_out with hv_bp; injection hv_bp with _ hbv_bp
  have hroot_eq : root'.toNat = root0' := by
    rw [← hbv_bp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hused_eq : used = used0 := by omega
  rwa [hroot_eq, hused_eq]

/-! ## 2. Strengthened Loop 7 & Loop 8 Invariants (`pLoop7Inv`, `pLoop8Inv`) -/

def pLoop7InvCore (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) (w : Loop7Wit) : Prop :=
  s0.regs = mkTableRegs w.tc w.lb w.loff w.cv w.tpb w.tpo w.bpb w.bpo w.wb w.woff w.rv0 ∧
  s0.stack = mkTableStack w.hereBid w.countBid w.offsBid ∧
  w.rv0.v_root = .int .u32 (BitVec.ofNat 32 w.root) ∧
  w.rv0.v_max = .int .u32 (BitVec.ofNat 32 w.maxV) ∧
  w.rv0.v_match = .int .u32 (BitVec.ofNat 32 w.matchV) ∧
  w.rv0.v_mask = .int .u32 (BitVec.ofNat 32 w.maskV) ∧
  w.rv0.v_next = .ptr w.tb w.toff ∧
  w.root ≤ 15 ∧ w.maxV ≤ 15 ∧ w.matchV < 2 ^ 32 ∧ w.maskV < 2 ^ 32 ∧
  s1.os = s0.os ∧ s1.stack = s0.stack ∧
  s1.regs = mkTableRegs w.tc w.lb w.loff w.cv w.tpb w.tpo w.bpb w.bpo w.wb w.woff
    { w.rv0 with
      v_sym := .int .u32 (BitVec.ofNat 32 w.sym),
      v_len := .int .u32 (BitVec.ofNat 32 w.len),
      v_min := .int .u32 (BitVec.ofNat 32 w.minV),
      v_curr := .int .u32 (BitVec.ofNat 32 w.curr),
      v_drop := .int .u32 (BitVec.ofNat 32 w.drop),
      v_left := w.leftV,
      v_used := .int .u32 (BitVec.ofNat 32 w.used),
      v_huff := .int .u32 (BitVec.ofNat 32 w.huff),
      v_incr := w.incrV,
      v_fill := w.fillV,
      v_low := .int .u32 (BitVec.ofNat 32 w.low),
      v_next := .ptr w.tb (Int64.ofInt (w.toff.toInt + 4 * w.nextOff)) } ∧
  (let f := lenFn prog.tags s0.mem w.lb w.loff w.cv.toNat
   let T := Tc f w.cv.toNat 15
   w.sym < T ∧ n = 288 - w.sym ∧
   w.len = lenAt f w.cv.toNat w.sym ∧
   w.huff = rev w.len (Math.Inftrees.val f w.cv.toNat w.sym) ∧
   1 ≤ w.curr ∧ w.drop + w.curr ≤ w.maxV ∧ w.len ≤ w.drop + w.curr ∧
   w.nextOff + 2 ^ w.curr = w.used ∧ 2 ^ w.root ≤ w.used ∧
   (w.tc.toNat = 0 → w.used ≤ 128 ∧ w.used ≤ 2 ^ w.root + w.subtables * 2 ^ (w.maxV - w.root) ∧
     (w.drop = 0 → w.subtables = 0) ∧
     (w.drop = w.root → 1 ≤ w.subtables ∧ 2 * (w.subtables - 1) ≤ w.grpStart ∧
       w.grpStart ≤ w.sym ∧ w.grpStart + 1 < T ∧
       pre f w.cv.toNat w.root (w.grpStart + 1) = pre f w.cv.toNat w.root w.grpStart ∧
       pre f w.cv.toNat w.root w.sym = pre f w.cv.toNat w.root w.grpStart)) ∧
   (w.tc.toNat = 1 → w.used ≤ 1332) ∧
   (w.tc.toNat = 2 → w.used ≤ 400) ∧
   ((w.drop = 0 ∧ w.nextOff = 0 ∧ w.curr = w.root ∧ w.low = 2 ^ 32 - 1 ∧ w.len ≤ w.root ∧ w.used = 2 ^ w.root) ∨
    (w.drop = w.root ∧ 2 ^ w.root ≤ w.nextOff ∧ w.root < w.len ∧
     w.low = w.huff % 2 ^ w.root ∧ w.low = rev w.root (pre f w.cv.toNat w.root w.sym) ∧
     w.curr = currOf f w.cv.toNat w.root w.grpStart ∧ w.grpStart ≤ w.sym ∧
     pre f w.cv.toNat w.root w.sym = pre f w.cv.toNat w.root w.grpStart ∧
     w.root < lenAt f w.cv.toNat w.grpStart ∧
     Math.Inftrees.val f w.cv.toNat w.grpStart % 2 ^ (lenAt f w.cv.toNat w.grpStart - w.root) = 0)) ∧
   LocalEffect s0.mem s1.mem s0.os s0.os
     [(w.tb, w.toff.toInt.toNat, w.toff.toInt.toNat + 4 * w.used)]
     (fun b => b = w.hereBid ∨ b = w.countBid) (fun _ => False) (fun _ => False) ∧
   (∀ l, 1 ≤ l → l ≤ 15 → readU16At prog.tags s1.mem w.countBid 0 l (rem f w.cv.toNat w.sym l)) ∧
   (∃ hereVals, StructAt prog.tags s1.mem w.hereBid 0 codeCTySchema true hereVals) ∧
   (Complete f w.cv.toNat →
     (∀ idx < 2 ^ w.root,
       (rev w.root idx * 2 ^ (15 - w.root) < canK f w.cv.toNat w.sym ∨ (w.drop = w.root ∧ idx = w.low)) →
       RootSlotExact prog.tags s1.mem w.tb w.toff f w.cv.toNat w.root w.used w.nextOff w.drop w.low w.curr
         (decide (w.tc.toNat = 2)) idx) ∧
     (∀ idx, 2 ^ w.root ≤ idx → idx < w.nextOff →
       SlotValid prog.tags s1.mem w.tb w.toff w.root w.used (decide (w.tc.toNat = 2)) idx) ∧
     (w.drop = w.root → ∀ offset < 2 ^ w.curr,
       (pre f w.cv.toNat w.root w.sym * 2 ^ w.curr + rev w.curr offset) * 2 ^ (15 - (w.root + w.curr)) < canK f w.cv.toNat w.sym →
       SubSlotExact prog.tags s1.mem w.tb w.toff f w.cv.toNat w.root w.used w.nextOff w.curr
         (pre f w.cv.toNat w.root w.sym) (decide (w.tc.toNat = 2)) offset)))

def pLoop7Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ w : Loop7Wit, pLoop7InvCore prog s0 n s1 w

def pLoop8InvCore (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) (w : Loop8Wit) : Prop :=
  s0.regs = mkTableRegs w.tc w.lb w.loff w.cv w.tpb w.tpo w.bpb w.bpo w.wb w.woff w.rv0 ∧
  s0.stack = mkTableStack w.hereBid w.countBid w.offsBid ∧
  w.rv0.v_next = .ptr w.tb (Int64.ofInt (w.toff.toInt + 4 * w.nextOff)) ∧
  w.rv0.v_huff = .int .u32 (BitVec.ofNat 32 w.huff) ∧
  w.rv0.v_drop = .int .u32 (BitVec.ofNat 32 w.drop) ∧
  w.rv0.v_incr = .int .u32 (BitVec.ofNat 32 w.incr) ∧
  w.rv0.v_curr = .int .u32 (BitVec.ofNat 32 w.curr) ∧
  w.rv0.v_fill = .int .u32 (BitVec.ofNat 32 (2 ^ w.curr)) ∧
  w.nextOff < 2 ^ 16 ∧ w.huff < 2 ^ 16 ∧ w.drop ≤ 15 ∧ w.incr ≤ 2 ^ 15 ∧ w.curr ≤ 15 ∧
  w.op < 256 ∧ w.bits < 256 ∧ w.val < 65536 ∧
  Sem.readVal prog.tags s0.mem w.tpb w.tpo huffCodeCTy.ptr = some (.ptr w.tb w.toff) ∧
  Sem.readVal prog.tags s0.mem w.hereBid 0 (.int .u8) = some (.int .u8 (BitVec.ofNat 8 w.op)) ∧
  Sem.readVal prog.tags s0.mem w.hereBid 1 (.int .u8) = some (.int .u8 (BitVec.ofNat 8 w.bits)) ∧
  Sem.readVal prog.tags s0.mem w.hereBid 2 (.int .u16) = some (.int .u16 (BitVec.ofNat 16 w.val)) ∧
  s1.os = s0.os ∧ s1.stack = s0.stack ∧
  s1.regs = mkTableRegs w.tc w.lb w.loff w.cv w.tpb w.tpo w.bpb w.bpo w.wb w.woff
    { w.rv0 with v_fill := .int .u32 (BitVec.ofNat 32 w.fill) } ∧
  0 < w.incr ∧ w.incr ∣ 2 ^ w.curr ∧ w.incr ∣ w.fill ∧ 0 < w.fill ∧ w.fill ≤ 2 ^ w.curr ∧ n = w.fill ∧
  MemMutRange s0.mem s1.mem w.tb
    (w.toff.toInt.toNat + 4 * w.nextOff) (w.toff.toInt.toNat + 4 * (w.nextOff + 2 ^ w.curr)) ∧
  (∀ m, w.fill ≤ m * w.incr → m * w.incr < 2 ^ w.curr →
    let idx := w.nextOff + ((w.huff >>> w.drop) + m * w.incr)
    Sem.readVal prog.tags s1.mem w.tb (Int64.ofInt (w.toff.toInt + 4 * idx)) (.int .u8) =
      some (.int .u8 (BitVec.ofNat 8 w.op)) ∧
    Sem.readVal prog.tags s1.mem w.tb (Int64.ofInt (w.toff.toInt + 4 * idx + 1)) (.int .u8) =
      some (.int .u8 (BitVec.ofNat 8 w.bits)) ∧
    Sem.readVal prog.tags s1.mem w.tb (Int64.ofInt (w.toff.toInt + 4 * idx + 2)) (.int .u16) =
      some (.int .u16 (BitVec.ofNat 16 w.val))) ∧
  (∀ idx, idx < w.nextOff + 2 ^ w.curr →
    (∀ m, w.fill ≤ m * w.incr → m * w.incr < 2 ^ w.curr → idx ≠ w.nextOff + ((w.huff >>> w.drop) + m * w.incr)) →
    SlotUnchanged prog.tags s0.mem s1.mem w.tb w.toff idx)

def pLoop8Inv (prog : Prog) (s0 : SymState) (n : Nat) (s1 : SymState) : Prop :=
  ∃ w : Loop8Wit, pLoop8InvCore prog s0 n s1 w

noncomputable def infbackTableAnnCfg (prog : Prog) : AnnConfig where
  stkVars := ["here", "count", "offs"]
  loops := fun
    | 0 => some ⟨loop0Inv prog, fun s => 16 - regNat s "len"⟩
    | 1 => some ⟨loop1Inv prog, fun s => regNat s "codes" - regNat s "sym"⟩
    | 2 => some ⟨loop2Inv prog, fun s => regNat s "max"⟩
    | 3 => some ⟨loop3Inv prog, fun s => regNat s "max" - regNat s "min"⟩
    | 4 => some ⟨loop4Inv prog, fun s => 16 - regNat s "len"⟩
    | 5 => some ⟨loop5Inv prog, fun s => 15 - regNat s "len"⟩
    | 6 => some ⟨loop6Inv prog, fun s => regNat s "codes" - regNat s "sym"⟩
    | 7 => some ⟨pLoop7Inv prog, fun s => 288 - regNat s "sym"⟩
    | 8 => some ⟨pLoop8Inv prog, fun s => regNat s "fill"⟩
    | 9 => some ⟨loop9Inv, fun s => regNat s "incr"⟩
    | 10 => some ⟨loop10Inv prog, fun s => regNat s "max" - (regNat s "curr" + regNat s "drop")⟩
    | _ => none

noncomputable def infbackTableAnn (prog : Prog) : AnnStmt :=
  annotateCStmt (infbackTableAnnCfg prog) inftreesTU_fn_inflate_table.body

theorem infbackTableAnn_erase (prog : Prog) :
    (infbackTableAnn prog).erase = inftreesTU_fn_inflate_table.body :=
  erase_annotateCStmt (infbackTableAnnCfg prog) inftreesTU_fn_inflate_table.body

noncomputable def infbackTableBodyList (prog : Prog) : List AnnStmt :=
  match inftreesTU_fn_inflate_table.body with
  | .block ss => (annotateCStmtListAux (infbackTableAnnCfg prog) 0 0 ss).1
  | _ => []

theorem infbackTableAnn_eq_block (prog : Prog) :
    infbackTableAnn prog = .block (infbackTableBodyList prog) := rfl

theorem annHasLabel_infbackTableBody (prog : Prog) (lbl : String) :
    AnnStmt.annHasLabelList lbl (infbackTableBodyList prog) = false := by
  have h1 := annHasLabel_eq_cstmtHasLabel_erase lbl (infbackTableAnn prog)
  rw [infbackTableAnn_erase, infbackTableAnn_eq_block] at h1
  exact h1.trans rfl

noncomputable def pLoop7BodyList (prog : Prog) : List AnnStmt :=
  match (infbackTableBodyList prog).drop 49 with
  | (.forLoop _ _ _ (.block ss) _ _) :: _ => ss
  | _ => []

noncomputable def pLoop8Ann (prog : Prog) : AnnStmt :=
  ((pLoop7BodyList prog).drop 5).headD .nop

theorem pLoop7BodyList_eq (prog : Prog) :
    pLoop7BodyList prog =
      (annotateCStmtListAux (infbackTableAnnCfg prog) loop7Idx.1 loop7Idx.2 rawLoop7Stmts).1 := rfl

theorem pLoop7BodyList_length (prog : Prog) : (pLoop7BodyList prog).length = 12 := by
  rw [pLoop7BodyList_eq, annotateCStmtListAux_length]; rfl

theorem drop_pLoop7_ne_nil (prog : Prog) {k : Nat} (hk : k < 12) :
    (pLoop7BodyList prog).drop k ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [List.length_drop, pLoop7BodyList_length, List.length_nil] at this
  omega

theorem infbackTable_take28_eq (prog : Prog) :
    (infbackTableBodyList prog).take 28 = (inflateTableBodyList prog).take 28 := rfl

theorem infbackTable_drop28_take7_eq (prog : Prog) :
    ((infbackTableBodyList prog).drop 28).take 7 = ((inflateTableBodyList prog).drop 28).take 7 := rfl

theorem infbackTable_drop35_take14_eq (prog : Prog) :
    ((infbackTableBodyList prog).drop 35).take 14 = ((inflateTableBodyList prog).drop 35).take 14 := rfl

theorem infbackTable_drop49_eq (prog : Prog) :
    (infbackTableBodyList prog).drop 49 =
      .forLoop none none none (.block (pLoop7BodyList prog))
        (pLoop7Inv prog) (fun s => 288 - regNat s "sym") ::
      (inflateTableBodyList prog).drop 50 := rfl

theorem pLoop7_take2_eq (prog : Prog) :
    (pLoop7BodyList prog).take 2 = (loop7BodyList prog).take 2 := rfl

theorem pLoop7_drop2_eq (prog : Prog) :
    (pLoop7BodyList prog).drop 2 =
      ((loop7BodyList prog).drop 2).take 3 ++ (pLoop8Ann prog :: (loop7BodyList prog).drop 6) := rfl

/-! ## 3. Stages 1 & 2 (`p_stage1_vc`, `p_stage2_vc`) -/

private noncomputable def maxZeroBlockList (prog : Prog) : List AnnStmt :=
  match ((inflateTableBodyList prog).drop 29).headD .nop with
  | .ifStmt _ (.block ss) _ => ss
  | _ => []

private theorem p_stage1_max_zero_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init m3 : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (fr : TableFrame ctx) (k : ContPost) (root1 : Nat)
    (hk_ret : ∀ rv m_ret os_ret,
      InfbackTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    {hv3 : FieldVals}
    (heff3 : fr.eff m3)
    (hh3 : StructAt prog.tags m3 fr.hereBid 0 codeCTySchema true hv3)
    (hv_op : hv3 "op" = some (.int .u8 (BitVec.ofNat 8 64)))
    (hv_bi : hv3 "bits" = some (.int .u8 (BitVec.ofNat 8 1)))
    (hv_va : hv3 "val" = some (.int .u16 (BitVec.ofNat 16 0)))
    (htp3 : Sem.readVal prog.tags m3 ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff)) :
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits 16),
          v_sym := .int .u32 ctx.codesVal,
          v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
          v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits root1) },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m3, os⟩
      ((maxZeroBlockList prog).drop 3) := by
  have hcap400 := ctx.cap_ge_400
  have hhere_ne_tp : fr.hereBid ≠ ctx.tpb := fun h => fr.not_stk_of_init_some ctx.htpb_blk (h ▸ Or.inl rfl)
  have hhere_ne_tb : fr.hereBid ≠ ctx.tb := fun h => fr.not_stk_of_init_some ctx.htb_blk (h ▸ Or.inl rfl)
  have htbl3 : ArraySlice prog.tags m3 ctx.tb ctx.toff codeCTy ctx.cap true := fr.arraySlice_tb heff3
  have hadd1 := evalPtrAdd_codeCTy (cfg := zlibPointerConfig) htbl3 (show 1 ≤ ctx.cap by omega)
  obtain ⟨m4, hwr_tp1, hmut_tp1, hrd_tp1⟩ :=
    typedCell_write_ptr (fr.typedCell_tpb heff3) (pb := ctx.tb) (poff := Int64.ofInt (ctx.toff.toInt + 4 * 1))
  have heff4 : fr.eff m4 :=
    heff3.step_memMutRange_gen hmut_tp1
      (by rcases (fr.typedCell_tpb heff3) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; simp [hb])
      (Or.inr mem_mutRanges_tpb)
  have hh4 : StructAt prog.tags m4 fr.hereBid 0 codeCTySchema true hv3 :=
    hh3.of_blocks_eq (hmut_tp1.2.1 fr.hereBid hhere_ne_tp)
  have htbl4 : ArraySlice prog.tags m4 ctx.tb ctx.toff codeCTy ctx.cap true := fr.arraySlice_tb heff4
  obtain ⟨bs0, m5, hrb0, hbs0_len, hwb0, hmut_c0, hc0_op, hc0_bi, hc0_va⟩ :=
    code_copy_agg hh4 hv_op hv_bi hv_va htbl4 (show 0 < ctx.cap by omega)
  have htoff0 : Int64.ofInt (ctx.toff.toInt + 4 * (0 : Nat)) = ctx.toff := by simp [Int64.ofInt_toInt]
  rw [htoff0] at hwb0
  have heff5 : fr.eff m5 :=
    heff4.step_memMutRange_gen hmut_c0 (by rcases htbl4.blkProps with ⟨bk, hb, _⟩; simp [hb])
      (Or.inr (mem_mutRanges_tb (by omega) (by omega)))
  have htp5 : Sem.readVal prog.tags m5 ctx.tpb ctx.tpo huffCodeCTy.ptr =
      some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 1))) := by
    rcases (fr.typedCell_tpb heff4) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
    injection hpt with h1 h2; subst h1 h2
    have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
    rw [hsz8] at htpin; have htpinB := inBounds_iff.mp htpin
    rw [readVal_eq_of_memMutRange_disj_bytes hmut_c0 htpbk ctx.hdisj_tp_tb htpinB.1 (inBounds_iff.mp ctx.htb_inB).1
      (by omega) (by omega) htpinB.1 (Nat.le_refl _) (by rw [hsz8]; exact Nat.le_refl _) htpinB.2]
    exact hrd_tp1
  have hslot0_m5 : SlotValid prog.tags m5 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) 0 :=
    ⟨64, 1, 0, hc0_op, hc0_bi, hc0_va, by omega, by omega, by omega,
      codeSlotEntryValid_invalid (by omega) (by omega) (by simp)⟩
  have htbl5 : ArraySlice prog.tags m5 ctx.tb ctx.toff codeCTy ctx.cap true := fr.arraySlice_tb heff5
  have hadd2 := evalPtrAdd_codeCTy_from (cfg := zlibPointerConfig) htbl5 (show 1 + 1 ≤ ctx.cap by omega)
  obtain ⟨m6, hwr_tp2, hmut_tp2, hrd_tp2⟩ :=
    typedCell_write_ptr (fr.typedCell_tpb heff5) (pb := ctx.tb) (poff := Int64.ofInt (ctx.toff.toInt + 4 * 2))
  have heff6 : fr.eff m6 :=
    heff5.step_memMutRange_gen hmut_tp2
      (by rcases (fr.typedCell_tpb heff5) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; simp [hb])
      (Or.inr mem_mutRanges_tpb)
  have hh6 : StructAt prog.tags m6 fr.hereBid 0 codeCTySchema true hv3 :=
    (hh4.of_blocks_eq (hmut_c0.2.1 fr.hereBid hhere_ne_tb)).of_blocks_eq (hmut_tp2.2.1 fr.hereBid hhere_ne_tp)
  have htbl6 : ArraySlice prog.tags m6 ctx.tb ctx.toff codeCTy ctx.cap true := fr.arraySlice_tb heff6
  obtain ⟨bs1, m7, hrb1, hbs1_len, hwb1, hmut_c1, hc1_op, hc1_bi, hc1_va⟩ :=
    code_copy_agg hh6 hv_op hv_bi hv_va htbl6 (show 1 < ctx.cap by omega)
  have heff7 : fr.eff m7 :=
    heff6.step_memMutRange_gen hmut_c1 (by rcases htbl6.blkProps with ⟨bk, hb, _⟩; simp [hb])
      (Or.inr (mem_mutRanges_tb (by omega) (by omega)))
  have hslot0_m7 : SlotValid prog.tags m7 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) 0 := by
    rcases htbl5.blkProps with ⟨tbk5, htbk5, _, htin5, _⟩
    rcases htbl6.blkProps with ⟨tbk6, htbk6, _, htin6, _⟩
    rw [sizeofTy_codeCTy, Nat.mul_comm] at htin5 htin6
    have hs6 := hslot0_m5.of_memMut_disj_bytes htbk5 htin5 hmut_tp2 ctx.hdisj_tp_tb
      (inBounds_iff.mp ctx.htpb_inB).1 (Nat.le_refl _) (Nat.le_refl _) (by omega)
    exact hs6.of_memMut_slot_ne htbk6 htin6 hmut_c1 (by omega) (by omega)
  have hslot1_m7 : SlotValid prog.tags m7 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) 1 :=
    ⟨64, 1, 0, hc1_op, hc1_bi, hc1_va, by omega, by omega, by omega,
      codeSlotEntryValid_invalid (by omega) (by omega) (by simp)⟩
  have htp7 : Sem.readVal prog.tags m7 ctx.tpb ctx.tpo huffCodeCTy.ptr =
      some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 2))) := by
    rcases (fr.typedCell_tpb heff6) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
    injection hpt with h1 h2; subst h1 h2
    have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
    rw [hsz8] at htpin; have htpinB := inBounds_iff.mp htpin
    rw [readVal_eq_of_memMutRange_disj_bytes hmut_c1 htpbk ctx.hdisj_tp_tb htpinB.1 (inBounds_iff.mp ctx.htb_inB).1
      (by omega) (by omega) htpinB.1 (Nat.le_refl _) (by rw [hsz8]; exact Nat.le_refl _) htpinB.2]
    exact hrd_tp2
  obtain ⟨m8, hwr_bp, hmut_bp, hrd_bp⟩ := typedCell_write_u32 (fr.typedCell_bpb heff7) (BitVec.ofNat 32 1)
  have heff8 : fr.eff m8 :=
    heff7.step_memMutRange_gen hmut_bp
      (by rcases (fr.typedCell_bpb heff7) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; simp [hb])
      (Or.inr mem_mutRanges_bpb)
  have htp8 : Sem.readVal prog.tags m8 ctx.tpb ctx.tpo huffCodeCTy.ptr =
      some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 2))) := by
    rcases (fr.typedCell_tpb heff7) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
    injection hpt with h1 h2; subst h1 h2
    have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
    rw [hsz8] at htpin; have htpinB := inBounds_iff.mp htpin
    rw [readVal_eq_of_memMutRange_disj_bytes hmut_bp htpbk ctx.hdisj_tp_bp htpinB.1 (inBounds_iff.mp ctx.hbpb_inB).1
      (Nat.le_refl _) (Nat.le_refl _) htpinB.1 (Nat.le_refl _) (by rw [hsz8]; exact Nat.le_refl _) htpinB.2]
    exact htp7
  have htbl7 := fr.arraySlice_tb heff7
  have hslots_m8 : ∀ i < 2, SlotValid prog.tags m8 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) i := by
    intro i hi
    rcases htbl7.blkProps with ⟨tbk, htbk, _, htin, _⟩
    rw [sizeofTy_codeCTy, Nat.mul_comm] at htin
    have hsi : SlotValid prog.tags m7 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) i := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl; exact hslot0_m7; exact hslot1_m7
    exact hsi.of_memMut_disj_bytes htbk htin hmut_bp ctx.hdisj_bp_tb
      (inBounds_iff.mp ctx.hbpb_inB).1 (Nat.le_refl _) (Nat.le_refl _) (by omega)
  have htp_blk3 : ∃ blk, m3.blocks ctx.tpb = some blk := by
    rcases (fr.typedCell_tpb heff3) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; exact ⟨bk, hb⟩
  have htp_blk5 : ∃ blk, m5.blocks ctx.tpb = some blk := by
    rcases (fr.typedCell_tpb heff5) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; exact ⟨bk, hb⟩
  have hbp_blk7 : ∃ blk, m7.blocks ctx.bpb = some blk := by
    rcases (fr.typedCell_bpb heff7) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; exact ⟨bk, hb⟩
  have hhh_blk4 : ∃ blk, m4.blocks fr.hereBid = some blk := by rcases hh4.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have hhh_blk6 : ∃ blk, m6.blocks fr.hereBid = some blk := by rcases hh6.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have htb_blk4 : ∃ blk, m4.blocks ctx.tb = some blk := by rcases htbl4.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have htb_blk6 : ∃ blk, m6.blocks ctx.tb = some blk := by rcases htbl6.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have hbin := inBounds_iff.mp ctx.htb_inB
  have hszlt := ctx.tblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hdisj_tp_tb0 : ctx.tpb ≠ ctx.tb ∨ ctx.tpo.toInt + (8 : Nat) ≤ ctx.toff.toInt ∨
      ctx.toff.toInt + (4 : Nat) ≤ ctx.tpo.toInt := by
    rcases ctx.hdisj_tp_tb with hne | h1 | h2
    · exact Or.inl hne
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have hdisj_tp_tb1 : ctx.tpb ≠ ctx.tb ∨
      ctx.tpo.toInt + (8 : Nat) ≤ (Int64.ofInt (ctx.toff.toInt + 4 * 1)).toInt ∨
      (Int64.ofInt (ctx.toff.toInt + 4 * 1)).toInt + (4 : Nat) ≤ ctx.tpo.toInt := by
    have ho1 : (Int64.ofInt (ctx.toff.toInt + 4 * 1)).toInt = ctx.toff.toInt + 4 :=
      int64_ofInt_toInt (by omega) (by omega)
    rw [ho1]
    rcases ctx.hdisj_tp_tb with hne | h1 | h2
    · exact Or.inl hne
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have h1_vai : Sem.valAsInt? (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) = some (.i32, 1) :=
    valAsInt_i32 1 (by omega) (by omega)
  have hbin_ptr1 : Sem.applyBinary zlibPointerConfig prog.tags m3 .add
      (.ptr ctx.tb ctx.toff) codeCTy.ptr (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) =
      some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 1)), codeCTy.ptr) := by
    unfold Sem.applyBinary; simp only [CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, h1_vai]
    simpa using congrArg (Option.map fun x => (x, codeCTy.ptr)) hadd1
  have hbin_ptr2 : Sem.applyBinary zlibPointerConfig prog.tags m5 .add
      (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 1))) codeCTy.ptr (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) =
      some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 2)), codeCTy.ptr) := by
    unfold Sem.applyBinary; simp only [CTy.isPtr, CTy.unqual, Bool.true_or, ↓reduceIte, h1_vai]
    simpa using congrArg (Option.map fun x => (x, codeCTy.ptr)) hadd2
  have htp3' : Sem.readVal prog.tags m3 ctx.tpb ctx.tpo codeCTy.ptr = some (.ptr ctx.tb ctx.toff) := htp3
  have htp5' : Sem.readVal prog.tags m5 ctx.tpb ctx.tpo codeCTy.ptr =
      some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 1))) := htp5
  have hadd_ne_eq : (BinOp.add == BinOp.eq || BinOp.add == BinOp.ne) = false := rfl
  have hwr_tp1' : Sem.writeVal m3 ctx.tpb ctx.tpo codeCTy.ptr (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 1))) = some m4 := hwr_tp1
  have hwr_tp2' : Sem.writeVal m5 ctx.tpb ctx.tpo codeCTy.ptr (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 2))) = some m6 := hwr_tp2
  have hwb1' : m6.writeBytes ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 1)) bs1 = some m7 := hwb1
  have hcode_agg : isAggTy codeCTy = true := rfl
  have hpc1u : vcPureCast? (.int .u32) (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits 1)) := rfl
  dsimp only [maxZeroBlockList, inflateTableBodyList, inftreesTU_fn_inflate_table, inflateTableAnnCfg,
    annotateCStmtAux, annotateCStmtListAux, List.append, List.contains, List.elem, List.any,
    List.drop, List.headD]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_deref_mk, vcExprL_deref_mk]
  unfold vcExprR
  simp only [vcExprL_paren_mk, vcExprL_deref_mk, vcExprR_var_mk, vcExprAgg_var_mk, vcVarCont_some,
    RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.intKind?,
    List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
    hadd_ne_eq, Bool.and_false, Bool.false_eq_true,
    vcIncDecPlaceFinish, htp_blk3, htp3', vcBinary, hbin_ptr1, hwr_tp1',
    hcode_agg, vcReadAggPlace, sizeofTy_codeCTy, hhh_blk4, hrb0,
    vcWriteAggPlace, htb_blk4, hbs0_len, hwb0]
  refine ⟨
    (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact Or.inl hhere_ne_tp.symm),
    (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; rw [sizeofTy_ptr]; exact hdisj_tp_tb0), ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_deref_mk, vcExprL_deref_mk]
  unfold vcExprR
  simp only [vcExprL_paren_mk, vcExprL_deref_mk, vcExprR_var_mk, vcExprAgg_var_mk, vcVarCont_some,
    RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.intKind?,
    List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
    hadd_ne_eq, Bool.and_false, Bool.false_eq_true,
    vcIncDecPlaceFinish, htp_blk5, htp5', vcBinary, hbin_ptr2, hwr_tp2',
    hcode_agg, vcReadAggPlace, sizeofTy_codeCTy, hhh_blk6, hrb1,
    vcWriteAggPlace, htb_blk6, hbs1_len, hwb1']
  refine ⟨
    (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact Or.inl hhere_ne_tp.symm),
    (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; rw [sizeofTy_ptr]; exact hdisj_tp_tb1), ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_deref_mk, vcExprL_deref_mk]
  simp only [vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, ↓reduceIte, isScalarPlaceTy, CTy.unqual, CTy.decay,
    List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
    isAggTy, Bool.false_eq_true, Sem.ofIntCast, vcAssignPlaceFinish, Sem.assignOpToBin?,
    vcCast_int, hpc1u, valScalarTyped_u32_eq, hbp_blk7]
  have hwr_bp' : Sem.writeVal m7 ctx.bpb ctx.bpo (.int .u32) (.int .u32 (BitVec.ofNat IntKind.u32.bits 1)) = some m8 := hwr_bp
  rw [hwr_bp']; dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  simp only [vcExprR_lit_mk, Sem.ofIntCast, vcCast_int, vcPureCast_i32_of_i32,
    isVoid_int, Bool.false_eq_true, ↓reduceIte]
  apply hk_ret
  have hexit_eff := fr.to_exit_eff heff8
  have hfree_eq := freeStack_three_eq_dropBlks fr heff8
  let m_ret := m8.freeStack [fr.offsBid, fr.countBid, fr.hereBid]
  have htp_ret : Sem.readVal prog.tags m_ret ctx.tpb ctx.tpo huffCodeCTy.ptr =
      some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * 2))) := by
    dsimp only [m_ret]; rw [hfree_eq, readVal_eq_of_blocks_eq prog.tags
      (dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.htpb_blk))]; exact htp8
  have hbp_ret : Sem.readVal prog.tags m_ret ctx.bpb ctx.bpo (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 1)) := by
    dsimp only [m_ret]; rw [hfree_eq, readVal_eq_of_blocks_eq prog.tags
      (dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.hbpb_blk))]; exact hrd_bp
  have ho2 : (Int64.ofInt (ctx.toff.toInt + 4 * 2)).toInt = ctx.toff.toInt + 4 * ((2 : Nat) : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hslots_ret : ∀ i < 2, SlotValid prog.tags m_ret ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) i :=
    fun i hi => (hslots_m8 i hi).of_blocks_eq (by
      dsimp only [m_ret]; rw [hfree_eq]; exact dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.htb_blk))
  have hctv_ret : CodeTableValid prog.tags m_ret (.ptr ctx.tb ctx.toff) 1 2 (decide (ctx.typeCode.toNat = 2)) := by
    obtain ⟨blk_r, hbr, hmeta, _⟩ := hexit_eff.2.2.2.1 ctx.tb ctx.tblk ctx.htb_blk
      (Or.inl (mem_mutRanges_tb (lo := ctx.toff.toInt.toNat) (hi := ctx.toff.toInt.toNat) (Nat.le_refl _) (by omega)).1) id
    exact ⟨by omega, by omega, by omega, by omega, ctx.tb, ctx.toff, blk_r, rfl, hbr,
      inBounds_iff.mpr ⟨hbin.1, by rw [hmeta.1]; omega⟩,
      by simpa [Mem.isAligned, hmeta.2.2.2.2] using ctx.htb_al, hslots_ret⟩
  exact post_infback_ok_of_exit ctx hexit_eff htp_ret hbp_ret ho2
    (by omega) ctx.h1_r0 (by omega) (by omega) (by omega)
    (fun _ => by omega) (fun _ => by omega) (fun _ => by omega) hslots_ret
    (tableBitsPrefix_of_root_one_used_two hctv_ret)

private theorem p_stage1_max_zero_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init m : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (fr : TableFrame ctx) (k : ContPost) (root1 : Nat)
    (hk_ret : ∀ rv m_ret os_ret,
      InfbackTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    (heff : fr.eff m)
    (hhere : StructAt prog.tags m fr.hereBid 0 codeCTySchema true FieldVals.empty)
    (htp : Sem.readVal prog.tags m ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff)) :
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits 16),
          v_sym := .int .u32 ctx.codesVal,
          v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits 0),
          v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits root1) },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
      (((inflateTableBodyList prog).drop 29).take 6) := by
  have hhere_ne_tp : fr.hereBid ≠ ctx.tpb := fun h => fr.not_stk_of_init_some ctx.htpb_blk (h ▸ Or.inl rfl)
  have hhere_blk : ∃ blk, m.blocks fr.hereBid = some blk := by rcases hhere.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  obtain ⟨m1, hwr1, hh1, hmut1⟩ := hhere.writeField_some (fld := "op")
    (fd := ⟨"op", 0, .int .u8, 1, 1⟩) rfl rfl ⟨BitVec.ofNat 8 64, rfl⟩
  have heff1 : fr.eff m1 := heff.step_memMutRange_gen hmut1
    (by rcases hhere_blk with ⟨bk, hb⟩; simp [hb]) (Or.inl (Or.inl rfl))
  obtain ⟨m2, hwr2, hh2, hmut2⟩ := hh1.writeField_some (fld := "bits")
    (fd := ⟨"bits", 1, .int .u8, 1, 1⟩) rfl rfl ⟨BitVec.ofNat 8 1, rfl⟩
  have heff2 : fr.eff m2 := heff1.step_memMutRange_gen hmut2
    (by rcases hh1.cell with ⟨bk, hb, _⟩; simp [hb]) (Or.inl (Or.inl rfl))
  obtain ⟨m3, hwr3, hh3, hmut3⟩ := hh2.writeField_some (fld := "val")
    (fd := ⟨"val", 2, .int .u16, 2, 2⟩) rfl rfl ⟨BitVec.ofNat 16 0, rfl⟩
  have heff3 : fr.eff m3 := heff2.step_memMutRange_gen hmut3
    (by rcases hh2.cell with ⟨bk, hb, _⟩; simp [hb]) (Or.inl (Or.inl rfl))
  have hmut_h : MemMutRange m m3 fr.hereBid 0 4 := by
    dsimp only at hmut1 hmut2 hmut3
    have h0i : (0 : Int64).toInt = 0 := rfl
    rw [h0i] at hmut1 hmut2 hmut3
    exact ((hmut1.widen (by omega) (by omega)).trans (hmut2.widen (by omega) (by omega))).trans
      (hmut3.widen (by omega) (by omega))
  have htp3 : Sem.readVal prog.tags m3 ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) :=
    (readVal_tpb_of_memMut_ne hmut_h hhere_ne_tp.symm).trans htp
  have hfl_op : fieldLayout? prog.tags codeCTy "op" = some (0, .int .u8) :=
    hhere.layoutOK.fieldLayoutSome ⟨"op", 0, .int .u8, 1, 1⟩ (by simp [codeCTySchema, codeSchema])
  have hfl_bi : fieldLayout? prog.tags codeCTy "bits" = some (1, .int .u8) :=
    hhere.layoutOK.fieldLayoutSome ⟨"bits", 1, .int .u8, 1, 1⟩ (by simp [codeCTySchema, codeSchema])
  have hfl_va : fieldLayout? prog.tags codeCTy "val" = some (2, .int .u16) :=
    hhere.layoutOK.fieldLayoutSome ⟨"val", 2, .int .u16, 2, 2⟩ (by simp [codeCTySchema, codeSchema])
  have hhh_blk1 : ∃ blk, m1.blocks fr.hereBid = some blk := by rcases hh1.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have hhh_blk2 : ∃ blk, m2.blocks fr.hereBid = some blk := by rcases hh2.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have hpc64 : vcPureCast? (.int .u8) (.int .i32 (BitVec.ofInt IntKind.i32.bits 64)) = some (.int .u8 (BitVec.ofNat IntKind.u8.bits 64)) := rfl
  have hpc1 : vcPureCast? (.int .u8) (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) = some (.int .u8 (BitVec.ofNat IntKind.u8.bits 1)) := rfl
  have hpc0 : vcPureCast? (.int .u16) (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) = some (.int .u16 (BitVec.ofNat IntKind.u16.bits 0)) := rfl
  simp only [val_u8_ofNat_eq] at hwr1 hwr2
  simp only [val_u16_ofNat_eq] at hwr3
  dsimp only [inflateTableBodyList, inftreesTU_fn_inflate_table, inflateTableAnnCfg,
    annotateCStmtAux, annotateCStmtListAux, List.append, List.contains, List.elem, List.any,
    List.drop, List.take]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  vc_tstep; vc_split
  · intro _
    unfold vcStmtGen
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
    simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_lit_mk,
      RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, ↓reduceIte, hfl_op, isAggTy, CTy.unqual, Bool.false_eq_true,
      Sem.ofIntCast, vcCast_int, hpc64, vcPureCast_u8_of_u8,
      vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, hhere_blk,
      List.not_mem_nil, false_implies, forall_const, true_and]
    rw [hwr1]; dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
    simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_lit_mk,
      RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, ↓reduceIte, hfl_bi, isAggTy, CTy.unqual, Bool.false_eq_true,
      Sem.ofIntCast, vcCast_int, hpc1, vcPureCast_u8_of_u8,
      vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, hhh_blk1,
      List.not_mem_nil, false_implies, forall_const, true_and]
    rw [hwr2]; dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
    simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_lit_mk,
      RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, ↓reduceIte, hfl_va, isAggTy, CTy.unqual, Bool.false_eq_true,
      Sem.ofIntCast, vcCast_int, hpc0, vcPureCast_u16_of_u16,
      vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u16_eq, hhh_blk2,
      List.not_mem_nil, false_implies, forall_const, true_and]
    rw [hwr3]; dsimp only
    exact p_stage1_max_zero_tail userExt ctx fr _ root1 hk_ret heff3 hh3
      (by simp [FieldVals.set]) (by simp [FieldVals.set]) (by simp [FieldVals.set]) htp3
  · intro hne; exact False.elim (hne rfl)

private theorem stage1_step28_29_mx_pos_iff {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (fr : TableFrame ctx) (m : Mem) (k : ContPost) {mx : Nat}
    (hmx1 : 1 ≤ mx) (hmx15 : mx ≤ 15) :
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { v_len := .int .u32 (BitVec.ofNat 32 16),
          v_sym := .int .u32 ctx.codesVal,
          v_max := .int .u32 (BitVec.ofNat 32 mx),
          v_root := .int .u32 (BitVec.ofNat 32 ctx.root0) },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
      (((inflateTableBodyList prog).drop 28).take 7) ↔
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { v_len := .int .u32 (BitVec.ofNat 32 16),
          v_sym := .int .u32 ctx.codesVal,
          v_max := .int .u32 (BitVec.ofNat 32 mx),
          v_root := .int .u32 (BitVec.ofNat 32 (if ctx.root0 > mx then mx else ctx.root0)) },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
      (((inflateTableBodyList prog).drop 30).take 5) := by
  let root1 := if ctx.root0 > mx then mx else ctx.root0
  change _ ↔ vcStmtListGen true prog zlibPointerConfig
    (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
    (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
    ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
      ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
      { v_len := .int .u32 (BitVec.ofNat 32 16),
        v_sym := .int .u32 ctx.codesVal,
        v_max := .int .u32 (BitVec.ofNat 32 mx),
        v_root := .int .u32 (BitVec.ofNat 32 root1) },
     mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
    (((inflateTableBodyList prog).drop 30).take 5)
  simp only [val_u32_ofNat_eq]
  have hr0_15 := ctx.hr0_15
  have step29 : ∀ r1 : Nat, r1 ≤ 15 →
      (vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
        (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
          { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits 16),
            v_sym := .int .u32 ctx.codesVal,
            v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
            v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits r1) },
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
        (((inflateTableBodyList prog).drop 29).take 6) ↔
      vcStmtListGen true prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
        (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
        ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
          { v_len := .int .u32 (BitVec.ofNat IntKind.u32.bits 16),
            v_sym := .int .u32 ctx.codesVal,
            v_max := .int .u32 (BitVec.ofNat IntKind.u32.bits mx),
            v_root := .int .u32 (BitVec.ofNat IntKind.u32.bits r1) },
         mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
        (((inflateTableBodyList prog).drop 30).take 5)) := by
    intro r1 _
    dsimp only [inflateTableBodyList, inftreesTU_fn_inflate_table, inflateTableAnnCfg,
      annotateCStmtAux, annotateCStmtListAux, List.append, List.contains, List.elem, List.any,
      List.drop, List.take]
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    simp only [vcExprR_binary_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some,
      RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay,
      List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
      Sem.ofIntCast, vcBinary_u32_eq_i32_zero (a := mx) (by omega),
      decide_eq_false (show mx ≠ 0 by omega), vcBranch_i32_zero]
  dsimp only [inflateTableBodyList, inftreesTU_fn_inflate_table, inflateTableAnnCfg,
    annotateCStmtAux, annotateCStmtListAux, List.append, List.contains, List.elem, List.any,
    List.drop, List.take]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  simp only [vcExprR_binary_mk, vcExprR_var_mk, vcVarCont_some,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    vcBinary_u32_gt_u32 (show ctx.root0 < 2 ^ 32 by omega) (show mx < 2 ^ 32 by omega)]
  by_cases hgt : ctx.root0 > mx
  · have hroot1 : root1 = mx := by dsimp only [root1]; simp [hgt]
    simp only [decide_eq_true hgt, ↓reduceIte, vcBranch_i32_one,
      vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk, vcExprR_var_mk, vcVarCont_some,
      vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some,
      RegEnv.lookup, RegEnv.set, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true,
      isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
      List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
      Sem.assignOpToBin?, vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq,
      vcBindVal_int, forall_eq]
    rw [hroot1]
    exact step29 mx hmx15
  · have hroot1 : root1 = ctx.root0 := by dsimp only [root1]; simp [hgt]
    simp only [decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte, vcBranch_i32_zero]
    rw [hroot1]
    exact step29 ctx.root0 hr0_15

theorem p_stage1_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (k : ContPost)
    (hk_ret : ∀ rv m_ret os_ret,
      InfbackTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    (hk_norm : ∀ s', Stage1Post ctx s' → k.normal s')
    {s : SymState} (hs0 : Stage0Post ctx s) :
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k s
      (((infbackTableBodyList prog).drop 28).take 7) := by
  rw [infbackTable_drop28_take7_eq]
  have hs0_orig := hs0
  rcases hs0 with ⟨fr, mx, hos, hstk, hregs, heff, hmx15, hmx_ok, _, _, hhere, htp, _⟩
  by_cases hmx0 : mx = 0
  · cases s with | mk regs stk m os' =>
    dsimp only at hos hstk hregs heff hhere htp
    cases hos; subst hstk hregs hmx0
    have hr0_pos := ctx.h1_r0; have hr0_15 := ctx.hr0_15
    dsimp only [inflateTableBodyList, inftreesTU_fn_inflate_table, inflateTableAnnCfg,
      annotateCStmtAux, annotateCStmtListAux, List.append, List.contains, List.elem, List.any,
      List.drop, List.take]
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    vc_tstep; vc_split
    · intro _
      vc_tstep; vc_bind
      exact p_stage1_max_zero_vc userExt ctx fr k 0 hk_ret heff hhere htp
    · intro hle
      simp only [BitVec.toNat_ofNat, IntKind.bits,
        Nat.mod_eq_of_lt (show ctx.root0 < 2 ^ 32 by omega)] at hle
      omega
  · have hmx1 : 1 ≤ mx := by rcases hmx_ok with rfl | ⟨h1, _⟩; exact False.elim (hmx0 rfl); exact h1
    let k1 : ContPost :=
      { k with
        onReturn := fun rv m_ret os_ret =>
          FrozenInflateTablePost prog gEnv m0 os0 m_init os
            [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
             .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
            rv m_ret os_ret }
    have h1 := stage1_vc userExt ctx k1 (fun _ _ _ hp => hp) hk_norm hs0_orig
    cases s with | mk regs stk m os' =>
    dsimp only at hos hstk hregs
    cases hos; subst hstk hregs
    have h1' := (stage1_step28_29_mx_pos_iff userExt ctx fr m k1 hmx1 hmx15).mp h1
    refine (stage1_step28_29_mx_pos_iff userExt ctx fr m k hmx1 hmx15).mpr ?_
    have hok30 : onlyNonzeroRetList (((inflateTableBodyList prog).drop 30).take 5) = true := rfl
    exact vcStmtListGen_mono_nonzero_ret (k1 := k1) (k2 := k) hok30
      (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx)
      (fun rv m' os' hne hp => hk_ret rv m' os' (infbackTablePost_of_nonzero hne hp))
      (fun _ _ hx => hx) h1'

theorem p_stage2_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (k : ContPost)
    (hk_ret : ∀ rv m_ret os_ret,
      InfbackTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    (hk_norm : ∀ s', Stage2Post ctx s' → k.normal s')
    {s : SymState} (hs1 : Stage1Post ctx s) :
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k s
      (((infbackTableBodyList prog).drop 35).take 14) := by
  rw [infbackTable_drop35_take14_eq]
  let k1 : ContPost :=
    { k with
      onReturn := fun rv m_ret os_ret =>
        FrozenInflateTablePost prog gEnv m0 os0 m_init os
          [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
           .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
          rv m_ret os_ret }
  have h2 := stage2_vc userExt ctx k1 (fun _ _ _ hp => hp) hk_norm hs1
  have hok35 : onlyNonzeroRetList (((inflateTableBodyList prog).drop 35).take 14) = true := rfl
  exact vcStmtListGen_mono_nonzero_ret (k1 := k1) (k2 := k) hok35
    (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx)
    (fun rv m' os' hne hp => hk_ret rv m' os' (infbackTablePost_of_nonzero hne hp))
    (fun _ _ hx => hx) h2

/-! ## 4. Post-Loop-7 Exit (`p_stage3_post_loop7`) & Loop 8 (`p_stage3_loop8`) -/

private theorem p_stage3_post_finish {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init m_fin : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (fr : TableFrame ctx) (k : ContPost)
    (hk_ret : ∀ rv m_ret os_ret,
      InfbackTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    {rv : TableRegVals} {root used : Nat}
    (hv_root : rv.v_root = .int .u32 (BitVec.ofNat IntKind.u32.bits root))
    (hv_used : rv.v_used = .int .u32 (BitVec.ofNat IntKind.u32.bits used))
    (h1r : 1 ≤ root) (hr0 : root ≤ ctx.root0) (hr15 : root ≤ 15)
    (hpow : 2 ^ root ≤ used) (hcap : used ≤ ctx.cap) (hused_lt : used < 2 ^ 32)
    (hc0 : ctx.typeCode.toNat = 0 → used ≤ 128)
    (hc1 : ctx.typeCode.toNat = 1 → used ≤ 1332)
    (hc2 : ctx.typeCode.toNat = 2 → used ≤ 400)
    (heff_f : fr.eff m_fin)
    (htp_f : Sem.readVal prog.tags m_fin ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (hslots_f : ∀ i < used, SlotValid prog.tags m_fin ctx.tb ctx.toff root used (decide (ctx.typeCode.toNat = 2)) i)
    (hpref_f : TableBitsPrefix prog.tags m_fin (.ptr ctx.tb ctx.toff) root used) :
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv,
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m_fin, os⟩
      ((inflateTableBodyList prog).drop 51) := by
  have htbl_f := fr.arraySlice_tb heff_f
  have hadd_u := evalPtrAdd_codeCTy (cfg := zlibPointerConfig) htbl_f hcap
  obtain ⟨m1, hwr_tp, hmut_tp, hrd_tp⟩ :=
    typedCell_write_ptr (fr.typedCell_tpb heff_f) (pb := ctx.tb) (poff := Int64.ofInt (ctx.toff.toInt + 4 * used))
  have heff1 : fr.eff m1 :=
    heff_f.step_memMutRange_gen hmut_tp
      (by rcases (fr.typedCell_tpb heff_f) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; simp [hb])
      (Or.inr mem_mutRanges_tpb)
  obtain ⟨m2, hwr_bp, hmut_bp, hrd_bp⟩ :=
    typedCell_write_u32 (fr.typedCell_bpb heff1) (BitVec.ofNat 32 root)
  have heff2 : fr.eff m2 :=
    heff1.step_memMutRange_gen hmut_bp
      (by rcases (fr.typedCell_bpb heff1) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; simp [hb])
      (Or.inr mem_mutRanges_bpb)
  have htp_m2 : Sem.readVal prog.tags m2 ctx.tpb ctx.tpo huffCodeCTy.ptr =
      some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * used))) := by
    rcases (fr.typedCell_tpb heff1) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
    injection hpt with h1 h2; subst h1 h2
    have htpinB := inBounds_iff.mp htpin
    have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
    rw [hsz8] at htpinB
    have hbp0 : 0 ≤ ctx.bpo.toInt := (inBounds_iff.mp ctx.hbpb_inB).1
    rw [readVal_eq_of_memMutRange_disj_bytes hmut_bp htpbk ctx.hdisj_tp_bp htpinB.1 hbp0
      (Nat.le_refl _) (Nat.le_refl _) htpinB.1 (Nat.le_refl _) (by rw [hsz8]; exact Nat.le_refl _) htpinB.2]
    exact hrd_tp
  have htbl1 := fr.arraySlice_tb heff1
  have hslots_m2 : ∀ i < used, SlotValid prog.tags m2 ctx.tb ctx.toff root used (decide (ctx.typeCode.toNat = 2)) i := by
    intro i hi
    rcases htbl_f.blkProps with ⟨tbk0, htbk0, _, htin0, _⟩
    rcases htbl1.blkProps with ⟨tbk1, htbk1, _, htin1, _⟩
    rw [sizeofTy_codeCTy, Nat.mul_comm] at htin0 htin1
    have hs1 := (hslots_f i hi).of_memMut_disj_bytes htbk0 htin0 hmut_tp ctx.hdisj_tp_tb
      (inBounds_iff.mp ctx.htpb_inB).1 (Nat.le_refl _) (Nat.le_refl _) (by omega)
    exact hs1.of_memMut_disj_bytes htbk1 htin1 hmut_bp ctx.hdisj_bp_tb
      (inBounds_iff.mp ctx.hbpb_inB).1 (Nat.le_refl _) (Nat.le_refl _) (by omega)
  have hpref_m2 : TableBitsPrefix prog.tags m2 (.ptr ctx.tb ctx.toff) root used := by
    rcases htbl_f.blkProps with ⟨tbk0, htbk0, _, htin0, _⟩
    rcases htbl1.blkProps with ⟨tbk1, htbk1, _, htin1, _⟩
    rw [sizeofTy_codeCTy, Nat.mul_comm] at htin0 htin1
    have hp1 := hpref_f.of_memMut_disj_bytes htbk0 htin0 hmut_tp ctx.hdisj_tp_tb
      (inBounds_iff.mp ctx.htpb_inB).1 hcap h1r hpow
    exact hp1.of_memMut_disj_bytes htbk1 htin1 hmut_bp ctx.hdisj_bp_tb
      (inBounds_iff.mp ctx.hbpb_inB).1 hcap h1r hpow
  have htp_blk_f : ∃ blk, m_fin.blocks ctx.tpb = some blk := by
    rcases (fr.typedCell_tpb heff_f) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; exact ⟨bk, hb⟩
  have hbp_blk1 : ∃ blk, m1.blocks ctx.bpb = some blk := by
    rcases (fr.typedCell_bpb heff1) with ⟨_, _, bk, hpt, hb, _⟩; injection hpt with h1 _; subst h1; exact ⟨bk, hb⟩
  have htp_f' : Sem.readVal prog.tags m_fin ctx.tpb ctx.tpo codeCTy.ptr = some (.ptr ctx.tb ctx.toff) := htp_f
  have hwr_tp' : Sem.writeVal m_fin ctx.tpb ctx.tpo codeCTy.ptr
      (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * used))) = some m1 := hwr_tp
  dsimp only [inflateTableBodyList, inftreesTU_fn_inflate_table, inflateTableAnnCfg,
    annotateCStmtAux, annotateCStmtListAux, List.append, List.contains, List.elem, List.any, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_deref_mk, vcExprL_deref_mk]
  simp only [vcExprR_var_mk, vcVarCont_some, hv_used,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay, isAggTy,
    List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
    vcAssignPlaceFinish, Sem.assignOpToBin?, htp_blk_f, htp_f',
    vcBinary_ptr_add_u32 hused_lt hadd_u, vcCast_ptr, vcPureCast_ptr, valScalarTyped_ptr_eq, hwr_tp']
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_deref_mk, vcExprL_deref_mk]
  simp only [vcExprR_var_mk, vcVarCont_some, hv_root,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay, isAggTy,
    List.not_mem_nil, not_false_eq_true, false_implies, forall_const, ne_eq, reduceCtorEq, true_and,
    vcAssignPlaceFinish, Sem.assignOpToBin?, hbp_blk1, vcCast_int, vcPureCast_u32_of_u32,
    valScalarTyped_u32_eq]
  have hwr_bp' : Sem.writeVal m1 ctx.bpb ctx.bpo (.int .u32) (.int .u32 (BitVec.ofNat IntKind.u32.bits root)) = some m2 := hwr_bp
  rw [hwr_bp']; dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  simp only [vcExprR_lit_mk, Sem.ofIntCast, vcCast_int, vcPureCast_i32_of_i32]
  apply hk_ret
  have hexit_eff := fr.to_exit_eff heff2
  have hfree_eq := freeStack_three_eq_dropBlks fr heff2
  let m_ret := m2.freeStack [fr.offsBid, fr.countBid, fr.hereBid]
  have htp_ret : Sem.readVal prog.tags m_ret ctx.tpb ctx.tpo huffCodeCTy.ptr =
      some (.ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * used))) := by
    dsimp only [m_ret]; rw [hfree_eq, readVal_eq_of_blocks_eq prog.tags
      (dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.htpb_blk))]
    exact htp_m2
  have hbp_ret : Sem.readVal prog.tags m_ret ctx.bpb ctx.bpo (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 root)) := by
    dsimp only [m_ret]; rw [hfree_eq, readVal_eq_of_blocks_eq prog.tags
      (dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.hbpb_blk))]
    exact hrd_bp
  have hnewOff : (Int64.ofInt (ctx.toff.toInt + 4 * (used : Int))).toInt = ctx.toff.toInt + 4 * (used : Int) := by
    have hinB := inBounds_iff.mp ctx.htb_inB
    have hszlt := ctx.tblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
    exact int64_ofInt_toInt (by omega) (by omega)
  have hblk_ret : m_ret.blocks ctx.tb = m2.blocks ctx.tb := by
    dsimp only [m_ret]; rw [hfree_eq]
    exact dropBlks_blocks_not_mem _ _ (fr.hslot.not_mem_of_some ctx.htb_blk)
  have hslots_ret : ∀ i < used, SlotValid prog.tags m_ret ctx.tb ctx.toff root used (decide (ctx.typeCode.toNat = 2)) i :=
    fun i hi => (hslots_m2 i hi).of_blocks_eq hblk_ret
  have hpref_ret : TableBitsPrefix prog.tags m_ret (.ptr ctx.tb ctx.toff) root used :=
    hpref_m2.congr_block rfl hblk_ret
  exact post_infback_ok_of_exit ctx hexit_eff htp_ret hbp_ret hnewOff
    h1r hr0 hr15 hpow hcap hc0 hc1 hc2 hslots_ret hpref_ret

theorem p_stage3_post_loop7 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (fr : TableFrame ctx) (k : ContPost)
    (hk_ret : ∀ rv m_ret os_ret,
      InfbackTablePost prog gEnv m0 os0 m_init os
        [.int .u32 ctx.typeCode, .ptr ctx.lb ctx.loff, .int .u32 ctx.codesVal,
         .ptr ctx.tpb ctx.tpo, .ptr ctx.bpb ctx.bpo, .ptr ctx.wb ctx.woff]
        rv m_ret os_ret → k.onReturn rv m_ret os_ret)
    {m : Mem} {rv : TableRegVals} {len root drop used huff nextOff : Nat}
    (hv_len : rv.v_len = .int .u32 (BitVec.ofNat IntKind.u32.bits len))
    (hv_root : rv.v_root = .int .u32 (BitVec.ofNat IntKind.u32.bits root))
    (hv_drop : rv.v_drop = .int .u32 (BitVec.ofNat IntKind.u32.bits drop))
    (hv_used : rv.v_used = .int .u32 (BitVec.ofNat IntKind.u32.bits used))
    (hv_huff : rv.v_huff = .int .u32 (BitVec.ofNat IntKind.u32.bits huff))
    (hv_next : rv.v_next = .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * nextOff)))
    (heff : fr.eff m)
    (h1r : 1 ≤ root) (hr0 : root ≤ ctx.root0) (hr15 : root ≤ 15)
    (hpow : 2 ^ root ≤ used) (hcap : used ≤ ctx.cap)
    (hc0 : ctx.typeCode.toNat = 0 → used ≤ 128)
    (hc1 : ctx.typeCode.toNat = 1 → used ≤ 1332)
    (hc2 : ctx.typeCode.toNat = 2 → used ≤ 400)
    (hhuff_lt : huff < 2 ^ 32)
    (hhere : ∃ hereVals, StructAt prog.tags m fr.hereBid 0 codeCTySchema true hereVals)
    (htp : Sem.readVal prog.tags m ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (hhuff0 : huff = 0 →
      (∀ i < used, SlotValid prog.tags m ctx.tb ctx.toff root used (decide (ctx.typeCode.toNat = 2)) i) ∧
      TableBitsPrefix prog.tags m (.ptr ctx.tb ctx.toff) root used)
    (hhuff_ne : huff ≠ 0 →
      huff = 1 ∧ nextOff = 0 ∧ used = 2 ∧ root = 1 ∧ len = 1 ∧ drop = 0 ∧
      SlotValid prog.tags m ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) 0) :
    vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv,
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
      ((inflateTableBodyList prog).drop 50) := by
  have hcap_ge := ctx.cap_ge_400
  have hused_lt : used < 2 ^ 32 := by
    have := ctx.htc_le
    rcases (by omega : ctx.typeCode.toNat = 0 ∨ ctx.typeCode.toNat = 1 ∨ ctx.typeCode.toNat = 2) with
      h0 | h1 | h2
    · have := hc0 h0; omega
    · have := hc1 h1; omega
    · have := hc2 h2; omega
  have hdrop50 : (inflateTableBodyList prog).drop 50 =
      ((inflateTableBodyList prog).drop 50).headD .nop :: (inflateTableBodyList prog).drop 51 := rfl
  rw [hdrop50]
  dsimp only [inflateTableBodyList, inftreesTU_fn_inflate_table, inflateTableAnnCfg,
    annotateCStmtAux, annotateCStmtListAux, List.append, List.contains, List.elem, List.any,
    List.drop, List.headD]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  simp only [vcExprR_binary_mk, vcExprR_var_mk, vcExprR_lit_mk, vcVarCont_some, hv_huff,
    RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    Sem.ofIntCast, vcBinary_u32_ne_i32 hhuff_lt (b := 0) (by omega) (by omega)]
  vc_split
  · intro hhuff_nz
    obtain ⟨hh1, hno0, hu2, hr1, hlen1, hdr0, hslot0⟩ := hhuff_ne (by omega)
    subst hh1 hno0 hu2 hr1 hlen1 hdr0
    rcases hhere with ⟨hereVals, hhereS⟩
    have hhere_ne_tp : fr.hereBid ≠ ctx.tpb := fun h => fr.not_stk_of_init_some ctx.htpb_blk (h ▸ Or.inl rfl)
    have hhere_ne_tb : fr.hereBid ≠ ctx.tb := fun h => fr.not_stk_of_init_some ctx.htb_blk (h ▸ Or.inl rfl)
    have hhere_blk : ∃ blk, m.blocks fr.hereBid = some blk := by rcases hhereS.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    obtain ⟨m1, hwr1, hh1, hmut1⟩ := hhereS.writeField_some (fld := "op")
      (fd := ⟨"op", 0, .int .u8, 1, 1⟩) rfl rfl ⟨BitVec.ofNat 8 64, rfl⟩
    have heff1 : fr.eff m1 := heff.step_memMutRange_gen hmut1 (by rcases hhere_blk with ⟨bk, hb⟩; simp [hb])
      (Or.inl (Or.inl rfl))
    obtain ⟨m2, hwr2, hh2, hmut2⟩ := hh1.writeField_some (fld := "bits")
      (fd := ⟨"bits", 1, .int .u8, 1, 1⟩) rfl rfl ⟨BitVec.ofNat 8 1, rfl⟩
    have heff2 : fr.eff m2 := heff1.step_memMutRange_gen hmut2
      (by rcases hh1.cell with ⟨bk, hb, _⟩; simp [hb]) (Or.inl (Or.inl rfl))
    obtain ⟨m3, hwr3, hh3, hmut3⟩ := hh2.writeField_some (fld := "val")
      (fd := ⟨"val", 2, .int .u16, 2, 2⟩) rfl rfl ⟨BitVec.ofNat 16 0, rfl⟩
    have heff3 : fr.eff m3 := heff2.step_memMutRange_gen hmut3
      (by rcases hh2.cell with ⟨bk, hb, _⟩; simp [hb]) (Or.inl (Or.inl rfl))
    have hmut_h : MemMutRange m m3 fr.hereBid 0 4 := by
      dsimp only at hmut1 hmut2 hmut3
      have h0i : (0 : Int64).toInt = 0 := rfl
      rw [h0i] at hmut1 hmut2 hmut3
      exact ((hmut1.widen (by omega) (by omega)).trans (hmut2.widen (by omega) (by omega))).trans
        (hmut3.widen (by omega) (by omega))
    have htp3 : Sem.readVal prog.tags m3 ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) :=
      (readVal_tpb_of_memMut_ne hmut_h hhere_ne_tp.symm).trans htp
    have hslot0_m3 : SlotValid prog.tags m3 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) 0 :=
      hslot0.of_memMut_ne hmut_h hhere_ne_tb.symm
    have htbl3 : ArraySlice prog.tags m3 ctx.tb ctx.toff codeCTy ctx.cap true := fr.arraySlice_tb heff3
    have hadd1 := evalPtrAdd_codeCTy_from (cfg := zlibPointerConfig) htbl3 (start := 0) (idx := 1) (by omega)
    obtain ⟨bs, m4, hrb, hbs_len, hwb, hmut_c1, hc1_op, hc1_bi, hc1_va⟩ :=
      code_copy_agg hh3 (op := BitVec.ofNat 8 64) (bits := BitVec.ofNat 8 1) (val := BitVec.ofNat 16 0)
        (by simp [FieldVals.set]) (by simp [FieldVals.set]) (by simp [FieldVals.set])
        htbl3 (show 1 < ctx.cap by omega)
    have heff4 : fr.eff m4 :=
      heff3.step_memMutRange_gen hmut_c1 (by rcases htbl3.blkProps with ⟨bk, hb, _⟩; simp [hb])
        (Or.inr (mem_mutRanges_tb (by omega) (by omega)))
    have htp4 : Sem.readVal prog.tags m4 ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff) := by
      rcases (fr.typedCell_tpb heff3) with ⟨_, _, tpbk, hpt, htpbk, _, htpin, _⟩
      injection hpt with h1 h2; subst h1 h2
      have htpinB := inBounds_iff.mp htpin
      have hsz8 : sizeofTy prog.tags huffCodeCTy.ptr = 8 := sizeofTy_ptr prog.tags huffCodeCTy
      rw [hsz8] at htpinB
      have htb0 : 0 ≤ ctx.toff.toInt := (inBounds_iff.mp ctx.htb_inB).1
      rw [readVal_eq_of_memMutRange_disj_bytes hmut_c1 htpbk ctx.hdisj_tp_tb htpinB.1 htb0
        (by omega) (by omega) htpinB.1 (Nat.le_refl _) (by rw [hsz8]; exact Nat.le_refl _) htpinB.2]
      exact htp3
    have hslots4 : ∀ i < 2, SlotValid prog.tags m4 ctx.tb ctx.toff 1 2 (decide (ctx.typeCode.toNat = 2)) i := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rcases htbl3.blkProps with ⟨tbk, htbk, _, htin, _⟩
        rw [sizeofTy_codeCTy, Nat.mul_comm] at htin
        exact hslot0_m3.of_memMut_slot_ne htbk htin hmut_c1 (by omega) (by omega)
      · exact ⟨64, 1, 0, hc1_op, hc1_bi, hc1_va, by omega, by omega, by omega,
          codeSlotEntryValid_invalid (by omega) (by omega) (by simp)⟩
    have hctv4 : CodeTableValid prog.tags m4 (.ptr ctx.tb ctx.toff) 1 2 (decide (ctx.typeCode.toNat = 2)) := by
      rcases (fr.arraySlice_tb heff4).blkProps with ⟨tbk4, htbk4, _, htin4, htal4⟩
      rw [sizeofTy_codeCTy, Nat.mul_comm] at htin4
      rw [alignofTy_codeCTy] at htal4
      exact ⟨by omega, by omega, by omega, by omega, ctx.tb, ctx.toff, tbk4, rfl, htbk4,
        inBounds_iff.mpr ⟨(inBounds_iff.mp htin4).1, by have := (inBounds_iff.mp htin4).2; omega⟩,
        htal4, hslots4⟩
    have hfl_op : fieldLayout? prog.tags codeCTy "op" = some (0, .int .u8) :=
      hhereS.layoutOK.fieldLayoutSome ⟨"op", 0, .int .u8, 1, 1⟩ (by simp [codeCTySchema, codeSchema])
    have hfl_bi : fieldLayout? prog.tags codeCTy "bits" = some (1, .int .u8) :=
      hhereS.layoutOK.fieldLayoutSome ⟨"bits", 1, .int .u8, 1, 1⟩ (by simp [codeCTySchema, codeSchema])
    have hfl_va : fieldLayout? prog.tags codeCTy "val" = some (2, .int .u16) :=
      hhereS.layoutOK.fieldLayoutSome ⟨"val", 2, .int .u16, 2, 2⟩ (by simp [codeCTySchema, codeSchema])
    have hhh_blk1 : ∃ blk, m1.blocks fr.hereBid = some blk := by rcases hh1.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    have hhh_blk2 : ∃ blk, m2.blocks fr.hereBid = some blk := by rcases hh2.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    have hhh_blk3 : ∃ blk, m3.blocks fr.hereBid = some blk := by rcases hh3.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    have htb_blk3 : ∃ blk, m3.blocks ctx.tb = some blk := by rcases htbl3.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
    have hpc64 : vcPureCast? (.int .u8) (.int .i32 (BitVec.ofInt IntKind.i32.bits 64)) =
        some (.int .u8 (BitVec.ofNat IntKind.u8.bits 64)) := rfl
    have hpc0 : vcPureCast? (.int .u16) (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) =
        some (.int .u16 (BitVec.ofNat IntKind.u16.bits 0)) := rfl
    have hcode_agg : isAggTy codeCTy = true := rfl
    have h0_1 : ((0 : Nat) : Int) + ((1 : Nat) : Int) = ((1 : Nat) : Int) := by decide
    rw [h0_1] at hadd1
    simp only [val_u8_ofNat_eq] at hwr1 hwr2
    simp only [val_u16_ofNat_eq] at hwr3
    unfold vcStmtGen
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
    simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_lit_mk,
      RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_op, isAggTy, CTy.unqual,
      Sem.ofIntCast, vcCast_int, hpc64, vcPureCast_u8_of_u8,
      vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, hhere_blk,
      List.not_mem_nil, false_implies, forall_const, true_and]
    rw [hwr1]; dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
    simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk,
      vcExprR_var_mk, vcVarCont_some, hv_len, hv_drop,
      RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_bi, isAggTy, isScalarPlaceTy,
      CTy.unqual, CTy.decay, ne_eq, reduceCtorEq, not_false_eq_true,
      vcBinary_u32_sub_u32 (a := 1) (b := 0) (by omega) (by omega),
      vcCast_int, vcPureCast_u8_of_u32 (n := 1) (by omega), vcPureCast_u8_of_u8,
      vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u8_eq, hhh_blk1,
      List.not_mem_nil, false_implies, forall_const, true_and]
    rw [hwr2]; dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_member_mk]
    simp only [vcExprL_member_mk, vcExprL_var_mk, vcExprR_cast_mk, vcExprR_lit_mk,
      RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hfl_va, isAggTy, CTy.unqual,
      Sem.ofIntCast, vcCast_int, hpc0, vcPureCast_u16_of_u16,
      vcAssignPlaceFinish, Sem.assignOpToBin?, valScalarTyped_u16_eq, hhh_blk2,
      List.not_mem_nil, false_implies, forall_const, true_and]
    rw [hwr3]; dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_index_mk]
    simp only [vcExprL_index_mk, vcExprR_var_mk, vcVarCont_some, hv_next, hv_huff, vcExprAgg_var_mk,
      RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
      decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      isScalarPlaceTy, CTy.unqual, CTy.decay, ne_eq, reduceCtorEq, not_false_eq_true,
      valAsInt_u32_bits 1 (by omega), hadd1, hcode_agg,
      vcReadAggPlace, sizeofTy_codeCTy, hhh_blk3, hrb,
      vcWriteAggPlace, htb_blk3, hbs_len, hwb,
      List.not_mem_nil, false_implies, forall_const, true_and]
    refine (congrArg (vcStmtListGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k · _)
      (exitBlock_table_noop _ _ _ rfl rfl rfl)).mpr ?_
    exact p_stage3_post_finish userExt ctx fr k hk_ret hv_root hv_used
      h1r hr0 hr15 hpow hcap hused_lt hc0 hc1 hc2 heff4 htp4 hslots4
      (tableBitsPrefix_of_root_one_used_two hctv4)
  · intro hhuff_z
    obtain ⟨hslots_m, hpref_m⟩ := hhuff0 (by omega)
    exact p_stage3_post_finish userExt ctx fr k hk_ret hv_root hv_used
      h1r hr0 hr15 hpow hcap hused_lt hc0 hc1 hc2 heff htp hslots_m hpref_m

private noncomputable def loop8DoBody (prog : Prog) : AnnStmt :=
  match pLoop8Ann prog with
  | .doWhileLoop b _ _ _ => b
  | _ => .nop

private noncomputable def loop8DoCond (prog : Prog) : CExpr :=
  match pLoop8Ann prog with
  | .doWhileLoop _ c _ _ => c
  | _ => .var ""

private theorem loop8DoBody_eq (prog : Prog) :
    loop8DoBody prog =
      AnnStmt.block
        [AnnStmt.expr (CExpr.assign AssignOp.subEq (CExpr.var "fill") (CExpr.var "incr")),
         AnnStmt.expr (CExpr.assign AssignOp.eq
           ((CExpr.var "next").index
             (CExpr.binary BinOp.add (CExpr.binary BinOp.shr (CExpr.var "huff") (CExpr.var "drop")).paren
               (CExpr.var "fill")))
           (CExpr.var "here"))] := rfl

private theorem loop8DoCond_eq (prog : Prog) :
    loop8DoCond prog = CExpr.binary BinOp.ne (CExpr.var "fill") (CExpr.lit 0) := rfl

private theorem p_stage3_loop8_step {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init m m1 : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (fr : TableFrame ctx) (k : ContPost)
    {rv0 : TableRegVals} {hereVals : FieldVals}
    {nextOff huff drop len curr op bits val fill : Nat}
    (hv_next : rv0.v_next = .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * nextOff)))
    (hv_huff : rv0.v_huff = .int .u32 (BitVec.ofNat IntKind.u32.bits huff))
    (hv_drop : rv0.v_drop = .int .u32 (BitVec.ofNat IntKind.u32.bits drop))
    (hv_incr : rv0.v_incr = .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ (len - drop))))
    (hv_curr : rv0.v_curr = .int .u32 (BitVec.ofNat IntKind.u32.bits curr))
    (hv_fill : rv0.v_fill = .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ curr)))
    (heff : fr.eff m)
    (hhere : StructAt prog.tags m fr.hereBid 0 codeCTySchema true hereVals)
    (hop : hereVals "op" = some (.int .u8 (BitVec.ofNat 8 op)))
    (hbits : hereVals "bits" = some (.int .u8 (BitVec.ofNat 8 bits)))
    (hval : hereVals "val" = some (.int .u16 (BitVec.ofNat 16 val)))
    (hd_le : len - drop ≤ curr) (hcurr15 : curr ≤ 15) (hdrop15 : drop ≤ 15)
    (hhd_lt : huff >>> drop < 2 ^ (len - drop)) (hhuff_16 : huff < 2 ^ 16)
    (hroom : nextOff + 2 ^ curr ≤ ctx.cap)
    (hnext_lt : nextOff < 2 ^ 16) (hop_lt : op < 256) (hbits_lt : bits < 256) (hval_lt : val < 65536)
    (htp : Sem.readVal prog.tags m ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (hrd_op0 : Sem.readVal prog.tags m fr.hereBid 0 (.int .u8) = some (.int .u8 (BitVec.ofNat 8 op)))
    (hrd_bi0 : Sem.readVal prog.tags m fr.hereBid 1 (.int .u8) = some (.int .u8 (BitVec.ofNat 8 bits)))
    (hrd_va0 : Sem.readVal prog.tags m fr.hereBid 2 (.int .u16) = some (.int .u16 (BitVec.ofNat 16 val)))
    (hi_dvd_f : 2 ^ (len - drop) ∣ fill) (hf_pos : 0 < fill) (hf_le : fill ≤ 2 ^ curr)
    (hmut1 : MemMutRange m m1 ctx.tb
      (ctx.toff.toInt.toNat + 4 * nextOff) (ctx.toff.toInt.toNat + 4 * (nextOff + 2 ^ curr)))
    (hwr_prev : ∀ q, fill ≤ q * 2 ^ (len - drop) → q * 2 ^ (len - drop) < 2 ^ curr →
      let idx := nextOff + ((huff >>> drop) + q * 2 ^ (len - drop))
      Sem.readVal prog.tags m1 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 op)) ∧
      Sem.readVal prog.tags m1 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx + 1)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 bits)) ∧
      Sem.readVal prog.tags m1 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 val)))
    (hpres_prev : ∀ idx, idx < nextOff + 2 ^ curr →
      (∀ q, fill ≤ q * 2 ^ (len - drop) → q * 2 ^ (len - drop) < 2 ^ curr →
        idx ≠ nextOff + ((huff >>> drop) + q * 2 ^ (len - drop))) →
      SlotUnchanged prog.tags m m1 ctx.tb ctx.toff idx)
    (hk_norm : ∀ m' : Mem,
      MemMutRange m m' ctx.tb
        (ctx.toff.toInt.toNat + 4 * nextOff) (ctx.toff.toInt.toNat + 4 * (nextOff + 2 ^ curr)) →
      (∀ q < 2 ^ (curr - (len - drop)),
        let idx := nextOff + ((huff >>> drop) + q * 2 ^ (len - drop))
        Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx)) (.int .u8) =
          some (.int .u8 (BitVec.ofNat 8 op)) ∧
        Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx + 1)) (.int .u8) =
          some (.int .u8 (BitVec.ofNat 8 bits)) ∧
        Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 val))) →
      (∀ idx, idx < nextOff + 2 ^ curr →
        (∀ q < 2 ^ (curr - (len - drop)), idx ≠ nextOff + ((huff >>> drop) + q * 2 ^ (len - drop))) →
        SlotUnchanged prog.tags m m' ctx.tb ctx.toff idx) →
      k.normal ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { rv0 with v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits 0) },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m', os⟩) :
    let s0 : SymState :=
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv0,
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
    let ha : SymState → Prop := fun s2 =>
      vcExprR prog zlibPointerConfig
        (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
        (prog.fnStatics "inflate_table" ++ prog.globalEnv) s2 [] [] (loop8DoCond prog)
        fun vc _ s3 _ _ =>
          vcBranch vc (regNat s3 "fill" < fill ∧ pLoop8Inv prog s0 (regNat s3 "fill") s3) (k.normal s3)
    vcStmtGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32)
      { normal := ha
        onBreak := k.normal
        onContinue := ha
        onReturn := k.onReturn
        onGoto := fun lbl s3 => AnnStmt.annHasLabel lbl (loop8DoBody prog) = false ∧ k.onGoto lbl s3 }
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { rv0 with v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits fill) },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m1, os⟩
      (loop8DoBody prog) := by
  intro s0 ha
  have hpow_c_le : 2 ^ curr ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) hcurr15
  have hpow_d_le : 2 ^ (len - drop) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
  have hincr_pos : 0 < 2 ^ (len - drop) := Nat.two_pow_pos (len - drop)
  have hincr_dvd : 2 ^ (len - drop) ∣ 2 ^ curr := Nat.pow_dvd_pow 2 hd_le
  have hhere_ne_tb : fr.hereBid ≠ ctx.tb := fun h => fr.not_stk_of_init_some ctx.htb_blk (h ▸ Or.inl rfl)
  have htbl0 := fr.arraySlice_tb heff
  have hi_le_f : 2 ^ (len - drop) ≤ fill := Nat.le_of_dvd hf_pos hi_dvd_f
  let fill' := fill - 2 ^ (len - drop)
  have hfill'_dvd : 2 ^ (len - drop) ∣ fill' := by
    rcases hi_dvd_f with ⟨k_f, hk⟩
    refine ⟨k_f - 1, ?_⟩
    have hk1 : 1 ≤ k_f := by cases k_f with | zero => simp at hk; omega | succ _ => omega
    dsimp only [fill']; rw [hk, Nat.mul_sub_left_distrib, Nat.mul_one]
  obtain ⟨q_cur, hq_cur⟩ := hfill'_dvd
  have hq_mul : q_cur * 2 ^ (len - drop) = fill' := by rw [Nat.mul_comm]; exact hq_cur.symm
  have hpow_split : 2 ^ curr = 2 ^ (curr - (len - drop)) * 2 ^ (len - drop) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hq_lt : q_cur < 2 ^ (curr - (len - drop)) :=
    Nat.lt_of_mul_lt_mul_right (by rw [hq_mul, ← hpow_split]; dsimp only [fill']; omega)
  have hwb_b := write_idx_bounds (nextOff := nextOff) (hd := huff >>> drop)
    (len := len) (drop := drop) (curr := curr) (m := q_cur) (cap := ctx.cap) hd_le hhd_lt hq_lt hroom
  rw [hq_mul] at hwb_b
  let locIdx := (huff >>> drop) + fill'
  let wIdx := nextOff + locIdx
  have heff1 : fr.eff m1 :=
    heff.step_memMutRange_gen hmut1 (by rcases htbl0.blkProps with ⟨bk, hb, _⟩; simp [hb])
      (Or.inr (mem_mutRanges_tb (by omega) (by omega)))
  have htbl1 : ArraySlice prog.tags m1 ctx.tb ctx.toff codeCTy ctx.cap true := fr.arraySlice_tb heff1
  have hhere1 : StructAt prog.tags m1 fr.hereBid 0 codeCTySchema true hereVals :=
    hhere.of_blocks_eq (hmut1.2.1 fr.hereBid hhere_ne_tb)
  have hadd_w := evalPtrAdd_codeCTy_from (cfg := zlibPointerConfig) htbl1
    (start := nextOff) (idx := locIdx) (by omega)
  dsimp only [locIdx, fill'] at hadd_w
  obtain ⟨bs, m2, hrb, hbs_len, hwb, hmut_w, hw_op, hw_bi, hw_va⟩ :=
    code_copy_agg hhere1 hop hbits hval htbl1 (show wIdx < ctx.cap by omega)
  have hloc_lt : locIdx < 2 ^ curr := hwb_b.1
  have hw_lo : nextOff ≤ wIdx := Nat.le_add_right nextOff locIdx
  have hw_hi : wIdx + 1 ≤ nextOff + 2 ^ curr := Nat.succ_le_of_lt (Nat.add_lt_add_left hloc_lt nextOff)
  have hmut_12 : MemMutRange m m2 ctx.tb
      (ctx.toff.toInt.toNat + 4 * nextOff) (ctx.toff.toInt.toNat + 4 * (nextOff + 2 ^ curr)) :=
    hmut1.trans (hmut_w.widen (by omega) (by omega))
  have hwb' : m1.writeBytes ctx.tb
      (Int64.ofInt (ctx.toff.toInt + 4 * ((nextOff : Int) + (((huff >>> drop) + (fill - 2 ^ (len - drop)) : Nat) : Int))))
      bs = some m2 := by rw [← Int.natCast_add]; exact hwb
  have hhh_blk1 : ∃ blk, m1.blocks fr.hereBid = some blk := by rcases hhere1.cell with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have htb_blk1 : ∃ blk, m1.blocks ctx.tb = some blk := by rcases htbl1.blkProps with ⟨bk, hb, _⟩; exact ⟨bk, hb⟩
  have hcode_agg : isAggTy codeCTy = true := rfl
  dsimp only [ha]
  rw [loop8DoBody_eq, loop8DoCond_eq]
  unfold vcStmtGen
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  simp only [vcExprR_var_mk, vcVarCont_some, vcDiscardAssignVarCont_some, vcDiscardAssignStepCont_some, hv_incr,
    RegEnv.lookup, RegEnv.set, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isConst,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    Sem.assignOpToBin?, vcBinary_u32_sub_u32 hi_le_f (by omega),
    vcCast_int, vcPureCast_u32_of_u32, valScalarTyped_int_eq]
  vc_bind
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_index_mk]
  simp only [vcExprL_index_mk, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_var_mk, vcVarCont_some,
    hv_next, hv_huff, hv_drop, vcExprAgg_var_mk,
    RegEnv.lookup, List.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay, ne_eq, reduceCtorEq, not_false_eq_true,
    vcBinary_u32_shr_u32 (show huff < 2 ^ 32 by omega) (show drop < 32 by omega),
    vcBinary_u32_add_u32 (show (huff >>> drop) + (fill - 2 ^ (len - drop)) < 2 ^ 32 by omega),
    valAsInt_u32_bits ((huff >>> drop) + (fill - 2 ^ (len - drop))) (by omega), hadd_w, hcode_agg,
    vcReadAggPlace, sizeofTy_codeCTy, hhh_blk1, hrb,
    vcWriteAggPlace, htb_blk1, hbs_len, hwb',
    List.not_mem_nil, false_implies, forall_const, true_and]
  rw [exitBlock_table_noop _ _ _ rfl rfl rfl]
  change vcExprR prog zlibPointerConfig
    (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
    (prog.fnStatics "inflate_table" ++ prog.globalEnv)
    ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
      { rv0 with
        v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * nextOff)),
        v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huff),
        v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits drop),
        v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ (len - drop))),
        v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits fill') },
     mkTableStack fr.hereBid fr.countBid fr.offsBid, m2, os⟩
    [] [] _ _
  have hrv0_fold :
      { rv0 with
        v_next := .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * nextOff)),
        v_huff := .int .u32 (BitVec.ofNat IntKind.u32.bits huff),
        v_drop := .int .u32 (BitVec.ofNat IntKind.u32.bits drop),
        v_incr := .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ (len - drop))),
        v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits fill') } =
      { rv0 with v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits fill') } := by
    cases rv0; dsimp only at hv_next hv_huff hv_drop hv_incr
    subst hv_next hv_huff hv_drop hv_incr; rfl
  rw [hrv0_fold]
  have hwr_next : ∀ q, fill' ≤ q * 2 ^ (len - drop) → q * 2 ^ (len - drop) < 2 ^ curr →
      let idx := nextOff + ((huff >>> drop) + q * 2 ^ (len - drop))
      Sem.readVal prog.tags m2 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 op)) ∧
      Sem.readVal prog.tags m2 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx + 1)) (.int .u8) =
        some (.int .u8 (BitVec.ofNat 8 bits)) ∧
      Sem.readVal prog.tags m2 ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx + 2)) (.int .u16) =
        some (.int .u16 (BitVec.ofNat 16 val)) := by
    intro q hq1 hq2
    by_cases hq_eq : q * 2 ^ (len - drop) = fill'
    · simp only [hq_eq]; exact ⟨hw_op, hw_bi, hw_va⟩
    · have hq_gt : fill ≤ q * 2 ^ (len - drop) := by
        have : q_cur < q := by
          by_contra hle; have hle' : q ≤ q_cur := by omega
          have := Nat.mul_le_mul_right (2 ^ (len - drop)) hle'; omega
        have h1 : (q_cur + 1) * 2 ^ (len - drop) ≤ q * 2 ^ (len - drop) := Nat.mul_le_mul_right _ this
        rw [Nat.add_mul, Nat.one_mul, hq_mul] at h1; dsimp only [fill'] at h1; omega
      have hprev := hwr_prev q hq_gt hq2
      rcases htbl1.blkProps with ⟨tbk, htbk, _, htin, _⟩
      rw [sizeofTy_codeCTy, Nat.mul_comm] at htin
      have hq_lt' : q < 2 ^ (curr - (len - drop)) := Nat.lt_of_mul_lt_mul_right (by rwa [← hpow_split])
      have hidx_lt := (write_idx_bounds hd_le hhd_lt hq_lt' hroom).2
      have hu_w := SlotUnchanged.of_memMut_slot_ne (tags := prog.tags) htbk htin hmut_w hidx_lt
        (by dsimp only [wIdx, locIdx]; omega)
      exact ⟨hu_w.1.trans hprev.1, hu_w.2.1.trans hprev.2.1, hu_w.2.2.trans hprev.2.2⟩
  have hpres_next : ∀ idx, idx < nextOff + 2 ^ curr →
      (∀ q, fill' ≤ q * 2 ^ (len - drop) → q * 2 ^ (len - drop) < 2 ^ curr →
        idx ≠ nextOff + ((huff >>> drop) + q * 2 ^ (len - drop))) →
      SlotUnchanged prog.tags m m2 ctx.tb ctx.toff idx := by
    intro idx hidx_lt hne
    have hu1 := hpres_prev idx hidx_lt (fun q hq1 hq2 => hne q (by omega) hq2)
    have hne_w : idx ≠ wIdx := by
      have := hne q_cur (by rw [hq_mul]; exact Nat.le_refl _) (by rw [hq_mul]; dsimp only [fill']; omega)
      rw [hq_mul] at this; exact this
    rcases htbl1.blkProps with ⟨tbk, htbk, _, htin, _⟩
    rw [sizeofTy_codeCTy, Nat.mul_comm] at htin
    exact hu1.trans (SlotUnchanged.of_memMut_slot_ne htbk htin hmut_w (by omega) hne_w)
  rw [vcExprR_binary_mk, vcExprR_var_mk]
  simp only [vcExprR_lit_mk, vcVarCont_some, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
    decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    isScalarPlaceTy, CTy.unqual, CTy.decay,
    List.not_mem_nil, not_false_eq_true, ne_eq, reduceCtorEq, true_and,
    Sem.ofIntCast, vcBinary_u32_ne_i32 (a := fill') (by omega) (b := 0) (by omega) (by omega)]
  vc_split
  · intro hfill'_nz
    have hmeas : regNat ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
          ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
          { rv0 with v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits fill') },
        mkTableStack fr.hereBid fr.countBid fr.offsBid, m2, os⟩ "fill" = fill' := by
      simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show fill' < 2 ^ 32 by omega)]
    refine ⟨by rw [hmeas]; dsimp only [fill']; omega, ?_⟩
    exact ⟨⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.tb, ctx.wb,
      ctx.loff, ctx.tpo, ctx.bpo, ctx.toff, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid,
      rv0, nextOff, huff, drop, 2 ^ (len - drop), curr, fill', op, bits, val⟩,
      rfl, rfl, hv_next, hv_huff, hv_drop, hv_incr, hv_curr, hv_fill,
      hnext_lt, hhuff_16, hdrop15, hpow_d_le, hcurr15, hop_lt, hbits_lt, hval_lt,
      htp, hrd_op0, hrd_bi0, hrd_va0, rfl, rfl, rfl,
      hincr_pos, hincr_dvd, ⟨q_cur, hq_cur⟩,
      (show 0 < fill' from Nat.pos_of_ne_zero (fun h0 => hfill'_nz (by rw [h0]; rfl))),
      by dsimp only [fill']; omega, hmeas, hmut_12, hwr_next, hpres_next⟩
  · intro hfill'_z
    have hf0 : fill' = 0 := by omega
    rw [hf0] at hwr_next hpres_next ⊢
    apply hk_norm m2 hmut_12
    · intro q hq
      exact hwr_next q (Nat.zero_le _) (by rw [hpow_split]; exact Nat.mul_lt_mul_of_pos_right hq hincr_pos)
    · intro idx hidx_lt hne
      exact hpres_next idx hidx_lt
        (fun q _ hq2 => hne q (Nat.lt_of_mul_lt_mul_right (by rwa [← hpow_split])))

theorem p_stage3_loop8 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m_init : Mem} {os : OSState} (userExt : ExtHandler)
    (ctx : TableCtx prog gEnv m0 os0 m_init os)
    (fr : TableFrame ctx) (k : ContPost)
    {m : Mem} {rv0 : TableRegVals} {hereVals : FieldVals}
    {nextOff huff drop len curr op bits val : Nat}
    (hv_next : rv0.v_next = .ptr ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * nextOff)))
    (hv_huff : rv0.v_huff = .int .u32 (BitVec.ofNat IntKind.u32.bits huff))
    (hv_drop : rv0.v_drop = .int .u32 (BitVec.ofNat IntKind.u32.bits drop))
    (hv_incr : rv0.v_incr = .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ (len - drop))))
    (hv_curr : rv0.v_curr = .int .u32 (BitVec.ofNat IntKind.u32.bits curr))
    (hv_fill : rv0.v_fill = .int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ curr)))
    (heff : fr.eff m)
    (hhere : StructAt prog.tags m fr.hereBid 0 codeCTySchema true hereVals)
    (hop : hereVals "op" = some (.int .u8 (BitVec.ofNat 8 op)))
    (hbits : hereVals "bits" = some (.int .u8 (BitVec.ofNat 8 bits)))
    (hval : hereVals "val" = some (.int .u16 (BitVec.ofNat 16 val)))
    (hd_le : len - drop ≤ curr) (hcurr15 : curr ≤ 15) (hdrop15 : drop ≤ 15)
    (hhuff_lt : huff < 2 ^ len) (hlen15 : len ≤ 15)
    (hroom : nextOff + 2 ^ curr ≤ ctx.cap)
    (hnext_lt : nextOff < 2 ^ 16) (hop_lt : op < 256) (hbits_lt : bits < 256) (hval_lt : val < 65536)
    (htp : Sem.readVal prog.tags m ctx.tpb ctx.tpo huffCodeCTy.ptr = some (.ptr ctx.tb ctx.toff))
    (hk_norm : ∀ m' : Mem,
      MemMutRange m m' ctx.tb
        (ctx.toff.toInt.toNat + 4 * nextOff) (ctx.toff.toInt.toNat + 4 * (nextOff + 2 ^ curr)) →
      (∀ q < 2 ^ (curr - (len - drop)),
        let idx := nextOff + ((huff >>> drop) + q * 2 ^ (len - drop))
        Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx)) (.int .u8) =
          some (.int .u8 (BitVec.ofNat 8 op)) ∧
        Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx + 1)) (.int .u8) =
          some (.int .u8 (BitVec.ofNat 8 bits)) ∧
        Sem.readVal prog.tags m' ctx.tb (Int64.ofInt (ctx.toff.toInt + 4 * idx + 2)) (.int .u16) =
          some (.int .u16 (BitVec.ofNat 16 val))) →
      (∀ idx, idx < nextOff + 2 ^ curr →
        (∀ q < 2 ^ (curr - (len - drop)), idx ≠ nextOff + ((huff >>> drop) + q * 2 ^ (len - drop))) →
        SlotUnchanged prog.tags m m' ctx.tb ctx.toff idx) →
      k.normal ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff
        { rv0 with v_fill := .int .u32 (BitVec.ofNat IntKind.u32.bits 0) },
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m', os⟩) :
    vcStmtGen true prog zlibPointerConfig
      (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt)).toContracts
      (prog.fnStatics "inflate_table" ++ prog.globalEnv) (.int .i32) k
      ⟨mkTableRegs ctx.typeCode ctx.lb ctx.loff ctx.codesVal
        ctx.tpb ctx.tpo ctx.bpb ctx.bpo ctx.wb ctx.woff rv0,
       mkTableStack fr.hereBid fr.countBid fr.offsBid, m, os⟩
      (pLoop8Ann prog) := by
  have hpow_c_pos : 0 < 2 ^ curr := Nat.two_pow_pos curr
  have hpow_c_le : 2 ^ curr ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) hcurr15
  have hpow_d_le : 2 ^ (len - drop) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
  have hincr_pos : 0 < 2 ^ (len - drop) := Nat.two_pow_pos (len - drop)
  have hincr_dvd : 2 ^ (len - drop) ∣ 2 ^ curr := Nat.pow_dvd_pow 2 hd_le
  have hhuff_16 : huff < 2 ^ 16 := Nat.lt_of_lt_of_le hhuff_lt (Nat.pow_le_pow_right (by omega) (by omega))
  have hhd_lt : huff >>> drop < 2 ^ (len - drop) := by
    rw [Nat.shiftRight_eq_div_pow]
    by_cases hdl : drop ≤ len
    · have hpow : 2 ^ len = 2 ^ (len - drop) * 2 ^ drop := by rw [← Nat.pow_add]; congr 1; omega
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos drop)).mpr (by rw [← hpow]; exact hhuff_lt)
    · have hlt_d : 2 ^ len ≤ 2 ^ drop := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.div_eq_of_lt (by omega)]; exact Nat.two_pow_pos _
  have hrd_op0 : Sem.readVal prog.tags m fr.hereBid 0 (.int .u8) = some (.int .u8 (BitVec.ofNat 8 op)) := by
    simpa using hhere.readField (fld := "op") (fd := ⟨"op", 0, .int .u8, 1, 1⟩) rfl hop
  have hrd_bi0 : Sem.readVal prog.tags m fr.hereBid 1 (.int .u8) = some (.int .u8 (BitVec.ofNat 8 bits)) := by
    simpa using hhere.readField (fld := "bits") (fd := ⟨"bits", 1, .int .u8, 1, 1⟩) rfl hbits
  have hrd_va0 : Sem.readVal prog.tags m fr.hereBid 2 (.int .u16) = some (.int .u16 (BitVec.ofNat 16 val)) := by
    simpa using hhere.readField (fld := "val") (fd := ⟨"val", 2, .int .u16, 2, 2⟩) rfl hval
  have hp8_eq : pLoop8Ann prog = .doWhileLoop (loop8DoBody prog) (loop8DoCond prog)
      (pLoop8Inv prog) (fun s => regNat s "fill") := rfl
  rw [hp8_eq]
  apply vcStmtGen_doWhileLoop_intro
  · refine ⟨⟨ctx.typeCode, ctx.codesVal, ctx.lb, ctx.tpb, ctx.bpb, ctx.tb, ctx.wb,
      ctx.loff, ctx.tpo, ctx.bpo, ctx.toff, ctx.woff, fr.hereBid, fr.countBid, fr.offsBid,
      rv0, nextOff, huff, drop, 2 ^ (len - drop), curr, 2 ^ curr, op, bits, val⟩,
      rfl, rfl, hv_next, hv_huff, hv_drop, hv_incr, hv_curr, hv_fill,
      hnext_lt, hhuff_16, hdrop15, hpow_d_le, hcurr15, hop_lt, hbits_lt, hval_lt,
      htp, hrd_op0, hrd_bi0, hrd_va0, rfl, rfl, ?_,
      hincr_pos, hincr_dvd, hincr_dvd, hpow_c_pos, Nat.le_refl _, ?_,
      MemMutRange.refl m ctx.tb _ _,
      fun _ h1 h2 => by dsimp only at h1 h2; omega,
      fun idx _ _ => SlotUnchanged.refl prog.tags m ctx.tb ctx.toff idx⟩
    · cases rv0; dsimp only at hv_fill; subst hv_fill; rfl
    · simp only [regNat, RegEnv.lookup, string_beq_eq_decide, String.reduceEq,
        decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hv_fill,
        BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show 2 ^ curr < 2 ^ 32 by omega)]
  · intro n s1 ⟨w, hs0r, hs0s, hwn, hwh, hwd, hwi, hwc, hwf,
      _, _, _, _, _, hwop_lt, hwbi_lt, hwva_lt,
      hwtp, hwop, hwbi, hwva, hos1, hst1, hr1,
      _, _, hi_dvd_f, hf_pos, hf_le, hn_eq, hmut1, hwr_prev, hpres_prev⟩
    rcases s1 with ⟨r1, stk1, m1, os1⟩
    dsimp only at hs0r hs0s hwtp hwop hwbi hwva hos1 hst1 hr1 hn_eq hmut1 hwr_prev hpres_prev
    simp only [val_u32_ofNat_eq] at hwh hwd hwi hwc hwf hr1
    subst os1 stk1 r1 hn_eq
    obtain ⟨htc_w, hcv_w, hlb_w, hloff_w, htpb_w, htpo_w, hbpb_w, hbpo_w, hwb_w, hwoff_w, hrv0_w⟩ :=
      mkTableRegs_inj hs0r.symm
    obtain ⟨hhere_w, _, _⟩ := mkTableStack_inj hs0s.symm
    rw [hrv0_w] at hwn hwh hwd hwi hwc hwf
    rw [htpb_w, htpo_w] at hwtp
    rw [hhere_w] at hwop hwbi hwva
    rw [htc_w, hcv_w, hlb_w, hloff_w, htpb_w, htpo_w, hbpb_w, hbpo_w, hwb_w, hwoff_w, hrv0_w]
    clear htc_w hcv_w hlb_w hloff_w htpb_w htpo_w hbpb_w hbpo_w hwb_w hwoff_w hrv0_w hhere_w
    have htb_toff : w.tb = ctx.tb ∧ w.toff = ctx.toff := by
      rw [htp] at hwtp; injection hwtp with hp; injection hp with h1 h2; exact ⟨h1.symm, h2.symm⟩
    rcases htb_toff with ⟨hwtb, hwtoff⟩
    have hno_eq : w.nextOff = nextOff := by
      rw [hv_next, hwtb, hwtoff] at hwn; injection hwn with _ ho
      have hinB := inBounds_iff.mp ctx.htb_inB
      have hszlt := ctx.tblk.sizeLt; rw [ptrDiffLimit_val] at hszlt
      have htn : (BitVec.ofInt 64 (ctx.toff.toInt + 4 * (nextOff : Int))).toNat =
          (BitVec.ofInt 64 (ctx.toff.toInt + 4 * (w.nextOff : Int))).toNat :=
        congrArg (fun x : Int64 => x.toBitVec.toNat) ho
      simp only [BitVec.toNat_ofInt] at htn; omega
    have hh_eq : w.huff = huff := by
      rw [hv_huff] at hwh; injection hwh with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show huff < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show w.huff < 2 ^ 32 by omega)] at htn; exact htn.symm
    have hd_eq : w.drop = drop := by
      rw [hv_drop] at hwd; injection hwd with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show drop < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show w.drop < 2 ^ 32 by omega)] at htn; exact htn.symm
    have hi_eq : w.incr = 2 ^ (len - drop) := by
      rw [hv_incr] at hwi; injection hwi with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show 2 ^ (len - drop) < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show w.incr < 2 ^ 32 by omega)] at htn; exact htn.symm
    have hc_eq : w.curr = curr := by
      rw [hv_curr] at hwc; injection hwc with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt (show curr < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show w.curr < 2 ^ 32 by omega)] at htn; exact htn.symm
    have hop_eq : w.op = op := by
      rw [hrd_op0] at hwop; injection hwop with hv; injection hv with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hop_lt, Nat.mod_eq_of_lt hwop_lt] at htn; exact htn.symm
    have hbi_eq : w.bits = bits := by
      rw [hrd_bi0] at hwbi; injection hwbi with hv; injection hv with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits_lt, Nat.mod_eq_of_lt hwbi_lt] at htn; exact htn.symm
    have hva_eq : w.val = val := by
      rw [hrd_va0] at hwva; injection hwva with hv; injection hv with _ hb
      have htn := congrArg BitVec.toNat hb
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt, Nat.mod_eq_of_lt hwva_lt] at htn; exact htn.symm
    rw [hi_eq] at hi_dvd_f; rw [hc_eq] at hf_le
    rw [hwtb, hwtoff, hno_eq, hc_eq] at hmut1
    rw [hwtb, hwtoff, hno_eq, hh_eq, hd_eq, hi_eq, hc_eq, hop_eq, hbi_eq, hva_eq] at hwr_prev
    rw [hwtb, hwtoff, hno_eq, hh_eq, hd_eq, hi_eq, hc_eq] at hpres_prev
    exact p_stage3_loop8_step userExt ctx fr k hv_next hv_huff hv_drop hv_incr hv_curr hv_fill
      heff hhere hop hbits hval hd_le hcurr15 hdrop15 hhd_lt hhuff_16 hroom hnext_lt hop_lt hbits_lt hval_lt
      htp hrd_op0 hrd_bi0 hrd_va0 hi_dvd_f hf_pos hf_le hmut1 hwr_prev hpres_prev hk_norm

end Zlib.Proof.Infback
