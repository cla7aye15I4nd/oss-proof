import Zlib.Proof.Infback.Modes.Len.Len2

/-!
# `Zlib.Proof.InfbackModesLen3` — `LEN` part 1: the fast-path guard
`if (have >= 6 && left >= 258)` and `LenFastW` from the call-body obligation `LenFastBodyVC`
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

def ibRestoreA : AnnStmt :=
  .doWhileLoop
    (.block [
      .expr (.assign .eq (.arrow (.var "strm") "next_out") (.var "put")),
      .expr (.assign .eq (.arrow (.var "strm") "avail_out") (.var "left")),
      .expr (.assign .eq (.arrow (.var "strm") "next_in") (.var "next")),
      .expr (.assign .eq (.arrow (.var "strm") "avail_in") (.var "have")),
      .expr (.assign .eq (.arrow (.var "state") "hold") (.var "hold")),
      .expr (.assign .eq (.arrow (.var "state") "bits") (.var "bits")) ])
    (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

def ibLoadA : AnnStmt :=
  .doWhileLoop
    (.block [
      .expr (.assign .eq (.var "put") (.arrow (.var "strm") "next_out")),
      .expr (.assign .eq (.var "left") (.arrow (.var "strm") "avail_out")),
      .expr (.assign .eq (.var "next") (.cast inNextPtrTy (.arrow (.var "strm") "next_in"))),
      .expr (.assign .eq (.var "have") (.arrow (.var "strm") "avail_in")),
      .expr (.assign .eq (.var "hold") (.arrow (.var "state") "hold")),
      .expr (.assign .eq (.var "bits") (.arrow (.var "state") "bits")) ])
    (.lit 0) (fun s0 _ s1 => s1 = s0) (fun _ => 0)

def ibLenFastBodyA : AnnStmt :=
  .block [ibRestoreA,
    .expr (.call (.var "inflate_fast") [.var "strm", .arrow (.var "state") "wsize"]),
    ibLoadA, .breakStmt]

def ibLenFastCond : CExpr :=
  .logAnd (.binary .ge (.var "have") (.lit 6)) (.binary .ge (.var "left") (.lit 258))

def ibLenFastA : AnnStmt := .ifStmt ibLenFastCond ibLenFastBodyA none

theorem ibSwitchList_len49 : ibSwitchList.drop 49 = ibLenFastA.erase :: ibSwitchList.drop 50 := rfl

theorem vcBinary_ge_u32_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 : BitVec IntKind.u32.bits) (bv2 : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .ge (.int .u32 bv1) (.int .u32) (.int .i32 bv2) (.int .i32) K =
      (True ∧ K (.int .i32 (if Sem.cmpOrd .ge (bv1.toNat : Int)
        ((BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat : Int) then 1 else 0)) (.int .i32)) := by
  have hb : BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (True ∧ K (.int .i32 (if Sem.cmpOrd .ge
    ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat : Int)
    ((BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat : Int) then 1 else 0)) (.int .i32)) = _
  rw [hb]

/-- `x >= c` on a `u32` register `x` (as `vcBranch` over the comparison). -/
theorem ib_ge_reg {x c : Nat} (_hx : x < 2 ^ 32) {A B : Prop}
    (hA : c ≤ x → A) (hB : x < c → B) :
    ((if Sem.cmpOrd .ge (x : Int) (c : Int) = true then (1 : BitVec 32) else 0) ≠ 0 → A) ∧
    (¬ (if Sem.cmpOrd .ge (x : Int) (c : Int) = true then (1 : BitVec 32) else 0) ≠ 0 → B) := by
  refine ⟨fun hne => hA (Classical.byContradiction fun hcon => hne ?_), fun heq => hB ?_⟩
  · split
    · rename_i h; simp only [Sem.cmpOrd, decide_eq_true_eq] at h; omega
    · rfl
  · refine Classical.byContradiction fun hcon => heq ?_
    split
    · decide
    · rename_i h; simp only [Sem.cmpOrd, decide_eq_true_eq] at h; omega

/-- `if (have >= 6 && left >= 258) body` -/
theorem vc_len_fast_if {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {body : AnnStmt}
    (hc : IbCore ctx strict rv sf sv s)
    (hT : 6 ≤ rv.have_ → 258 ≤ rv.left →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s body)
    (hF : rv.have_ < 6 ∨ rv.left < 258 → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt ibLenFastCond body none) := by
  have hhv := hc.have_lt
  have hleft := hc.win_ok.2.1
  have hwb15 := hc.ibw_inv.2.2.2.2.1
  have hl32 : rv.left < 2 ^ 32 := by
    have : 2 ^ ctx.ibw.wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) hwb15
    omega
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_ifStmt_none_mk]
  unfold ibLenFastCond
  rw [vcExprR_logAnd_mk, vcExprR_binary_mk, vcExprR_var_mk]
  have hlu_h : (mkIbRegs ctx rv).lookup "have" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.have_), .int .u32) := rfl
  have hlu_l : (mkIbRegs ctx rv).lookup "left" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.left), .int .u32) := rfl
  rw [hlu_h, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [vcBinary_ge_u32_i32]
  refine ⟨trivial, ?_⟩
  have e1 : (BitVec.ofNat IntKind.u32.bits rv.have_).toNat = rv.have_ := by
    change (BitVec.ofNat 32 rv.have_).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhv]
  have e2 : (BitVec.ofNat IntKind.u32.bits rv.left).toNat = rv.left := by
    change (BitVec.ofNat 32 rv.left).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl32]
  have h6 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 6).toInt).toNat = 6 := rfl
  have h258 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 258).toInt).toNat = 258 := rfl
  erw [e1, h6]
  unfold vcBranch vcTruthy
  try dsimp only
  refine ib_ge_reg (c := 6) hhv (fun hh6 => ?_) (fun hlt => ?_)
  · rw [vcExprR_binary_mk, vcExprR_var_mk, hlu_l, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, Sem.ofIntCast]
    erw [vcBinary_ge_u32_i32]
    refine ⟨trivial, ?_⟩
    erw [e2, h258]
    try dsimp only
    refine ib_ge_reg (c := 258) hl32 (fun hl258 => ⟨fun _ => hT hh6 hl258, fun h => (h (by decide)).elim⟩)
      (fun hlt => ⟨fun h => (h rfl).elim, fun _ => hF (Or.inr hlt)⟩)
  · exact ⟨fun h => (h rfl).elim, fun _ => hF (Or.inl hlt)⟩

/-- OPEN (part 1 body): `RESTORE(); inflate_fast(strm, state->wsize); LOAD(); break;`
(`InflateFastPre` from the invariant, `InfbackFastPost` back to `IbLoopInv`). -/
def LenFastBodyVC (ctx : IbCtx) (strict : Bool) : Prop :=
  ∀ {n : Nat} {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost},
    LenEntry ctx strict n rv sf sv s → 6 ≤ rv.have_ → 258 ≤ rv.left →
    (∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      k.onBreak s') →
    (∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g) →
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k s ibLenFastBodyA

theorem lenFastW_of {ctx : IbCtx} {strict : Bool} (hbody : LenFastBodyVC ctx strict) :
    LenFastW ctx strict := by
  intro W hm Q outer kp k cur s env blks m n hk hr hpre hg hbrk hpost
  obtain ⟨rv, sf, sv, hent⟩ := hpre
  rw [ibSwitchList_len49]
  refine wpMode_cons_stmt hm ctx.inSpecs ibLenFastA _
    (fun s' => s' = s ∧ (rv.have_ < 6 ∨ rv.left < 258)) (fun _ _ _ _ => rfl) hk hr
    (vc_len_fast_if hent.1 (fun h6 h258 => hbody hent h6 h258 hbrk hg) (fun h => ⟨rfl, h⟩)) ?_
  rintro cur1 s1 env1 blks1 m1 hr1 ⟨hs1, hf⟩
  subst s1
  exact hpost s cur1 env1 blks1 m1 hr1 ⟨rv, sf, sv, hent, hf⟩

end Zlib.Proof.Infback
