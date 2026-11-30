import Zlib.Proof.Infback.Modes.Len.Len13

/-!
# `Zlib.Proof.InfbackModesLen14` — `LEN` `[51]`: the guard `here.op && (here.op & 0xf0) == 0`,
the not-taken path, and `LenSubW` from the second-level body obligation `LenSubBodyVC`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem vcBinary_eq_i32_lit {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (x : Nat) (hx : x < 2 ^ 31) {K : Val → CTy → Prop}
    (hK : K (.int .i32 (if x = 0 then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .eq (.int .i32 (BitVec.ofNat 32 x)) (.int .i32)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 0)) (.int .i32) K := by
  have e1 : valIntNum .i32 (BitVec.ofInt 32 (valIntNum .i32 (BitVec.ofNat 32 x))) = (x : Int) := by
    have h := ib_i32_ofNat_num x hx
    rw [h]; exact ib_i32_ofInt_nat_num x hx
  have e2 : valIntNum .i32 (BitVec.ofInt 32 (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0))) = 0 := rfl
  show True ∧ K (.int .i32 (if Sem.cmpOrd .eq (valIntNum .i32 (BitVec.ofInt 32 (valIntNum .i32 (BitVec.ofNat 32 x))))
    (valIntNum .i32 (BitVec.ofInt 32 (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0)))) then 1 else 0)) (.int .i32)
  rw [e1, e2]
  refine ⟨trivial, ?_⟩
  by_cases h : x = 0
  · subst h; exact hK
  · have hc1 : Sem.cmpOrd .eq (x : Int) 0 = false := by simp [Sem.cmpOrd, h]
    rw [hc1]
    simp only [h, ↓reduceIte] at hK
    exact hK

/-- `if (here.op && (here.op & 0xf0) == 0) A` -/
theorem vc_len_sub_if {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    {A : AnnStmt}
    (hc : IbCore ctx strict rv sf sv s) (hhere : sv.here = some cv)
    (hA : cv.op.toNat ≠ 0 → cv.op.toNat &&& 240 = 0 →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s A)
    (hB : (cv.op.toNat = 0 ∨ cv.op.toNat &&& 240 ≠ 0) → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt ibLenSubCond A none) := by
  obtain ⟨_, _, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨hr0, _, _⟩ := hcv cv hhere
  have hop : cv.op.toNat < 256 := cv.op.isLt
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_ifStmt_none_mk]
  unfold ibLenSubCond
  rw [vcExprR_logAnd_mk]
  refine ib_read_here hc (ib_fl_code ctx).1 hr0 (fun _ hp => by cases hp) ?_
  unfold vcBranch vcTruthy
  try dsimp only
  have hop0 : cv.op = 0 ↔ cv.op.toNat = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have hne' : cv.op.toNat ≠ 0 := fun h => hne (hop0.mpr h)
    rw [vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk]
    refine ib_read_here hc (ib_fl_code ctx).1 hr0 (fun _ hp => by cases hp) ?_
    try dsimp only
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, Sem.ofIntCast]
    refine vcBinary_and_u8_lit (c := 240) _ (by decide) ?_
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, Sem.ofIntCast]
    have hlt : cv.op.toNat &&& 240 < 2 ^ 31 := Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
    refine vcBinary_eq_i32_lit _ hlt ?_
    by_cases h240 : cv.op.toNat &&& 240 = 0
    · simp only [h240, ↓reduceIte]
      try dsimp only
      exact ⟨fun _ => ⟨fun _ => hA hne' h240, fun h => (h (by decide)).elim⟩,
        fun h => (h (by decide)).elim⟩
    · simp only [h240, ↓reduceIte]
      try dsimp only
      exact ⟨fun h => (h rfl).elim, fun _ => ⟨fun h => (h rfl).elim, fun _ => hB (Or.inr h240)⟩⟩
  · have h0 : cv.op.toNat = 0 := hop0.mp (Classical.byContradiction heq)
    exact ⟨fun h => (h rfl).elim, fun _ => hB (Or.inl h0)⟩

end Zlib.Proof.Infback
