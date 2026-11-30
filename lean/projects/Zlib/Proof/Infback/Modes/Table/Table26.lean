import Zlib.Proof.Infback.Modes.Table.Table25

/-!
# `Zlib.Proof.InfbackModesTable26` — register assignments and expression helpers for the
repeat arms (`len = ...`, `copy = base + BITS(k)`, `here.bits + k`)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `copy = rhs;` for an rhs evaluating to a `u32` without side effects. -/
theorem vc_set_copy {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {rhs : CExpr} {bv : BitVec IntKind.u32.bits}
    (hc : IbCore ctx strict rv sf sv s)
    (he : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) mv mh,
      "hold" ∉ mv → K (.int .u32 bv) (.int .u32) s mv mh →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh rhs K)
    (hk : ∀ s', IbCore ctx strict { rv with copy := .int .u32 bv } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "copy") rhs)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_cp : (mkIbRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [hlu_cp, vcDiscardAssignVarCont_some]
  refine he _ _ _ (by simp) ?_
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_cp, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  erw [vcCast_u32_id]
  refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  have hb1 : bv1 = bv := by first | exact hbv1 | exact hbv1.symm
  rw [hb1]
  dsimp only
  have hset : (mkIbRegs ctx rv).set "copy" (.int .u32 bv) (.int .u32) =
      mkIbRegs ctx { rv with copy := .int .u32 bv } := rfl
  rw [hset]
  exact hk _ (hc.with_regs _ hc.ret_ty hc.len_ty hc.from_ty (Or.inl ⟨_, rfl⟩)
    hc.bits_le hc.hold_lt hc.have_lt hc.in_buf hc.win_ok) rfl rfl

/-- `len = 0;` -/
theorem vc_set_len_zero {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s)
    (hk : ∀ s', IbCore ctx strict { rv with len := .int .u32 (BitVec.ofNat 32 0) } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "len") (.lit 0))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu : (mkIbRegs ctx rv).lookup "len" = some (rv.len, .int .u32) := rfl
  rw [hlu, vcDiscardAssignVarCont_some]
  refine ib_lit_vc ?_
  refine ⟨by simp, by first | rfl | trivial, ?_⟩
  rw [hlu, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
  refine ⟨by first | rfl | trivial, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  have hset : (mkIbRegs ctx rv).set "len" (.int .u32 (BitVec.ofInt IntKind.u32.bits
      (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0)))) (.int .u32) =
      mkIbRegs ctx { rv with len := .int .u32 (BitVec.ofNat 32 0) } := rfl
  rw [hset]
  exact hk _ (hc.with_regs _ hc.ret_ty (Or.inl ⟨_, rfl⟩) hc.from_ty hc.copy_ty
    hc.bits_le hc.hold_lt hc.have_lt hc.in_buf hc.win_ok) rfl rfl

/-- `base + BITS(k)`-style addition of a small `int` literal and a `u32`. -/
theorem vcBinary_add_lit_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (a x : Nat) (ha : a < 2 ^ 31) (hx : x < 2 ^ 32) {K : Val → CTy → Prop}
    (hK : K (.int .u32 (BitVec.ofNat 32 (a + x))) (.int .u32)) :
    vcBinary cfg tags m .add (.int .i32 (BitVec.ofInt IntKind.i32.bits (a : Int))) (.int .i32)
      (.int .u32 (BitVec.ofNat 32 x)) (.int .u32) K := by
  have e1 : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (a : Int)) = (a : Int) :=
    ib_i32_ofInt_nat_num a ha
  have e2 : (BitVec.ofNat 32 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  have e : BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (a : Int))) +
      BitVec.ofInt IntKind.u32.bits (((BitVec.ofNat 32 x).toNat : Nat) : Int) =
      BitVec.ofNat 32 (a + x) := by
    rw [e1, e2]
    change BitVec.ofInt 32 (a : Int) + BitVec.ofInt 32 (x : Int) = _
    rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofNat_add_ofNat]
  show (false = true → _) ∧ K (.int .u32 (BitVec.ofInt IntKind.u32.bits
      (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (a : Int))) +
      BitVec.ofInt IntKind.u32.bits (((BitVec.ofNat 32 x).toNat : Nat) : Int))) (.int .u32)
  rw [e]
  exact ⟨fun h => Bool.noConfusion h, hK⟩

/-- `here.bits + k` (u8 + int literal, promoted to `int`). -/
theorem vcBinary_add_u8_lit {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv : BitVec IntKind.u8.bits) (kb : Nat) (hk : kb < 2 ^ 15) {K : Val → CTy → Prop}
    (hK : K (.int .i32 (BitVec.ofNat 32 (bv.toNat + kb))) (.int .i32)) :
    vcBinary cfg tags m .add (.int .u8 bv) (.int .u8)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits (kb : Int))) (.int .i32) K := by
  have hb : bv.toNat < 256 := bv.isLt
  have e1 : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (kb : Int)) = (kb : Int) :=
    ib_i32_ofInt_nat_num kb (by omega)
  have e0 : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (bv.toNat : Int)) = (bv.toNat : Int) :=
    ib_i32_ofInt_nat_num _ (by omega)
  show (true = true → IntKind.i32.inRange
      (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (bv.toNat : Int)) +
       valIntNum .i32 (BitVec.ofInt IntKind.i32.bits
         (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (kb : Int))))) = true) ∧
    K (.int .i32 (BitVec.ofInt IntKind.i32.bits (bv.toNat : Int) +
      BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (kb : Int))))) (.int .i32)
  rw [e1, e0, e1]
  refine ⟨fun _ => ?_, ?_⟩
  · simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
      ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · have e : BitVec.ofInt IntKind.i32.bits (bv.toNat : Int) + BitVec.ofInt IntKind.i32.bits (kb : Int) =
        BitVec.ofNat 32 (bv.toNat + kb) := by
      change BitVec.ofInt 32 (bv.toNat : Int) + BitVec.ofInt 32 (kb : Int) = _
      rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofNat_add_ofNat]
    rw [e]; exact hK

theorem ib_i32_ofNat_num (n : Nat) (hn : n < 2 ^ 31) :
    valIntNum .i32 (BitVec.ofNat 32 n) = (n : Int) := by
  have := ib_i32_ofInt_nat_num n hn
  rw [BitVec.ofInt_natCast] at this
  exact this

/-- `(here.bits + k)` evaluation. -/
theorem ib_here_bits_plus {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {cv : CodeVal} {kb : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IbCore ctx strict rv sf sv s) (hhere : sv.here = some cv) (hk : kb < 2 ^ 15)
    (hK : K (.int .i32 (BitVec.ofNat 32 (cv.bits.toNat + kb))) (.int .i32) s [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] []
      (.paren (.binary .add (.member (.var "here") "bits") (.lit kb))) K := by
  obtain ⟨_, _, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨_, hr1, _⟩ := hcv cv hhere
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcExprR_paren_mk, vcExprR_binary_mk]
  refine ib_read_here hc (ib_fl_code ctx).2.1 hr1 (fun _ hp => by cases hp) ?_
  try dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  exact vcBinary_add_u8_lit _ kb hk hK

end Zlib.Proof.Infback
