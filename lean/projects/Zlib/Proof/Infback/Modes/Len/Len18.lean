import Zlib.Proof.Infback.Modes.Len.Len17

/-!
# `Zlib.Proof.InfbackModesLen18` — the subtable index expression
`last.val + (BITS(last.bits + last.op) >> last.bits)`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem vcBinary_add_u8_u8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (b1 b2 : BitVec IntKind.u8.bits) {K : Val → CTy → Prop}
    (hK : K (.int .i32 (BitVec.ofNat 32 (b1.toNat + b2.toNat))) (.int .i32)) :
    vcBinary cfg tags m .add (.int .u8 b1) (.int .u8) (.int .u8 b2) (.int .u8) K := by
  have h1 : b1.toNat < 256 := b1.isLt
  have h2 : b2.toNat < 256 := b2.isLt
  have e1 : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (b1.toNat : Int)) = (b1.toNat : Int) :=
    ib_i32_ofInt_nat_num _ (by omega)
  have e2 : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (b2.toNat : Int)) = (b2.toNat : Int) :=
    ib_i32_ofInt_nat_num _ (by omega)
  show (true = true → IntKind.i32.inRange
      (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (b1.toNat : Int)) +
       valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (b2.toNat : Int))) = true) ∧
    K (.int .i32 (BitVec.ofInt IntKind.i32.bits (b1.toNat : Int) +
      BitVec.ofInt IntKind.i32.bits (b2.toNat : Int))) (.int .i32)
  rw [e1, e2]
  refine ⟨fun _ => ?_, ?_⟩
  · simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
      ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · have e : BitVec.ofInt IntKind.i32.bits (b1.toNat : Int) + BitVec.ofInt IntKind.i32.bits (b2.toNat : Int) =
        BitVec.ofNat 32 (b1.toNat + b2.toNat) := by
      change BitVec.ofInt 32 (b1.toNat : Int) + BitVec.ofInt 32 (b2.toNat : Int) = _
      rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofNat_add_ofNat]
    rw [e]; exact hK

theorem vcBinary_shr_u32_u8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (x : Nat) (hx : x < 2 ^ 32) (b : BitVec IntKind.u8.bits) (hb : b.toNat < 32) {K : Val → CTy → Prop}
    (hK : K (.int .u32 (BitVec.ofNat 32 (x / 2 ^ b.toNat))) (.int .u32)) :
    vcBinary cfg tags m .shr (.int .u32 (BitVec.ofNat 32 x)) (.int .u32) (.int .u8 b) (.int .u8) K := by
  show (0 ≤ valIntNum .u8 b ∧ valIntNum .u8 b < (IntKind.u32.bits : Int)) ∧
    K (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 (BitVec.ofNat 32 x)) >>>
      (valIntNum .u8 b).toNat)) (.int .u32)
  have e1 : valIntNum .u32 (BitVec.ofNat 32 x) = (x : Int) := by
    show ((BitVec.ofNat 32 x).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  have e2 : valIntNum .u8 b = (b.toNat : Int) := rfl
  rw [e1, e2, Int.toNat_natCast]
  refine ⟨⟨by omega, by change (b.toNat : Int) < 32; omega⟩, ?_⟩
  have e : (BitVec.ofInt IntKind.u32.bits (x : Int) >>> b.toNat) = BitVec.ofNat 32 (x / 2 ^ b.toNat) := by
    change BitVec.ofInt 32 (x : Int) >>> b.toNat = _
    rw [BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
      Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]
  rw [e]; exact hK

theorem vcBinary_add_u16_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (v : BitVec IntKind.u16.bits) (y : Nat) (hy : y < 2 ^ 31) {K : Val → CTy → Prop}
    (hK : K (.int .u32 (BitVec.ofNat 32 (v.toNat + y))) (.int .u32)) :
    vcBinary cfg tags m .add (.int .u16 v) (.int .u16) (.int .u32 (BitVec.ofNat 32 y)) (.int .u32) K := by
  have hv : v.toNat < 65536 := v.isLt
  have e2 : (BitVec.ofNat 32 y).toNat = y := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  show (false = true → _) ∧ K (.int .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u16 v) +
      BitVec.ofInt IntKind.u32.bits (((BitVec.ofNat 32 y).toNat : Nat) : Int))) (.int .u32)
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  have e : BitVec.ofInt IntKind.u32.bits (valIntNum .u16 v) +
      BitVec.ofInt IntKind.u32.bits (((BitVec.ofNat 32 y).toNat : Nat) : Int) = BitVec.ofNat 32 (v.toNat + y) := by
    rw [e2]
    change BitVec.ofInt 32 (v.toNat : Int) + BitVec.ofInt 32 (y : Int) = _
    rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofNat_add_ofNat]
  rw [e]; exact hK

def ibSubIdxE : CExpr :=
  .binary .add (.member (.var "last") "val")
    (.paren (.binary .shr
      (ibBitsE (.paren (.binary .add (.member (.var "last") "bits") (.member (.var "last") "op"))))
      (.member (.var "last") "bits")))

theorem ib_sub_index_expr {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {lv : CodeVal}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IbCore ctx strict rv sf sv s) (hlast : sv.last = some lv)
    (hL : lv.bits.toNat + lv.op.toNat ≤ 15)
    (hK : K (.int .u32 (BitVec.ofNat 32 (lv.val.toNat + subIdx lv.bits.toNat lv.op.toNat rv.hold)))
      (.int .u32) s [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] ibSubIdxE K := by
  obtain ⟨_, _, _, ⟨_, hlcv⟩⟩ := hc.stk_at
  obtain ⟨hl0, hl1, hl2⟩ := hlcv lv hlast
  have hh64 := ib_hold64 hc
  rcases s with ⟨regs, stk, m, os⟩
  unfold ibSubIdxE
  rw [vcExprR_binary_mk]
  refine ib_read_last hc (ib_fl_code ctx).2.2 hl2 (fun _ hp => by cases hp) ?_
  try dsimp only
  rw [vcExprR_paren_mk, vcExprR_binary_mk]
  unfold ibBitsE
  refine vc_bits_expr (n := lv.bits.toNat + lv.op.toNat) (ik := .i32)
    (nbv := BitVec.ofNat 32 (lv.bits.toNat + lv.op.toNat)) hc.regs_eq hh64 (by omega)
    (ib_i32_ofNat_num _ (by omega)) (by simp) (fun K' hK' => ?_) ?_
  · rw [vcExprR_paren_mk, vcExprR_binary_mk]
    refine ib_read_last hc (ib_fl_code ctx).2.1 hl1 (fun _ hp => by cases hp) ?_
    try dsimp only
    refine ib_read_last hc (ib_fl_code ctx).1 hl0 (fun _ hp => by cases hp) ?_
    try dsimp only
    exact vcBinary_add_u8_u8 _ _ hK'
  · refine ib_read_last hc (ib_fl_code ctx).2.1 hl1 (fun _ hp => by cases hp) ?_
    try dsimp only
    have hmlt : rv.hold % 2 ^ (lv.bits.toNat + lv.op.toNat) < 2 ^ 32 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
    refine vcBinary_shr_u32_u8 _ hmlt _ (by show lv.bits.toNat < 32; omega) ?_
    try dsimp only
    have hsl : subIdx lv.bits.toNat lv.op.toNat rv.hold < 2 ^ 31 :=
      Nat.lt_of_lt_of_le (subIdx_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by omega))
    exact vcBinary_add_u16_u32 _ _ hsl hK

end Zlib.Proof.Infback
