import Zlib.Proof.Infback.Modes.Table.Table27

/-!
# `Zlib.Proof.InfbackModesTable28` — the `16` repeat arm:
`NEEDBITS(here.bits + 2); DROPBITS(here.bits); if (state->have == 0) BAD;
len = (unsigned)(state->lens[state->have - 1]); copy = 3 + BITS(2); DROPBITS(2);`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `len = rhs;` for an rhs evaluating to a `u32` without side effects. -/
theorem vc_set_len {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {rhs : CExpr} {bv : BitVec IntKind.u32.bits}
    (hc : IbCore ctx strict rv sf sv s)
    (he : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop) mv,
      "state" ∉ mv → K (.int .u32 bv) (.int .u32) s mv [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv [] rhs K)
    (hk : ∀ s', IbCore ctx strict { rv with len := .int .u32 bv } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "len") rhs)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_cp : (mkIbRegs ctx rv).lookup "len" = some (rv.len, .int .u32) := rfl
  rw [hlu_cp, vcDiscardAssignVarCont_some]
  refine he _ _ (by simp) ?_
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_cp, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  erw [vcCast_u32_id]
  refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  have hb1 : bv1 = bv := by first | exact hbv1 | exact hbv1.symm
  rw [hb1]
  dsimp only
  have hset : (mkIbRegs ctx rv).set "len" (.int .u32 bv) (.int .u32) =
      mkIbRegs ctx { rv with len := .int .u32 bv } := rfl
  rw [hset]
  exact hk _ (hc.with_regs _ hc.ret_ty (Or.inl ⟨_, rfl⟩) hc.from_ty hc.copy_ty
    hc.bits_le hc.hold_lt hc.have_lt hc.in_buf hc.win_ok) rfl rfl

theorem ib_cast_u16_u32 {m : Mem} (bv : BitVec IntKind.u16.bits) {K : Val → CTy → Prop} :
    vcCast m (.int .u32) (.int .u16 bv) K = K (.int .u32 (BitVec.ofNat 32 bv.toNat)) (.int .u32) := by
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast,
    valIntNum, IntKind.signed]
  rw [BitVec.ofInt_natCast]; rfl

/-- `(unsigned)(state->lens[state->have - 1])` -/
theorem ib_lens_prev_expr {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {mv : List String} {v : BitVec 16}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IbCore ctx strict rv sf sv s) (h1 : 1 ≤ sf.shave) (hsh : sf.shave ≤ 320)
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofNat (168 + 2 * (sf.shave - 1))) (.int .u16) =
      some (.int .u16 v))
    (hmv : "state" ∉ mv)
    (hK : K (.int .u32 (BitVec.ofNat 32 v.toNat)) (.int .u32) s mv []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv []
      (.cast (.int .u32) (.paren (.index (.arrow (.var "state") "lens")
        (.binary .sub (.arrow (.var "state") "have") (.lit 1))))) K := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, r14, _⟩ := hc.state_at
  have hb12 : sf.shave < 2 ^ 32 := by omega
  have r14 := r14 hb12
  obtain ⟨stblk, hstb, _, _, hstsz, _⟩ := hc.ibw_inv.1
  have hfl_lens : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "lens" =
      some (168, .array (.int .u16) (some 320)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "lens" = some _)
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_index_mk]
  refine ib_read_state_arr hc hfl_lens hmv ?_
  try dsimp only [CTy.decay, CTy.unqual]
  rw [vcExprR_binary_mk]
  refine ib_read_state_u32 hc (ib_fl_u32 ctx "have" 156 (by zlib_schema_field_tac)) r14 hmv rfl ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [vcBinary_sub_u32_i32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  have hsub : (BitVec.ofNat IntKind.u32.bits sf.shave -
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt) =
      BitVec.ofNat IntKind.u32.bits (sf.shave - 1) := by
    show (BitVec.ofNat 32 sf.shave - BitVec.ofInt 32 (BitVec.ofInt IntKind.i32.bits 1).toInt : BitVec 32) =
      BitVec.ofNat 32 (sf.shave - 1)
    apply BitVec.eq_of_toNat_eq
    have e1 : (BitVec.ofInt 32 (BitVec.ofInt IntKind.i32.bits 1).toInt).toNat = 1 := by decide
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, e1]
    simp only [Nat.reducePow]
    omega
  erw [hsub]
  have hv : Sem.valAsInt? (.int .u32 (BitVec.ofNat 32 (sf.shave - 1))) =
      some (.u32, ((sf.shave - 1 : Nat) : Int)) := by
    simp only [Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq, true_and]
    change ((BitVec.ofNat 32 (sf.shave - 1)).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  erw [hv]
  try dsimp only
  have h168 : Int64.ofInt ((0 : Int64).toInt + (168 : Nat)) = Int64.ofNat 168 := rfl
  rw [h168]
  rw [ib_evalPtrAdd_u16 hstb (by decide) (by change 168 + 2 * (sf.shave - 1) ≤ _; omega)]
  try dsimp only
  have hoff2 : Int64.ofInt ((Int64.ofNat 168).toInt + ((sf.shave - 1 : Nat) : Int) * 2) =
      Int64.ofNat (168 + 2 * (sf.shave - 1)) := by
    rw [show (Int64.ofNat 168).toInt = 168 from rfl,
      show (168 : Int) + ((sf.shave - 1 : Nat) : Int) * 2 = ((168 + 2 * (sf.shave - 1) : Nat) : Int) by omega]
    exact ib_i64_ofInt_nat _ (by omega)
  rw [hoff2]
  unfold vcReadHeapPlace
  try dsimp only [CTy.unqual]
  refine ⟨rfl, ⟨stblk, hstb⟩, ?_⟩
  refine ⟨fun p hp => absurd hp (List.not_mem_nil), ?_⟩
  rw [hrd]
  try dsimp only
  erw [ib_cast_u16_u32]
  exact hK

end Zlib.Proof.Infback
