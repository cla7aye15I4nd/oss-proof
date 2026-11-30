import Zlib.Proof.Infback.Modes.Len.Len54

/-!
# `Zlib.Proof.InfbackModesLen55` — copy-loop body: `copy = state->wsize - state->offset;` and the
`from` / `copy` split
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_bv_sub_ofNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 32)]
  omega

/-- `copy = state->wsize - state->offset;` -/
theorem vc_copy_wsoff {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s) (hoff : sf.offset ≤ 2 ^ ctx.ibw.wbits)
    (hk : ∀ s',
      IbCore ctx strict { rv with copy := .int .u32 (BitVec.ofNat 32 (2 ^ ctx.ibw.wbits - sf.offset)) }
        sf sv s' → s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "copy") (.binary .sub (ibStF "wsize") (ibStF "offset")))) := by
  have hc0 := hc
  have hw15 : ctx.ibw.wbits ≤ 15 := hc.ibw_inv.2.2.2.2.1
  have hpw : 2 ^ ctx.ibw.wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hw15
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hws := ib_read_wsize hc
  have r5 := hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_cp : (mkIbRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [hlu_cp, vcDiscardAssignVarCont_some]
  unfold ibStF
  rw [vcExprR_binary_mk]
  refine ib_read_state_u32 hc0 (ib_fl_st_u32 ctx "wsize" 72 (by zlib_schema_field_tac)) hws (by simp) rfl ?_
  refine ib_read_state_u32 hc0 (ib_fl_st_u32 ctx "offset" 112 (by zlib_schema_field_tac)) r5 (by simp) rfl ?_
  erw [vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [ib_bv_sub_ofNat hoff (by omega)]
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_cp, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  erw [vcCast_u32_id]
  refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  have hset : (mkIbRegs ctx rv).set "copy" (.int .u32 (BitVec.ofNat 32 (2 ^ ctx.ibw.wbits - sf.offset)))
      (.int .u32) =
      mkIbRegs ctx { rv with copy := .int .u32 (BitVec.ofNat 32 (2 ^ ctx.ibw.wbits - sf.offset)) } := rfl
  rw [hset]
  exact hk _ (hc.with_regs _ hc.ret_ty hc.len_ty hc.from_ty (Or.inl ⟨_, rfl⟩)
    hc.bits_le hc.hold_lt hc.have_lt hc.in_buf hc.win_ok) rfl rfl

theorem ib_evalPtrAdd_u8 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {blk : Block} {d : Int}
    (hb : m.blocks b = some blk) (hlo : 0 ≤ off.toInt + d) (hhi : off.toInt + d ≤ blk.size) :
    evalPtrAdd zlibPointerConfig tags m (.ptr b off) (.int .u8) d = some (.ptr b (Int64.ofInt (off.toInt + d))) := by
  unfold evalPtrAdd
  by_cases h0 : d = 0
  · subst h0
    simp [zlibPointerConfig, Int64.ofInt_toInt]
  · have hb0 : (d == 0 && zlibPointerConfig.allowAddZeroAny) = false := by simp [h0]
    rw [hb0]
    simp only [Bool.false_eq_true, ↓reduceIte, hb, bind, Option.bind]
    have hsz' : max 1 ((sizeofTy tags (.int .u8) : Nat) : Int) = 1 := by rw [sizeofTy_int]; rfl
    rw [hsz', Int.mul_one]
    simp [hlo, hhi]

theorem ib_applyBinary_ptr_u32 {tags : TypeEnv} {m : Mem} {v : Val} {c : Nat} {op : BinOp}
    (hop : op = .add ∨ op = .sub) (hc : c < 2 ^ 32) :
    applyBinary zlibPointerConfig tags m op v (.ptr (.int .u8)) (.int .u32 (BitVec.ofNat 32 c)) (.int .u32) =
      (evalPtrAdd zlibPointerConfig tags m v (.int .u8) (if op = .add then (c : Int) else -(c : Int))).map
        (·, .ptr (.int .u8)) := by
  have hcn : (BitVec.ofNat 32 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  rcases hop with rfl | rfl
  · simp [applyBinary, CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed]
    erw [hcn]
  · simp [applyBinary, CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed]
    erw [hcn]

/-- `from = put + copy;` / `from = put - state->offset;` (generic second operand `e` with `u32`
value `c`). -/
theorem vc_from_put {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {op : BinOp} {e : CExpr} {c : Nat} {fb : BlockId} {fo : Int64}
    (hc : IbCore ctx strict rv sf sv s) (hop : op = .add ∨ op = .sub) (hc32 : c < 2 ^ 32)
    (he : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop),
      K (.int .u32 (BitVec.ofNat 32 c)) (.int .u32) s [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] e K)
    (hev : evalPtrAdd zlibPointerConfig ctx.prog.tags s.mem rv.put (.int .u8)
      (if op = .add then (c : Int) else -(c : Int)) = some (.ptr fb fo))
    (hk : ∀ s', IbCore ctx strict { rv with from_ := .ptr fb fo } sf sv s' → s'.mem = s.mem →
      s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "from") (.binary op (.var "put") e))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_fr : (mkIbRegs ctx rv).lookup "from" = some (rv.from_, .ptr (.int .u8)) := rfl
  have hlu_put : (mkIbRegs ctx rv).lookup "put" = some (rv.put, .ptr (.int .u8)) := rfl
  have hput := hc.win_ok.2.2.1
  rw [hlu_fr, vcDiscardAssignVarCont_some, vcExprR_binary_mk, vcExprR_var_mk, hlu_put, vcVarCont_some]
  refine ⟨by decide, by simp, by rw [hput]; exact Val.noConfusion, ?_⟩
  refine he _ ?_
  rw [hput] at hev ⊢
  unfold vcBinary
  dsimp only [CTy.decay]
  have hne : (op == BinOp.eq || op == BinOp.ne) = false := by rcases hop with rfl | rfl <;> rfl
  simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [ib_applyBinary_ptr_u32 hop hc32, hev]
  dsimp only [Option.map]
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_fr, vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  simp [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?]
  refine ⟨Or.inr ⟨fb, fo, rfl⟩, fun off' hoff' => ?_⟩
  subst off'
  have hset : (mkIbRegs ctx rv).set "from" (.ptr fb fo) (.ptr (.int .u8)) =
      mkIbRegs ctx { rv with from_ := .ptr fb fo } := rfl
  rw [hset]
  exact hk _ (hc.with_regs _ hc.ret_ty hc.len_ty (Or.inl (Or.inr ⟨fb, fo, rfl⟩)) hc.copy_ty
    hc.bits_le hc.hold_lt hc.have_lt hc.in_buf hc.win_ok) rfl rfl

end Zlib.Proof.Infback
