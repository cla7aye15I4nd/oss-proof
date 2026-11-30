import Zlib.Proof.Infback.Modes.Len.Len3

/-!
# `Zlib.Proof.InfbackModesLen4` — helpers for the literal arm:
`*put++ = (unsigned char)(state->length);` and `left--;`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem vcBinary_ptr_add1_u8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {b : BlockId}
    {off : Int64} {blk : Block}
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hlt : off.toInt.toNat < blk.size)
    {K : Val → CTy → Prop}
    (hk : K (.ptr b (Int64.ofInt (off.toInt + 1))) (.ptr (.int .u8))) :
    vcBinary cfg tags m .add (.ptr b off) (.ptr (.int .u8))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 1)) (.int .i32) K := by
  change match Option.map (·, CTy.ptr (.int .u8)) (Sem.evalPtrAdd cfg tags m (.ptr b off) (.int .u8) 1) with
    | some (rv, rt) => K rv rt | none => False
  unfold Sem.evalPtrAdd
  have hnz : ((1 : Int) == 0 && cfg.allowAddZeroAny) = false := by simp
  have hsz1 : (max 1 (sizeofTy tags (.int .u8)) : Int) = 1 := by rw [sizeofTy_int]; decide
  have hg : (0 ≤ off.toInt + 1 && off.toInt + 1 ≤ ↑blk.size) = true := by simp; omega
  simpa only [hnz, Bool.false_eq_true, ↓reduceIte, hb, hsz1, Int.mul_one, bind, Option.bind, guard, hg,
    pure, Pure.pure, Option.map] using hk

theorem ib_readVal_u8_byte {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} {off : Int64} {v : Val}
    (hb : m.blocks b = some blk) (hin : Mem.inBounds blk off 1 = true)
    (hrv : Sem.readVal tags m b off (.int .u8) = some v) :
    ∃ u, blk.bytes off.toInt.toNat = .byte u := by
  unfold Sem.readVal at hrv
  simp only [CTy.unqual, CTy.intKind?, bind, Option.bind, pure, Pure.pure, hb] at hrv
  cases hal : Mem.isAligned blk off IntKind.u8.align with
  | false => simp [hal, guard] at hrv
  | true =>
    simp only [hal, guard_true] at hrv
    have hbytes1 : IntKind.u8.bytes = 1 := rfl
    rw [hbytes1] at hrv
    have hrb := readBytes_of_bounds hb hin
    change m.readBytes b off 1 = some [blk.bytes (off.toInt.toNat + 0)] at hrb
    rw [hrb, Nat.add_zero] at hrv
    simp only at hrv
    cases hx : blk.bytes off.toInt.toNat with
    | byte u => exact ⟨u, rfl⟩
    | _ => rw [hx] at hrv; simp [Mem.decodeInt, Mem.decodeInt.go, guard, bind, Option.bind, IntKind.bytes, IntKind.bits] at hrv

/-- `left--;` on the `left` register. -/
theorem vc_left_dec {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {stk : Env} {m : Mem} {os : OSState} {k : ContPost}
    (hl1 : 1 ≤ rv.left) (hl32 : rv.left < 2 ^ 32)
    (hk : k.normal { regs := mkIbRegs ctx { rv with left := rv.left - 1 }, stack := stk, mem := m, os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIbRegs ctx rv, stack := stk, mem := m, os := os } (.expr (.incDec .postDec (.var "left"))) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_incDec_mk, vcExprR_incDec_var_mk]
  have hlu : (mkIbRegs ctx rv).lookup "left" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.left), .int .u32) := rfl
  rw [hlu, vcIncDecVarCont_some]
  refine ⟨by decide, Val.noConfusion, rfl, ?_⟩
  rw [vcBinary_add_u32_i32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hdec : BitVec.ofNat IntKind.u32.bits rv.left +
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt =
      BitVec.ofNat IntKind.u32.bits (rv.left - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hm1 : (BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt).toNat = 2 ^ 32 - 1 := rfl
    change (BitVec.ofNat 32 rv.left + BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt).toNat =
      (BitVec.ofNat 32 (rv.left - 1)).toNat
    rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl32]
    have hsum : rv.left + (2 ^ 32 - 1) = (rv.left - 1) + 2 ^ 32 := by omega
    rw [hsum, Nat.add_mod_right]
  rw [hdec, vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv hbv => ?_⟩
  subst hbv
  have hset : (mkIbRegs ctx rv).set "left"
      (.int .u32 (BitVec.ofNat IntKind.u32.bits (rv.left - 1))) (.int .u32) =
      mkIbRegs ctx { rv with left := rv.left - 1 } := rfl
  rw [hset]
  exact hk

/-- `*put++ = (unsigned char)(state->length);` with `put` inside the window (`left ≥ 1`). -/
theorem vc_lit_store {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {m : Mem} {os : OSState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os })
    (hl1 : 1 ≤ rv.left) (hkn : sf.length < 2 ^ 32)
    (hk : ∀ m',
      MemMutRange m m' ctx.ibw.winBid
        (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - rv.left))
        (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - rv.left) + 1) →
      (∃ wblk', m'.blocks ctx.ibw.winBid = some wblk' ∧
        ∃ u, wblk'.bytes (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - rv.left)) = .byte u) →
      k.normal { regs := mkIbRegs ctx { rv with put := .ptr ctx.ibw.winBid (Int64.ofInt ((Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat))).toInt + 1)) }, stack := ctx.stkEnv, mem := m', os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os }
      (.expr (.assign .eq (.deref (.incDec .postInc (.var "put")))
        (.cast (.int .u8) (.paren (.arrow (.var "state") "length"))))) := by
  obtain ⟨_, hleft, hput, _⟩ := hc.win_ok
  rcases hc.ibw_inv.2.2.2.2.2.1 with ⟨_, _, wblk, hinj_w, hwb, hwp, hwinb⟩
  cases hinj_w
  obtain ⟨h0w, hbw⟩ := inBounds_iff.mp hwinb
  have hsz := wblk.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have hpos : 0 < 2 ^ ctx.ibw.wbits := Nat.two_pow_pos _
  have hoff0 : (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat))).toInt =
      ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hoffN : (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat))).toInt.toNat =
      ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - rv.left) := by
    rw [hoff0]; omega
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_deref_mk, vcExprL_deref_mk, vcExprR_incDec_var_mk]
  have hlu : (mkIbRegs ctx rv).lookup "put" = some (rv.put, .ptr (.int .u8)) := rfl
  rw [hlu, vcIncDecVarCont_some, hput]
  refine ⟨by decide, Val.noConfusion, rfl, ?_⟩
  refine vcBinary_ptr_add1_u8 hwb (by rw [hoff0]; omega) (by rw [hoffN]; omega) ?_
  unfold vcCast
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩
  subst hoff'
  try dsimp only
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  -- rhs: `(unsigned char)(state->length)`
  rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_st : ((mkIbRegs ctx rv).set "put" (.ptr ctx.ibw.winBid (Int64.ofInt ((Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat))).toInt + 1))) (.ptr (.int .u8))).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  have hfl_len : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" =
      some (108, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_len]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have h108 : Int64.ofInt ((0 : Int64).toInt + (108 : Nat)) = 108 := rfl
  have hrd : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 108 (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 sf.length)) := hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hkn
  obtain ⟨stblk, hstb, _⟩ := hc.ibw_inv.1
  rw [h108, hrd]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  refine ⟨⟨wblk, hwb⟩, (fun _ hp => by cases hp), ?_⟩
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
  refine ⟨⟨_, rfl⟩, ?_⟩
  have hin1 : Mem.inBounds wblk (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat))) 1 = true :=
    inBounds_iff.mpr ⟨by rw [hoff0]; omega, by rw [hoffN]; omega⟩
  obtain ⟨m', hwr, hrd', hmut⟩ := writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
    (ty := .int .u8) hwb hwp (by rw [sizeofTy_int]; exact hin1) (by rw [alignofTy_int]; exact isAligned_one (by rw [hoff0]; omega))
    rfl ⟨_, rfl⟩
  rw [hwr]
  try dsimp only
  have hmut' : MemMutRange m m' ctx.ibw.winBid
      (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - rv.left))
      (ctx.ibw.winOff.toInt.toNat + (2 ^ ctx.ibw.wbits - rv.left) + 1) := by
    rw [sizeofTy_int, hoffN] at hmut; exact hmut
  obtain ⟨wblk', hwb', hmeta, _⟩ := hmut'.2.2 wblk hwb
  have hin1' : Mem.inBounds wblk' (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat))) 1 = true := by
    simpa [Mem.inBounds, hmeta.1] using hin1
  obtain ⟨u, hu⟩ := ib_readVal_u8_byte hwb' hin1' hrd'
  exact hk m' hmut' ⟨wblk', hwb', u, by rw [← hoffN]; exact hu⟩

end Zlib.Proof.Infback
