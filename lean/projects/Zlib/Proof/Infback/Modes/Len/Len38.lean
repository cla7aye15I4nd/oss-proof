import Zlib.Proof.Infback.Modes.Len.Len37

/-!
# `Zlib.Proof.InfbackModesLen38` — `state->extra = (unsigned)(here.op) & 15;` (`[57]`)
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem IbStateAt.set_extra {ctx : IbCtx} {m m' : Mem} {sf : IbFields} {L : Nat}
    (hibw : InflateBackInv ctx.prog.tags m (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hsf : IbStateAt ctx m sf)
    (hmut : MemMutRange m m' ctx.ibw.stBid 116 120)
    (hrd : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat 116) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 L)))
    (hL : L < 2 ^ 32) :
    IbStateAt ctx m' { sf with extra := L } := by
  rcases hsf with ⟨b1, b2, b3, b4, b5, _, b7, b8, b9, b10, b11, b12, t1, t2, t3,
    r1, r2, r3, r4, r5, _, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
  have hlo := fun off ty (hhi : off + sizeofTy ctx.prog.tags ty ≤ 116) =>
    state_readVal_disj (m1 := m) hibw hmut off ty (by omega) (Or.inl hhi)
  have hhi := fun off ty (hlo : 120 ≤ off) (hb : off + sizeofTy ctx.prog.tags ty ≤ 808) =>
    state_readVal_disj (m1 := m) hibw hmut off ty hb (Or.inr hlo)
  exact ⟨b1, b2, b3, b4, b5, Nat.le_of_lt hL, b7, b8, b9, b10, b11, b12, t1, t2, t3,
    (hlo 8 _ (by rw [sizeofTy_int]; decide)).trans r1,
    (hlo 12 _ (by rw [sizeofTy_int]; decide)).trans r2,
    (hlo 76 _ (by rw [sizeofTy_int]; decide)).trans r3,
    IbRdK.congr (hlo 108 _ (by rw [sizeofTy_int]; decide)) r4,
    IbRdK.congr (hlo 112 _ (by rw [sizeofTy_int]; decide)) r5,
    fun _ => hrd,
    IbRdK.congr (hhi 120 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r7,
    IbRdK.congr (hhi 128 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r8,
    IbRdK.congr (hhi 136 _ (by decide) (by rw [sizeofTy_int]; decide)) r9,
    IbRdK.congr (hhi 140 _ (by decide) (by rw [sizeofTy_int]; decide)) r10,
    IbRdK.congr (hhi 144 _ (by decide) (by rw [sizeofTy_int]; decide)) r11,
    IbRdK.congr (hhi 148 _ (by decide) (by rw [sizeofTy_int]; decide)) r12,
    IbRdK.congr (hhi 152 _ (by decide) (by rw [sizeofTy_int]; decide)) r13,
    IbRdK.congr (hhi 156 _ (by decide) (by rw [sizeofTy_int]; decide)) r14,
    IbRdK.congr (hhi 160 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r15⟩

theorem ib_and_u32_lit (x c : Nat) (hx : x < 2 ^ 32) (hc : c < 2 ^ 31) :
    vcIntBinOp .bitAnd .u32 (BitVec.ofNat 32 x) .i32 (BitVec.ofInt IntKind.i32.bits (c : Int)) =
      (True, .int .u32 (BitVec.ofNat 32 (x &&& c)), .int .u32) := by
  have e1 : valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (c : Int)) = (c : Int) :=
    ib_i32_ofInt_nat_num c hc
  show (True, Val.int .u32 (BitVec.ofInt 32 (valIntNum .u32 (BitVec.ofNat 32 x)) &&&
    BitVec.ofInt 32 (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (c : Int)))), CTy.int .u32) = _
  rw [e1]
  have e2 : valIntNum .u32 (BitVec.ofNat 32 x) = (x : Int) := by
    show ((BitVec.ofNat 32 x).toNat : Int) = (x : Int)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  rw [e2, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  have e3 : BitVec.ofNat 32 x &&& BitVec.ofNat 32 c = BitVec.ofNat 32 (x &&& c) := by
    apply BitVec.eq_of_toNat_eq
    have ha : x &&& c ≤ x := Nat.and_le_left
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show x &&& c < 2 ^ 32 by omega)]
  rw [e3]

/-- `state->extra = (unsigned)(here.op) & 15;` -/
theorem vc_len_extra {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    (hc : IbCore ctx strict rv sf sv s) (hhere : sv.here = some cv)
    (hk : ∀ m3, MemMutRange s.mem m3 ctx.ibw.stBid 116 120 →
      IbCore ctx strict rv { sf with extra := cv.op.toNat &&& 15 } sv { s with mem := m3 } →
      k.normal { s with mem := m3 }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s ibLenExtraA := by
  obtain ⟨_, _, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨hr0, _, _⟩ := hcv cv hhere
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibLenExtraA ibStExtraE
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "extra" = some (116, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "extra" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_paren_mk]
  refine ib_read_here hc (ib_fl_code ctx).1 hr0 (fun _ hp => by cases hp) ?_
  erw [ib_cast_u8_u32]
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  have hop : cv.op.toNat < 2 ^ 32 := Nat.lt_trans cv.op.isLt (by decide)
  refine ib_vcBinary_int ?_
  erw [ib_and_u32_lit _ 15 hop (by decide)]
  refine ⟨trivial, ?_⟩
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  erw [vcCast_u32_id]
  have h116 : Int64.ofInt ((0 : Int64).toInt + (116 : Nat)) = Int64.ofNat 116 := rfl
  rw [h116]
  have hL : cv.op.toNat &&& 15 < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left hop
  obtain ⟨stblk2, hstb2, _⟩ := hc.ibw_inv.1
  obtain ⟨m3, hwr, hc3, _, hmut3⟩ := ib_write_state_u32 (sf' := { sf with extra := cv.op.toNat &&& 15 })
    116 (cv.op.toNat &&& 15) hc (by decide) (by decide) (by decide)
    (fun m' hmut hrd => IbStateAt.set_extra hc.ibw_inv hc.state_at hmut hrd hL) rfl
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ⟨_, rfl⟩, ?_⟩
  erw [hwr]
  exact hk m3 hmut3 hc3

end Zlib.Proof.Infback
