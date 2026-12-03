import Zlib.Proof.Infback.Modes.Len.Len46

/-!
# `Zlib.Proof.InfbackModesLen47` — `[62]` invalid distance code, `[63]` `state->offset = here.val`,
ASTs of `[62..65]`
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

def ibDistInvA : AnnStmt :=
  .ifStmt (.binary .bitAnd (.member (.var "here") "op") (.lit 64))
    (.block [.expr (ibMsg "invalid distance code"), .expr (ibSetMode "BAD"), .breakStmt]) none

def ibDistSetOffsetA : AnnStmt :=
  .expr (.assign .eq (.arrow (.var "state") "offset") (.cast (.int .u32) (.member (.var "here") "val")))

def ibDistExtraIfA (ctx : IbCtx) (strict : Bool) (nFn : SymState → Nat) : AnnStmt :=
  .ifStmt (.binary .ne ibStExtraE (.lit 0))
    (.block [ibNeedAnn ctx strict nFn ibStExtraE,
      .expr (.assign .addEq (.arrow (.var "state") "offset") (ibBitsE ibStExtraE)),
      ibDropAnn ibStExtraE])
    none

theorem ibSwitchList_len62 (ctx : IbCtx) (strict : Bool) (nFn : SymState → Nat) :
    ibSwitchList.drop 62 = ibDistInvA.erase :: ibDistSetOffsetA.erase :: ibLenExtraA.erase ::
      (ibDistExtraIfA ctx strict nFn).erase :: ibSwitchList.drop 66 := rfl

theorem IbStateAt.set_offset {ctx : IbCtx} {m m' : Mem} {sf : IbFields} {L : Nat}
    (hibw : InflateBackInv ctx.prog.tags m (.ptr ctx.sb ctx.soff) ctx.ibw)
    (hsf : IbStateAt ctx m sf)
    (hmut : MemMutRange m m' ctx.ibw.stBid 112 116)
    (hrd : Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat 112) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 L)))
    (hL : L < 2 ^ 32) :
    IbStateAt ctx m' { sf with offset := L } := by
  rcases hsf with ⟨b1, b2, b3, b4, _, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
    r1, r2, r3, r4, _, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
  have hlo := fun off ty (hhi : off + sizeofTy ctx.prog.tags ty ≤ 112) =>
    state_readVal_disj (m1 := m) hibw hmut off ty (by omega) (Or.inl hhi)
  have hhi := fun off ty (hlo : 116 ≤ off) (hb : off + sizeofTy ctx.prog.tags ty ≤ 808) =>
    state_readVal_disj (m1 := m) hibw hmut off ty hb (Or.inr hlo)
  exact ⟨b1, b2, b3, b4, Nat.le_of_lt hL, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
    (hlo 8 _ (by rw [sizeofTy_int]; decide)).trans r1,
    (hlo 12 _ (by rw [sizeofTy_int]; decide)).trans r2,
    (hlo 76 _ (by rw [sizeofTy_int]; decide)).trans r3,
    IbRdK.congr (hlo 108 _ (by rw [sizeofTy_int]; decide)) r4,
    fun _ => hrd,
    IbRdK.congr (hhi 116 _ (by decide) (by rw [sizeofTy_int]; decide)) r6,
    IbRdK.congr (hhi 120 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r7,
    IbRdK.congr (hhi 128 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r8,
    IbRdK.congr (hhi 136 _ (by decide) (by rw [sizeofTy_int]; decide)) r9,
    IbRdK.congr (hhi 140 _ (by decide) (by rw [sizeofTy_int]; decide)) r10,
    IbRdK.congr (hhi 144 _ (by decide) (by rw [sizeofTy_int]; decide)) r11,
    IbRdK.congr (hhi 148 _ (by decide) (by rw [sizeofTy_int]; decide)) r12,
    IbRdK.congr (hhi 152 _ (by decide) (by rw [sizeofTy_int]; decide)) r13,
    IbRdK.congr (hhi 156 _ (by decide) (by rw [sizeofTy_int]; decide)) r14,
    IbRdK.congr (hhi 160 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r15⟩

theorem vc_set_offset_here {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    (hc : IbCore ctx strict rv sf sv s) (hhere : sv.here = some cv)
    (hk : ∀ m3, MemMutRange s.mem m3 ctx.ibw.stBid 112 116 →
      IbCore ctx strict rv { sf with offset := cv.val.toNat } sv { s with mem := m3 } →
      k.normal { s with mem := m3 }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s ibDistSetOffsetA := by
  obtain ⟨_, _, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨_, _, hr2⟩ := hcv cv hhere
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibDistSetOffsetA
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_off : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "offset" =
      some (112, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "offset" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_off]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_cast_mk]
  refine ib_read_here hc (ib_fl_code ctx).2.2 hr2 (fun _ hp => by cases hp) ?_
  erw [ib_cast_u16_u32]
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  erw [vcCast_u32_id]
  have h112 : Int64.ofInt ((0 : Int64).toInt + (112 : Nat)) = Int64.ofNat 112 := rfl
  rw [h112]
  have hL : cv.val.toNat < 2 ^ 32 := Nat.lt_trans cv.val.isLt (by decide)
  obtain ⟨stblk2, hstb2, _⟩ := hc.ibw_inv.1
  obtain ⟨m3, hwr, hc3, _, hmut3⟩ := ib_write_state_u32 (sf' := { sf with offset := cv.val.toNat })
    112 cv.val.toNat hc (by decide) (by decide) (by decide)
    (fun m' hmut hrd => IbStateAt.set_offset hc.ibw_inv hc.state_at hmut hrd hL) rfl
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ⟨_, rfl⟩, ?_⟩
  erw [hwr]
  exact hk m3 hmut3 hc3

end Zlib.Proof.Infback
