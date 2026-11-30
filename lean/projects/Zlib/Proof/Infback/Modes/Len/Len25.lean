import Zlib.Proof.Infback.Modes.Len.Len24

/-!
# `Zlib.Proof.InfbackModesLen25` — `state->hold = hold;`, `state->bits = bits;`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `state->hold = hold;` -/
theorem vc_state_store_hold {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {m : Mem} {os : OSState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os })
    (hk : ∀ m', MemMutRange m m' ctx.ibw.stBid 96 104 →
      Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat 96) (.int .u64) =
        some (.int .u64 (BitVec.ofNat 64 rv.hold)) →
      IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os } →
      k.normal { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os }
      (.expr (.assign .eq (.arrow (.var "state") "hold") (.var "hold"))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "hold" = some (96, .int .u64) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "hold" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  have hlu : (mkIbRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat 64 rv.hold), .int .u64) := rfl
  rw [vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  unfold vcAssignPlaceFinish
  have hoff : Int64.ofInt ((0 : Int64).toInt + (96 : Nat)) = Int64.ofNat 96 := rfl
  rw [hoff]
  obtain ⟨stblk, hstb, _⟩ := hc.ibw_inv.1
  obtain ⟨m2, hwr, hrd, hmut⟩ :=
    writeVal_state_scalar (m := m) hc.ibw_inv 96 (.int .u64)
      (.int .u64 (BitVec.ofNat 64 rv.hold)) (by rw [sizeofTy_int]; decide)
      ⟨1, by rw [alignofTy_int]; rfl⟩ (by rw [alignofTy_int]; rfl) rfl ⟨_, rfl⟩
  have hmut' : MemMutRange m m2 ctx.ibw.stBid 96 104 := by
    rw [sizeofTy_int] at hmut; exact hmut
  have hc2 := hc.step_st_mut hmut' (Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩)))
    (IbStateAt.congr_mid hc.ibw_inv hc.state_at hmut' (by decide) (by decide))
    (hc.win_ok.congr_win (hmut'.2.1 _ ctx.blocks_disj.2.2))
  simp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.ofIntCast, CTy.unqual, CTy.isVoid,
    CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum, BitVec.ofInt_natCast]
  dsimp only [IntKind.bits]
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ⟨_, rfl⟩, ?_⟩
  rw [hwr]
  exact hk m2 hmut' hrd hc2

/-- `state->bits = bits;` -/
theorem vc_state_store_bits {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {m : Mem} {os : OSState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os })
    (hk : ∀ m', MemMutRange m m' ctx.ibw.stBid 104 108 →
      Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat 104) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 rv.bits)) →
      IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os } →
      k.normal { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os }
      (.expr (.assign .eq (.arrow (.var "state") "bits") (.var "bits"))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "bits" = some (104, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "bits" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  have hlu : (mkIbRegs ctx rv).lookup "bits" =
      some (.int .u32 (BitVec.ofNat 32 rv.bits), .int .u32) := rfl
  rw [vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  unfold vcAssignPlaceFinish
  have hoff : Int64.ofInt ((0 : Int64).toInt + (104 : Nat)) = Int64.ofNat 104 := rfl
  rw [hoff]
  obtain ⟨stblk, hstb, _⟩ := hc.ibw_inv.1
  obtain ⟨m2, hwr, hrd, hmut⟩ :=
    writeVal_state_scalar (m := m) hc.ibw_inv 104 (.int .u32)
      (.int .u32 (BitVec.ofNat 32 rv.bits)) (by rw [sizeofTy_int]; decide)
      ⟨2, by rw [alignofTy_int]; rfl⟩ (by rw [alignofTy_int]; rfl) rfl ⟨_, rfl⟩
  have hmut' : MemMutRange m m2 ctx.ibw.stBid 104 108 := by
    rw [sizeofTy_int] at hmut; exact hmut
  have hc2 := hc.step_st_mut hmut' (Or.inr (Or.inr (Or.inr ⟨by decide, by decide⟩)))
    (IbStateAt.congr_mid hc.ibw_inv hc.state_at hmut' (by decide) (by decide))
    (hc.win_ok.congr_win (hmut'.2.1 _ ctx.blocks_disj.2.2))
  simp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.ofIntCast, CTy.unqual, CTy.isVoid,
    CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum, BitVec.ofInt_natCast]
  dsimp only [IntKind.bits]
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ⟨_, rfl⟩, ?_⟩
  rw [hwr]
  exact hk m2 hmut' hrd hc2

end Zlib.Proof.Infback
