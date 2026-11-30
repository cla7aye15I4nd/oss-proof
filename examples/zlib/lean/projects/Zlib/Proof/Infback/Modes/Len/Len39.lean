import Zlib.Proof.Infback.Modes.Len.Len38

/-!
# `Zlib.Proof.InfbackModesLen39` — `state->length += BITS(state->extra);`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `state->fld` read (`u32`) from register / memory facts only. -/
theorem ib_read_state_u32' {ctx : IbCtx} {contracts : ContractEnv} {s : SymState}
    {mv : List String} {fld : String} {off v : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hlu : s.regs.lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy))
    (hblk : ∃ blk, s.mem.blocks ctx.ibw.stBid = some blk)
    (hfl : fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .int .u32))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.ibw.stBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.int .u32) = some (.int .u32 (BitVec.ofNat 32 v)))
    (hmv : "state" ∉ mv)
    (hK : K (.int .u32 (BitVec.ofNat 32 v)) (.int .u32) s mv []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv []
      (.arrow (.var "state") fld) K := by
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hlu hblk hrd
  rw [vcExprR_arrow_mk, vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, hmv, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [hrd]
  exact ⟨rfl, hblk, (fun _ hp => by cases hp), hK⟩

theorem ib_fl_extra (ctx : IbCtx) :
    fieldLayout? ctx.prog.tags (.structTy "inflate_state") "extra" = some (116, .int .u32) :=
  (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
    (by zlib_schema_field_tac : inflateStateSchema.field? "extra" = some _)

theorem ib_fl_length (ctx : IbCtx) :
    fieldLayout? ctx.prog.tags (.structTy "inflate_state") "length" = some (108, .int .u32) :=
  (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
    (by zlib_schema_field_tac : inflateStateSchema.field? "length" = some _)

/-- `state->extra` read under `IbCore`. -/
theorem ib_read_extra {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {mv : List String}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IbCore ctx strict rv sf sv s) (hx : sf.extra < 2 ^ 32) (hmv : "state" ∉ mv)
    (hK : K (.int .u32 (BitVec.ofNat 32 sf.extra)) (.int .u32) s mv []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv [] ibStExtraE K := by
  obtain ⟨stblk, hstb, _⟩ := hc.ibw_inv.1
  exact ib_read_state_u32' (by rw [hc.regs_eq]; rfl) ⟨stblk, hstb⟩ (ib_fl_extra ctx)
    (hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hx) hmv hK

/-- `state->length += BITS(state->extra);` with `extra < 32`. -/
theorem vc_len_add_bits {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s) (hx : sf.extra < 32)
    (hL : sf.length + rv.hold % 2 ^ sf.extra < 2 ^ 32)
    (hk : ∀ m3, MemMutRange s.mem m3 ctx.ibw.stBid 108 112 →
      IbCore ctx strict rv { sf with length := sf.length + rv.hold % 2 ^ sf.extra } sv
        { s with mem := m3 } →
      k.normal { s with mem := m3 }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .addEq (.arrow (.var "state") "length") (ibBitsE ibStExtraE))) := by
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [ib_fl_length ctx]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  have hh64 : rv.hold < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hc.hold_lt (Nat.pow_le_pow_right (by decide) (Nat.le_trans hc.bits_le (by decide)))
  have hnbv : valIntNum IntKind.u32 (BitVec.ofNat 32 sf.extra) = (sf.extra : Int) := by
    show ((BitVec.ofNat 32 sf.extra).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold ibBitsE
  refine vc_bits_expr (n := sf.extra) (ik := .u32) (nbv := BitVec.ofNat 32 sf.extra)
    rfl hh64 hx hnbv (by simp) (fun K' hK' => ib_read_extra hc0 (by omega) (by simp) hK') ?_
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  have h108 : Int64.ofInt ((0 : Int64).toInt + (108 : Nat)) = Int64.ofNat 108 := rfl
  rw [h108]
  obtain ⟨stblk2, hstb2, _⟩ := hc.ibw_inv.1
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ?_⟩
  have hrd : Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat 108) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 sf.length)) := hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  rw [hrd]
  dsimp only
  erw [vcBinary_add_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [show BitVec.ofNat 32 sf.length + BitVec.ofNat 32 (rv.hold % 2 ^ sf.extra) =
    BitVec.ofNat 32 (sf.length + rv.hold % 2 ^ sf.extra) from BitVec.ofNat_add_ofNat _ _]
  erw [vcCast_u32_id]
  obtain ⟨m3, hwr, hc3, _, hmut3⟩ :=
    ib_write_state_u32 (sf' := { sf with length := sf.length + rv.hold % 2 ^ sf.extra })
    108 (sf.length + rv.hold % 2 ^ sf.extra) hc (by decide) (by decide) (by decide)
    (fun m' hmut hrd => IbStateAt.set_length hc.ibw_inv hc.state_at hmut hrd hL) rfl
  refine ⟨⟨_, rfl⟩, ?_⟩
  erw [hwr]
  exact hk m3 hmut3 hc3

end Zlib.Proof.Infback
