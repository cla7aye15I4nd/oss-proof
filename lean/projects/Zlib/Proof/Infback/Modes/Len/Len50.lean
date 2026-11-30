import Zlib.Proof.Infback.Modes.Len.Len49

/-!
# `Zlib.Proof.InfbackModesLen50` — `[66]`: `if (state->offset > state->wsize - (state->whave <
state->wsize ? left : 0)) { strm->msg = "invalid distance too far back"; state->mode = BAD; break; }`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

def ibStF (f : String) : CExpr := .arrow (.var "state") f

def ibFarCond : CExpr :=
  .binary .gt (ibStF "offset")
    (.binary .sub (ibStF "wsize")
      (.paren (.cond (.binary .lt (ibStF "whave") (ibStF "wsize")) (.var "left") (.lit 0))))

def ibFarA : AnnStmt :=
  .ifStmt ibFarCond
    (.block [.expr (ibMsg "invalid distance too far back"), .expr (ibSetMode "BAD"), .breakStmt]) none

theorem ibSwitchList_len66 : ibSwitchList.drop 66 = ibFarA.erase :: ibSwitchList.drop 67 := rfl

theorem ib_fl_st_u32 (ctx : IbCtx) (fld : String) (off : Nat)
    (h : inflateStateSchema.field? fld = some ⟨fld, off, .int .u32, 4, 4⟩) :
    fieldLayout? ctx.prog.tags (.structTy "inflate_state") fld = some (off, .int .u32) :=
  (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl h

/-- The "too far back" check: either `break` with `mode = BAD`, or fall through unchanged. -/
theorem vc_far_check {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s) (hoffK : sf.offset < 2 ^ 32)
    (hB : ∀ s', IbCore ctx strict rv { sf with mode := MODE_BAD } sv s' → s'.os = s.os → k.onBreak s')
    (hN : k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s ibFarA := by
  have hrl := hc.regs_len
  have hsl := hc.stack_len
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hws := ib_read_wsize hc
  have r3 := hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have r5 := hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hoffK
  unfold ibFarA ibFarCond ibStF
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine ib_read_state_u32 hc0 (ib_fl_st_u32 ctx "offset" 112 (by zlib_schema_field_tac)) r5 (by simp) rfl ?_
  rw [vcExprR_binary_mk]
  refine ib_read_state_u32 hc0 (ib_fl_st_u32 ctx "wsize" 72 (by zlib_schema_field_tac)) hws (by simp) rfl ?_
  rw [vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_binary_mk]
  refine ib_read_state_u32 hc0 (ib_fl_st_u32 ctx "whave" 76 (by zlib_schema_field_tac)) r3 (by simp) rfl ?_
  refine ib_read_state_u32 hc0 (ib_fl_st_u32 ctx "wsize" 72 (by zlib_schema_field_tac)) hws (by simp) rfl ?_
  erw [vcBinary_lt_u32_u32]
  refine ⟨trivial, ib_vcBranch_int ?_ ?_⟩
  · have hlu_l : (mkIbRegs ctx rv).lookup "left" =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.left), .int .u32) := rfl
    rw [vcExprR_var_mk, hlu_l, vcVarCont_some]
    refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
    try dsimp only
    erw [vcBinary_sub_u32_u32]
    refine ⟨fun h => Bool.noConfusion h, ?_⟩
    erw [vcBinary_gt_u32_u32]
    refine ⟨trivial, ib_vcBranch_int ?_ ?_⟩
    · rw [vcStmtGen_block_cons_mk]
      refine vcStmtList_bad_msg (by decide) hc0 (fun s' hc' hos hr hs => ?_)
      try dsimp only
      rw [exitBlock_same_len (s := s') (by rw [hr]) (by rw [hs])]
      exact hB s' hc' hos
    · exact hN
  · rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, Sem.ofIntCast]
    refine ib_vcBinary_int ⟨fun h => absurd h (by decide), ?_⟩
    refine ib_vcBinary_int ⟨trivial, ib_vcBranch_int ?_ ?_⟩
    · rw [vcStmtGen_block_cons_mk]
      refine vcStmtList_bad_msg (by decide) hc0 (fun s' hc' hos hr hs => ?_)
      try dsimp only
      rw [exitBlock_same_len (s := s') (by rw [hr]) (by rw [hs])]
      exact hB s' hc' hos
    · exact hN

end Zlib.Proof.Infback
