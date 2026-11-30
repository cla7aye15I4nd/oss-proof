import Zlib.Proof.Infback.Modes.Len.Len56

/-!
# `Zlib.Proof.InfbackModesLen57` — copy-loop body: `if (copy > state->length) copy = state->length;`
and `state->length -= copy;`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `if (copy > state->length) copy = state->length;` -/
theorem vc_copy_min_len {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {c : Nat}
    (hc : IbCore ctx strict rv sf sv s) (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c))
    (hc32 : c < 2 ^ 32) (hL : sf.length < 2 ^ 32)
    (hk : ∀ s', IbCore ctx strict { rv with copy := .int .u32 (BitVec.ofNat 32 (min c sf.length)) } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt (.binary .gt (.var "copy") (ibStF "length"))
        (.expr (.assign .eq (.var "copy") (ibStF "length"))) none) := by
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  unfold ibStF
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine ib_read_copy hc hcopy ?_
  refine ib_read_length hc hL (by simp) rfl ?_
  erw [vcBinary_gt_u32_u32]
  refine ⟨trivial, ?_⟩
  have e1 : (BitVec.ofNat IntKind.u32.bits c).toNat = c := by
    change (BitVec.ofNat 32 c).toNat = c; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32]
  have e2 : (BitVec.ofNat IntKind.u32.bits sf.length).toNat = sf.length := by
    change (BitVec.ofNat 32 sf.length).toNat = sf.length; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
  erw [e1, e2]
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun hgt => ?_, fun hle => ?_⟩
  · have hlt : sf.length < c := by
      refine Classical.byContradiction fun hcon => ?_
      have hng : ¬ ((c : Int) > (sf.length : Int)) := by omega
      apply hgt; simp [Sem.cmpOrd, hng]
    have hmin : min c sf.length = sf.length := by omega
    refine vc_copy_set hc0 (c := sf.length) (fun K hK => ib_read_length hc0 hL (by simp) rfl hK)
      (fun s' hc' hm' ho' => hk s' (by rw [hmin]; exact hc') hm' ho')
  · have hle' : c ≤ sf.length := by
      refine Classical.byContradiction fun hcon => ?_
      have hg : ((c : Int) > (sf.length : Int)) := by omega
      apply hle; simp [Sem.cmpOrd, hg, IntKind.bits]
    have hmin : min c sf.length = c := by omega
    have hrv : ({ rv with copy := .int .u32 (BitVec.ofNat 32 (min c sf.length)) } : IbRegs) = rv := by
      rw [hmin, ← hcopy]
    exact hk _ (by rw [hrv]; exact hc0) rfl rfl

/-- `state->length -= copy;` -/
theorem vc_len_sub_copy {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {c : Nat}
    (hc : IbCore ctx strict rv sf sv s) (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c))
    (hcL : c ≤ sf.length) (hL : sf.length < 2 ^ 32)
    (hk : ∀ m3, MemMutRange s.mem m3 ctx.ibw.stBid 108 112 →
      IbCore ctx strict rv { sf with length := sf.length - c } sv { s with mem := m3 } →
      k.normal { s with mem := m3 }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .subEq (ibStF "length") (.var "copy"))) := by
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibStF
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [ib_fl_length ctx]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  refine ib_read_copy hc0 hcopy ?_
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?]
  have h108 : Int64.ofInt ((0 : Int64).toInt + (108 : Nat)) = Int64.ofNat 108 := rfl
  rw [h108]
  obtain ⟨stblk2, hstb2, _⟩ := hc.ibw_inv.1
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ?_⟩
  have hrd : Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat 108) (.int .u32) =
      some (.int .u32 (BitVec.ofNat 32 sf.length)) := hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hL
  rw [hrd]
  dsimp only
  erw [vcBinary_sub_u32_u32]
  refine ⟨fun h => Bool.noConfusion h, ?_⟩
  erw [ib_bv_sub_ofNat hcL hL]
  erw [vcCast_u32_id]
  have hL' : sf.length - c < 2 ^ 32 := by omega
  obtain ⟨m3, hwr, hc3, _, hmut3⟩ :=
    ib_write_state_u32 (sf' := { sf with length := sf.length - c })
    108 (sf.length - c) hc (by decide) (by decide) (by decide)
    (fun m' hmut hrd => IbStateAt.set_length hc.ibw_inv hc.state_at hmut hrd hL') rfl
  refine ⟨⟨_, rfl⟩, ?_⟩
  erw [hwr]
  exact hk m3 hmut3 hc3

end Zlib.Proof.Infback
