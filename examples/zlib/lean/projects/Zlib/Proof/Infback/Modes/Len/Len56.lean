import Zlib.Proof.Infback.Modes.Len.Len55

/-!
# `Zlib.Proof.InfbackModesLen56` — copy-loop body helpers: window block bounds, `copy = e;`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_win_blk {ctx : IbCtx} {strict : Bool} {rv : IbRegs} {sf : IbFields} {sv : IbStkVals}
    {s : SymState} (hc : IbCore ctx strict rv sf sv s) :
    ∃ wblk, s.mem.blocks ctx.ibw.winBid = some wblk ∧ 0 ≤ ctx.ibw.winOff.toInt ∧
      ctx.ibw.winOff.toInt + ((2 ^ ctx.ibw.wbits : Nat) : Int) ≤ wblk.size ∧ wblk.size < 2 ^ 63 := by
  rcases hc.ibw_inv.2.2.2.2.2.1 with ⟨_, _, wblk, hinj, hwb, _, hin⟩
  cases hinj
  obtain ⟨h0, h1⟩ := inBounds_iff.mp hin
  have hlt := wblk.sizeLt
  rw [ptrDiffLimit_val] at hlt
  refine ⟨wblk, hwb, h0, ?_, by omega⟩
  have : (ctx.ibw.winOff.toInt.toNat : Int) = ctx.ibw.winOff.toInt := Int.toNat_of_nonneg h0
  omega

/-- `copy` register read. -/
theorem ib_read_copy {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {c : Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IbCore ctx strict rv sf sv s) (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 c))
    (hK : K (.int .u32 (BitVec.ofNat 32 c)) (.int .u32) s [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] (.var "copy") K := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  subst hregs0
  have hlu_cp : (mkIbRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [vcExprR_var_mk, hlu_cp, vcVarCont_some, hcopy]
  exact ⟨by decide, by simp, Val.noConfusion, hK⟩

/-- `left` register read. -/
theorem ib_read_left {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IbCore ctx strict rv sf sv s)
    (hK : K (.int .u32 (BitVec.ofNat 32 rv.left)) (.int .u32) s [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] (.var "left") K := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  subst hregs0
  have hlu : (mkIbRegs ctx rv).lookup "left" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.left), .int .u32) := rfl
  rw [vcExprR_var_mk, hlu, vcVarCont_some]
  exact ⟨by decide, by simp, Val.noConfusion, hK⟩

/-- `copy = e;` for a `u32`-valued `e`. -/
theorem vc_copy_set {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {e : CExpr} {c : Nat}
    (hc : IbCore ctx strict rv sf sv s)
    (he : ∀ (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop),
      K (.int .u32 (BitVec.ofNat 32 c)) (.int .u32) s [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] e K)
    (hk : ∀ s', IbCore ctx strict { rv with copy := .int .u32 (BitVec.ofNat 32 c) } sf sv s' →
      s'.mem = s.mem → s'.os = s.os → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "copy") e)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_cp : (mkIbRegs ctx rv).lookup "copy" = some (rv.copy, .int .u32) := rfl
  rw [hlu_cp, vcDiscardAssignVarCont_some]
  refine he _ ?_
  refine ⟨by simp, rfl, ?_⟩
  rw [hlu_cp, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  erw [vcCast_u32_id]
  refine ⟨rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  have hset : (mkIbRegs ctx rv).set "copy" (.int .u32 (BitVec.ofNat 32 c)) (.int .u32) =
      mkIbRegs ctx { rv with copy := .int .u32 (BitVec.ofNat 32 c) } := rfl
  rw [hset]
  exact hk _ (hc.with_regs _ hc.ret_ty hc.len_ty hc.from_ty (Or.inl ⟨_, rfl⟩)
    hc.bits_le hc.hold_lt hc.have_lt hc.in_buf hc.win_ok) rfl rfl

/-- Facts about `from` / `copy` after the split. -/
def FromOK (ctx : IbCtx) (left off : Nat) (fo : Int64) (c' : Nat) : Prop :=
  (2 ^ ctx.ibw.wbits - off < left ∧
    fo.toInt = ctx.ibw.winOff.toInt + ((2 ^ ctx.ibw.wbits - left : Nat) : Int) +
      ((2 ^ ctx.ibw.wbits - off : Nat) : Int) ∧ c' = left - (2 ^ ctx.ibw.wbits - off)) ∨
  (left ≤ 2 ^ ctx.ibw.wbits - off ∧
    fo.toInt = ctx.ibw.winOff.toInt + ((2 ^ ctx.ibw.wbits - left : Nat) : Int) - (off : Int) ∧ c' = left)

def ibFromSplitA : AnnStmt :=
  .ifStmt (.binary .lt (.var "copy") (.var "left"))
    (.block [.expr (.assign .eq (.var "from") (.binary .add (.var "put") (.var "copy"))),
             .expr (.assign .eq (.var "copy") (.binary .sub (.var "left") (.var "copy")))])
    (some (.block [.expr (.assign .eq (.var "from") (.binary .sub (.var "put") (ibStF "offset"))),
                   .expr (.assign .eq (.var "copy") (.var "left"))]))

/-- `if (copy < left) { from = put + copy; copy = left - copy; } else { from = put - state->offset;
copy = left; }` -/
theorem vc_from_split {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv s)
    (hcopy : rv.copy = .int .u32 (BitVec.ofNat 32 (2 ^ ctx.ibw.wbits - sf.offset)))
    (hoffle : sf.offset ≤ 2 ^ ctx.ibw.wbits)
    (hk : ∀ s' fo c',
      IbCore ctx strict { rv with from_ := .ptr ctx.ibw.winBid fo, copy := .int .u32 (BitVec.ofNat 32 c') }
        sf sv s' → s'.mem = s.mem → s'.os = s.os →
      FromOK ctx rv.left sf.offset fo c' → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.outSpecs) ctx.baseEnv
      (.int .i32) k s ibFromSplitA := by
  have hrl := hc.regs_len
  have hsl := hc.stack_len
  have hc0 := hc
  obtain ⟨wblk, hwb, hw0, hwsz, hwlt⟩ := ib_win_blk hc
  have hput := hc.win_ok.2.2.1
  have hleft := hc.win_ok.2.1
  have hw15 : ctx.ibw.wbits ≤ 15 := hc.ibw_inv.2.2.2.2.1
  have hpw : 2 ^ ctx.ibw.wbits ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hw15
  have hpo : (Int64.ofInt (ctx.ibw.winOff.toInt + ((2 ^ ctx.ibw.wbits - rv.left : Nat) : Int))).toInt =
      ctx.ibw.winOff.toInt + ((2 ^ ctx.ibw.wbits - rv.left : Nat) : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have r5 := hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  unfold ibFromSplitA
  rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine ib_read_copy hc hcopy ?_
  refine ib_read_left hc ?_
  erw [vcBinary_lt_u32_u32]
  refine ⟨trivial, ib_branch_lt_u32 (by omega) (by omega) (fun hlt => ?_) (fun hnlt => ?_)⟩
  · have hB1 : 0 ≤ (Int64.ofInt (ctx.ibw.winOff.toInt + ((2 ^ ctx.ibw.wbits - rv.left : Nat) : Int))).toInt +
        ((2 ^ ctx.ibw.wbits - sf.offset : Nat) : Int) := by rw [hpo]; omega
    have hB2 : (Int64.ofInt (ctx.ibw.winOff.toInt + ((2 ^ ctx.ibw.wbits - rv.left : Nat) : Int))).toInt +
        ((2 ^ ctx.ibw.wbits - sf.offset : Nat) : Int) ≤ wblk.size := by rw [hpo]; omega
    have hev1 := ib_evalPtrAdd_u8 (tags := ctx.prog.tags) hwb hB1 hB2
    rw [vcStmtGen_block_cons_mk]
    obtain ⟨fo1, hfo1⟩ : ∃ fo1, fo1 = Int64.ofInt ((Int64.ofInt (ctx.ibw.winOff.toInt +
        ((2 ^ ctx.ibw.wbits - rv.left : Nat) : Int))).toInt + ((2 ^ ctx.ibw.wbits - sf.offset : Nat) : Int)) :=
      ⟨_, rfl⟩
    refine ib_seq1 (fun s' => IbCore ctx strict { rv with from_ := .ptr ctx.ibw.winBid fo1 } sf sv s' ∧
        s'.mem = m ∧ s'.os = os)
      (fun _ => rfl) (fun _ => rfl)
      (vc_from_put hc (Or.inl rfl) (c := 2 ^ ctx.ibw.wbits - sf.offset) (by omega)
        (fun K hK => ib_read_copy hc hcopy hK)
        (by rw [hput, hfo1]; exact hev1)
        (fun s' hc' hm' ho' => ⟨hc', hm', ho'⟩)) ?_
    rintro s1 ⟨hc1, hm1, ho1⟩
    rcases s1 with ⟨r1, st1, m1, os1⟩
    dsimp only at hm1 ho1
    subst hm1 ho1
    rw [vcStmtListGen_singleton_mk]
    refine vc_copy_set hc1 (c := rv.left - (2 ^ ctx.ibw.wbits - sf.offset)) (fun K hK => ?_)
      (fun s2 hc2 hm2 ho2 => ?_)
    · rw [vcExprR_binary_mk]
      refine ib_read_left hc1 ?_
      refine ib_read_copy hc1 hcopy ?_
      erw [vcBinary_sub_u32_u32]
      refine ⟨fun h => Bool.noConfusion h, ?_⟩
      erw [ib_bv_sub_ofNat (show 2 ^ ctx.ibw.wbits - sf.offset ≤ rv.left by omega)
        (show rv.left < 2 ^ 32 by omega)]
      exact hK
    · show k.normal (s2.exitBlock _ _)
      rw [exitBlock_same_len (hc2.regs_len.trans hrl.symm) (hc2.stack_len.trans hsl.symm)]
      exact hk s2 _ _ hc2 hm2 ho2 (Or.inl ⟨hlt, by rw [hfo1, int64_ofInt_toInt (by omega) (by omega), hpo], rfl⟩)
  · have hB1 : 0 ≤ (Int64.ofInt (ctx.ibw.winOff.toInt + ((2 ^ ctx.ibw.wbits - rv.left : Nat) : Int))).toInt +
        -(sf.offset : Int) := by rw [hpo]; omega
    have hB2 : (Int64.ofInt (ctx.ibw.winOff.toInt + ((2 ^ ctx.ibw.wbits - rv.left : Nat) : Int))).toInt +
        -(sf.offset : Int) ≤ wblk.size := by rw [hpo]; omega
    have hev2 := ib_evalPtrAdd_u8 (tags := ctx.prog.tags) hwb hB1 hB2
    rw [vcStmtGen_block_cons_mk]
    obtain ⟨fo2, hfo2⟩ : ∃ fo2, fo2 = Int64.ofInt ((Int64.ofInt (ctx.ibw.winOff.toInt +
        ((2 ^ ctx.ibw.wbits - rv.left : Nat) : Int))).toInt + -(sf.offset : Int)) := ⟨_, rfl⟩
    refine ib_seq1 (fun s' => IbCore ctx strict { rv with from_ := .ptr ctx.ibw.winBid fo2 } sf sv s' ∧
        s'.mem = m ∧ s'.os = os)
      (fun _ => rfl) (fun _ => rfl)
      (vc_from_put hc (Or.inr rfl) (c := sf.offset) (by omega)
        (fun K hK => ib_read_state_u32 hc0 (ib_fl_st_u32 ctx "offset" 112 (by zlib_schema_field_tac)) r5
          (by simp) rfl hK)
        (by rw [hput, hfo2]; exact hev2)
        (fun s' hc' hm' ho' => ⟨hc', hm', ho'⟩)) ?_
    rintro s1 ⟨hc1, hm1, ho1⟩
    rcases s1 with ⟨r1, st1, m1, os1⟩
    dsimp only at hm1 ho1
    subst hm1 ho1
    rw [vcStmtListGen_singleton_mk]
    refine vc_copy_set hc1 (c := rv.left) (fun K hK => ib_read_left hc1 hK) (fun s2 hc2 hm2 ho2 => ?_)
    show k.normal (s2.exitBlock _ _)
    rw [exitBlock_same_len (hc2.regs_len.trans hrl.symm) (hc2.stack_len.trans hsl.symm)]
    refine hk s2 _ _ hc2 hm2 ho2 (Or.inr ⟨by omega, ?_, rfl⟩)
    rw [hfo2, int64_ofInt_toInt (by omega) (by omega), hpo]
    omega

end Zlib.Proof.Infback
