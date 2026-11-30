import Zlib.Proof.Infback.Modes.Table.Table23

/-!
# `Zlib.Proof.InfbackModesTable24` — `TableDecodeBodyW` assembled from the repeat-arm
obligation `TableRepeatArmVC` (the `here.val >= 16` `else` branch)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_i32_ofInt_nat_num (n : Nat) (hn : n < 2 ^ 31) :
    valIntNum .i32 (BitVec.ofInt 32 (n : Int)) = (n : Int) := by
  show (BitVec.ofInt 32 (n : Int)).toInt = (n : Int)
  rw [BitVec.ofInt_natCast, BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem ib_vcBinary_cmp_u16_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {op : BinOp}
    (hop : op = .lt ∨ op = .eq) (bv1 : BitVec IntKind.u16.bits) (bv2 : BitVec IntKind.i32.bits)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m op (.int .u16 bv1) (.int .u16) (.int .i32 bv2) (.int .i32) K =
      (True ∧ K (.int .i32 (if Sem.cmpOrd op (bv1.toNat : Int) bv2.toInt then 1 else 0)) (.int .i32)) := by
  have e1 : valIntNum .i32 (BitVec.ofInt 32 (bv1.toNat : Int)) = (bv1.toNat : Int) :=
    ib_i32_ofInt_nat_num _ (Nat.lt_trans bv1.isLt (by decide))
  have e2 : valIntNum .i32 (BitVec.ofInt 32 (valIntNum .i32 bv2)) = bv2.toInt := by
    simp only [valIntNum, IntKind.signed, ↓reduceIte]
    exact congrArg BitVec.toInt (BitVec.ofInt_toInt (x := (bv2 : BitVec 32)))
  rcases hop with rfl | rfl <;>
  · change (True ∧ K (.int .i32 (if Sem.cmpOrd _ (valIntNum .i32 (BitVec.ofInt 32 (bv1.toNat : Int)))
      (valIntNum .i32 (BitVec.ofInt 32 (valIntNum .i32 bv2))) then 1 else 0)) (.int .i32)) = _
    rw [e1, e2]

/-- OPEN: the `else` branch of `if (here.val < 16)` (the 16 / 17 / 18 repeat arms, the shared
"invalid bit length repeat" check and the `while (copy--)` fill loop). -/
def TableRepeatArmVC (ctx : IbCtx) (strict : Bool) : Prop :=
  ∀ {M N1 N2 H0 : Nat} {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {cv : CodeVal},
    DecStB ctx strict 22 M N1 N2 rv sf sv s → sf.shave < N1 + N2 → N1 + N2 ≤ 316 → sf.shave = H0 →
    sv.here = some cv → cv.bits.toNat ≤ rv.bits → rv.bits < cv.bits.toNat + 8 → 16 ≤ cv.val.toNat →
    (∀ rv' sf' sv' s', DecSt ctx strict M N1 N2 rv' sf' sv' s' → H0 < sf'.shave → k.normal s') →
    (∀ s', DecExit ctx strict M N1 N2 s' → k.onBreak s') →
    (∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g) →
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k s (ibArmElse ctx strict M N1 N2 H0)

theorem DecExit.core {ctx : IbCtx} {strict : Bool} {M N1 N2 : Nat} {s : SymState}
    (h : DecExit ctx strict M N1 N2 s) : ∃ rv sf sv, IbCore ctx strict rv sf sv s := by
  obtain ⟨rv, sf, sv, h | h⟩ := h
  · exact ⟨rv, sf, sv, h.1.1⟩
  · exact ⟨rv, sf, sv, h.1⟩

theorem tableDecodeBodyW_of {ctx : IbCtx} {strict : Bool} (harm : TableRepeatArmVC ctx strict) :
    TableDecodeBodyW ctx strict := by
  intro W hm Q outer kpB K cur s env blks m M N1 N2 rv sf sv hk hr hst hlt hN hnorm hbrk hg
  rw [← ibDecodeBodyAnn_erase ctx strict M N1 N2 sf.shave]
  refine vcStmtGen_mode_sound hm ctx.inSpecs hk hr ?_
  have hc := hst.1
  have hrl := hc.regs_len
  have hsl := hc.stack_len
  rcases s with ⟨regs, stk, m0, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold ibDecodeBodyAnn
  rw [vcStmtGen_block_cons_mk]
  refine ib_seq1 (ForExit ctx strict M N1 N2 sf.shave) (fun _ => rfl) (fun _ => rfl)
    (vc_here_for hst hlt (fun s_g hgl => ?_) (fun s' h => h)) ?_
  · show kpB.onGoto "inf_leave" (s_g.exitBlock _ _)
    obtain ⟨_, _, _, _, _, hcg⟩ := id hgl
    rw [exitBlock_same_len (hcg.regs_len.trans hrl.symm) (hcg.stack_len.trans hsl.symm)]
    exact hg _ hgl
  rintro s1 ⟨rv1, sf1, sv1, cv, hst1, hlt1, hH1, hhere, hle, _, _, hb8⟩
  have hc1 := hst1.1
  obtain ⟨_, _, ⟨_, hcv⟩, _⟩ := hc1.stk_at
  obtain ⟨_, _, hr2⟩ := hcv cv hhere
  rcases s1 with ⟨regs1, stk1, m1, os1⟩
  have hregs1 : regs1 = mkIbRegs ctx rv1 := hc1.regs_eq
  have hstk1 : stk1 = ctx.stkEnv := hc1.stack_eq
  subst hregs1 hstk1
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine ib_read_here hc1 (ib_fl_code ctx).2.2 hr2 (fun _ hp => by cases hp) ?_
  try dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [ib_vcBinary_cmp_u16_i32 (op := .lt) (Or.inl rfl)]
  refine ⟨trivial, ?_⟩
  have h16e : (BitVec.ofInt IntKind.i32.bits 16).toInt = 16 := rfl
  erw [h16e]
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have h16 : cv.val.toNat < 16 := Classical.byContradiction fun hcon => by
      apply hne; split
      · rename_i h; simp only [Sem.cmpOrd, decide_eq_true_eq] at h
        have h' : ((cv.val.toNat : Nat) : Int) < 16 := h
        omega
      · rfl
    refine vc_arm_lt16 hst1 hlt1 hN hhere hle hb8 h16 (fun rv' sf' sv' s' hst' hgt => ?_)
    show kpB.normal (s'.exitBlock _ _)
    rw [exitBlock_same_len (hst'.1.regs_len.trans hrl.symm) (hst'.1.stack_len.trans hsl.symm)]
    exact hnorm _ _ _ _ hst' (by omega)
  · have h16 : 16 ≤ cv.val.toNat := Classical.byContradiction fun hcon => by
      revert heq; split
      · intro h; revert h; decide
      · rename_i h; simp only [Sem.cmpOrd, decide_eq_true_eq] at h
        have h' : ¬ ((cv.val.toNat : Nat) : Int) < 16 := h
        omega
    refine harm hst1 hlt1 hN hH1 hhere hle hb8 h16 (fun rv' sf' sv' s' hst' hgt => ?_)
      (fun s' hex => ?_) (fun s_g hgl => ?_)
    · show kpB.normal (s'.exitBlock _ _)
      rw [exitBlock_same_len (hst'.1.regs_len.trans hrl.symm) (hst'.1.stack_len.trans hsl.symm)]
      exact hnorm _ _ _ _ hst' hgt
    · show kpB.onBreak (s'.exitBlock _ _)
      obtain ⟨_, _, _, hce⟩ := hex.core
      rw [exitBlock_same_len (hce.regs_len.trans hrl.symm) (hce.stack_len.trans hsl.symm)]
      exact hbrk _ hex
    · show kpB.onGoto "inf_leave" (s_g.exitBlock _ _)
      obtain ⟨_, _, _, _, _, hcg⟩ := id hgl
      rw [exitBlock_same_len (hcg.regs_len.trans hrl.symm) (hcg.stack_len.trans hsl.symm)]
      exact hg _ hgl

/-- `TABLE` case with the repeat-arm obligation as the only open hypothesis
(`InflateTableFootprint` is discharged by `inflateTableFootprint_holds`). -/
theorem vc_table_case_final' {ctx : IbCtx} {strict : Bool}
    (harm : TableRepeatArmVC ctx strict)
    {W : (Val → Mem → OSState → Prop) → RunState → Prop}
    (hm : ModeW ctx.prog zlibPointerConfig (zlibExt ctx.userExt) strict W)
    {Q : Val → Mem → OSState → Prop} {outer : List FrameScope} {kp : ContPost} {k : Cont}
    {cur : FrameScope} {s : SymState} {env : Env} {blks : List BlockId} {m : Mem} {n : Nat}
    (hk : ContOKGen ctx.prog zlibPointerConfig W ctx.baseEnv Q (.int .i32) outer kp k)
    (hr : Refines ctx.prog.tags ctx.baseEnv cur outer s env blks m)
    (hinv : IbLoopInv ctx strict n s)
    (hmode : readNatField? ctx.prog.tags s.mem (.ptr ctx.ibw.stBid 0) "inflate_state" "mode" =
      some MODE_TABLE)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → kp.onGoto "inf_leave" s_g)
    (hbrk : ∀ s', (strict = true → ibMeas ctx s' < n) → IbLoopInv ctx strict (ibMeas ctx s') s' →
      kp.onBreak s')
    (hlen : ∀ rv' sf' sv' s' cur' env' blks' m',
      Refines ctx.prog.tags ctx.baseEnv cur' outer s' env' blks' m' →
      IbCore ctx strict rv' sf' sv' s' → sf'.mode = MODE_LEN → IbLenTables ctx s'.mem sf' →
      rv'.bits ≤ 7 → (strict = true → infbackProgMeas s'.os rv'.have_ rv'.bits + 14 < n) →
      W Q (.running (.stmt .nop) env' blks' m' s'.os (.stmts (ibSwitchList.drop 48) k))) :
    W Q (.running (.stmt .nop) env blks m s.os (.stmts (ibSwitchList.drop 18) k)) :=
  vc_table_case_final (inflateTableFootprint_holds ctx) (tableDecodeBodyW_of harm) hm hk hr hinv hmode hg hbrk hlen

end Zlib.Proof.Infback
