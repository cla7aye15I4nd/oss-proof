import Zlib.Proof.Infback.Modes.Table.Table24

/-!
# `Zlib.Proof.InfbackModesTable25` — the repeat `else` branch from per-arm obligations
(`here.val == 16` / `== 17` dispatch)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- State after one repeat arm (`len`, `copy` set, `have` unchanged). -/
def RepPost (ctx : IbCtx) (strict : Bool) (M N1 N2 H0 : Nat) (s : SymState) : Prop :=
  ∃ rv sf sv c L, DecSt ctx strict M N1 N2 rv sf sv s ∧ sf.shave = H0 ∧ sf.shave < N1 + N2 ∧
    rv.copy = .int .u32 (BitVec.ofNat 32 c) ∧ 1 ≤ c ∧ c ≤ 138 ∧
    rv.len = .int .u32 (BitVec.ofNat 32 L) ∧ L ≤ 15

/-- Obligation for one repeat arm `arm`, entered when `P here.val`. -/
def RepArmVC (ctx : IbCtx) (strict : Bool) (arm : AnnStmt) (P : Nat → Prop) : Prop :=
  ∀ {M N1 N2 H0 : Nat} {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {cv : CodeVal},
    DecStB ctx strict 22 M N1 N2 rv sf sv s → sf.shave < N1 + N2 → N1 + N2 ≤ 316 → sf.shave = H0 →
    sv.here = some cv → cv.bits.toNat ≤ rv.bits → rv.bits < cv.bits.toNat + 8 → P cv.val.toNat →
    (∀ s', RepPost ctx strict M N1 N2 H0 s' → k.normal s') →
    (∀ s', DecExit ctx strict M N1 N2 s' → k.onBreak s') →
    (∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g) →
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k s arm

/-- Obligation for the shared tail: the overflow check and the `while (copy--)` fill. -/
def RepTailVC (ctx : IbCtx) (strict : Bool) : Prop :=
  ∀ {M N1 N2 H0 : Nat} {s : SymState} {k : ContPost},
    RepPost ctx strict M N1 N2 H0 s → N1 + N2 ≤ 316 →
    (∀ rv' sf' sv' s', DecSt ctx strict M N1 N2 rv' sf' sv' s' → H0 < sf'.shave → k.normal s') →
    (∀ s', DecExit ctx strict M N1 N2 s' → k.onBreak s') →
    (∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g) →
    vcStmtListGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs) ctx.baseEnv
      (.int .i32) k s [ibRepTail, ibFillLoop ctx strict M N1 N2 H0]

/-- `if (here.val == L) A else B` dispatch. -/
theorem vc_here_val_eq {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    {A B : AnnStmt} {L : Nat} (hL : L < 2 ^ 15)
    (hc : IbCore ctx strict rv sf sv s) (hhere : sv.here = some cv)
    (hA : cv.val.toNat = L →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s A)
    (hB : cv.val.toNat ≠ L →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s B) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt (.binary .eq (.member (.var "here") "val") (.lit L)) A (some B)) := by
  obtain ⟨_, _, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨_, _, hr2⟩ := hcv cv hhere
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine ib_read_here hc (ib_fl_code ctx).2.2 hr2 (fun _ hp => by cases hp) ?_
  try dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [ib_vcBinary_cmp_u16_i32 (op := .eq) (Or.inr rfl)]
  refine ⟨trivial, ?_⟩
  have hLe : (BitVec.ofInt IntKind.i32.bits (L : Int)).toInt = (L : Int) := by
    exact ib_i32_ofInt_nat_num L (by omega)
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun hne => hA ?_, fun heq => hB ?_⟩
  · refine Classical.byContradiction fun hcon => hne ?_
    split
    · rename_i h; simp only [Sem.cmpOrd, decide_eq_true_eq, beq_iff_eq] at h
      erw [hLe] at h
      have h' : ((cv.val.toNat : Nat) : Int) = (L : Int) := h
      omega
    · rfl
  · intro hcon
    revert heq; split
    · intro h; revert h; decide
    · rename_i h; simp only [Sem.cmpOrd, decide_eq_true_eq, beq_iff_eq] at h
      erw [hLe] at h
      have h' : ¬ ((cv.val.toNat : Nat) : Int) = (L : Int) := h
      omega

theorem tableRepeatArmVC_of {ctx : IbCtx} {strict : Bool}
    (h16 : RepArmVC ctx strict (ibArm16 ctx strict) (· = 16))
    (h17 : RepArmVC ctx strict (ibArm1718 ctx strict 3 3) (· = 17))
    (h18 : RepArmVC ctx strict (ibArm1718 ctx strict 7 11) (18 ≤ ·))
    (htail : RepTailVC ctx strict) :
    TableRepeatArmVC ctx strict := by
  intro M N1 N2 H0 rv sf sv s k cv hst hlt hN hH hhere hle hb8 hge hnorm hbrk hg
  have hc := hst.1
  have hrl := hc.regs_len
  have hsl := hc.stack_len
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hB : ∀ s', DecExit ctx strict M N1 N2 s' →
      k.onBreak (s'.exitBlock (mkIbRegs ctx rv).length ctx.stkEnv.length) := fun s' hex => by
    obtain ⟨_, _, _, hce⟩ := hex.core
    rw [exitBlock_same_len (hce.regs_len.trans hrl.symm) (hce.stack_len.trans hsl.symm)]
    exact hbrk _ hex
  have hG : ∀ s_g, GotoLeavePost ctx strict s_g →
      k.onGoto "inf_leave" (s_g.exitBlock (mkIbRegs ctx rv).length ctx.stkEnv.length) := fun s_g hgl => by
    obtain ⟨_, _, _, _, _, hcg⟩ := id hgl
    rw [exitBlock_same_len (hcg.regs_len.trans hrl.symm) (hcg.stack_len.trans hsl.symm)]
    exact hg _ hgl
  have hN' : ∀ rv' sf' sv' s', DecSt ctx strict M N1 N2 rv' sf' sv' s' → H0 < sf'.shave →
      k.normal (s'.exitBlock (mkIbRegs ctx rv).length ctx.stkEnv.length) := fun rv' sf' sv' s' hst' hgt => by
    rw [exitBlock_same_len (hst'.1.regs_len.trans hrl.symm) (hst'.1.stack_len.trans hsl.symm)]
    exact hnorm _ _ _ _ hst' hgt
  unfold ibArmElse
  rw [vcStmtGen_block_cons_mk]
  refine ib_seq1 (RepPost ctx strict M N1 N2 H0) (fun _ => rfl) (fun _ => rfl) ?_
    (fun s1 hrep => htail hrep hN hN' hB hG)
  refine vc_here_val_eq (L := 16) (by decide) hc hhere
    (fun he => h16 hst hlt hN hH hhere hle hb8 he (fun _ h => h) hB hG) (fun hne16 => ?_)
  refine vc_here_val_eq (L := 17) (by decide) hc hhere
    (fun he => h17 hst hlt hN hH hhere hle hb8 he (fun _ h => h) hB hG) (fun hne17 => ?_)
  exact h18 hst hlt hN hH hhere hle hb8 (by omega) (fun _ h => h) hB hG

end Zlib.Proof.Infback
