import Zlib.Proof.Infback.Modes.Len.Len4

/-!
# `Zlib.Proof.InfbackModesLen5` — the literal arm `[54]` (`LenLitArmVC`) and `LenLitW`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_vcBinary_eq_u8_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 : BitVec IntKind.u8.bits) (bv2 : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .eq (.int .u8 bv1) (.int .u8) (.int .i32 bv2) (.int .i32) K =
      (True ∧ K (.int .i32 (if Sem.cmpOrd .eq (bv1.toNat : Int) bv2.toInt then 1 else 0)) (.int .i32)) := by
  have e1 : valIntNum .i32 (BitVec.ofInt 32 (bv1.toNat : Int)) = (bv1.toNat : Int) :=
    ib_i32_ofInt_nat_num _ (Nat.lt_trans bv1.isLt (by decide))
  have e2 : valIntNum .i32 (BitVec.ofInt 32 (valIntNum .i32 bv2)) = bv2.toInt := by
    simp only [valIntNum, IntKind.signed, ↓reduceIte]
    exact congrArg BitVec.toInt (BitVec.ofInt_toInt (x := (bv2 : BitVec 32)))
  change (True ∧ K (.int .i32 (if Sem.cmpOrd .eq (valIntNum .i32 (BitVec.ofInt 32 (bv1.toNat : Int)))
      (valIntNum .i32 (BitVec.ofInt 32 (valIntNum .i32 bv2))) then 1 else 0)) (.int .i32)) = _
  rw [e1, e2]

/-- `if (here.op == 0) A` -/
theorem vc_here_op_eq0 {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    {A : AnnStmt}
    (hc : IbCore ctx strict rv sf sv s) (hhere : sv.here = some cv)
    (hA : cv.op.toNat = 0 →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s A)
    (hB : cv.op.toNat ≠ 0 → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt (.binary .eq (.member (.var "here") "op") (.lit 0)) A none) := by
  obtain ⟨_, _, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨hr0, _, _⟩ := hcv cv hhere
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine ib_read_here hc (ib_fl_code ctx).1 hr0 (fun _ hp => by cases hp) ?_
  try dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [ib_vcBinary_eq_u8_i32]
  refine ⟨trivial, ?_⟩
  have h0e : (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := rfl
  erw [h0e]
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun hne => hA ?_, fun heq => hB ?_⟩
  · refine Classical.byContradiction fun hcon => hne ?_
    split
    · rename_i h; simp only [Sem.cmpOrd, decide_eq_true_eq, beq_iff_eq] at h
      have h' : ((cv.op.toNat : Nat) : Int) = 0 := h
      omega
    · rfl
  · intro hcon
    revert heq; split
    · intro h; exact (h (by decide)).elim
    · rename_i h; simp only [Sem.cmpOrd, decide_eq_true_eq, beq_iff_eq] at h
      have h' : ¬ ((cv.op.toNat : Nat) : Int) = 0 := h
      omega

theorem Readable.mono_len {m : Mem} {p : Val} {len len' : Nat} (h : Readable m p len) (hle : len' ≤ len) :
    Readable m p len' := by
  obtain ⟨b, off, blk, hp, hb, hin, hby⟩ := h
  exact ⟨b, off, blk, hp, hb, inBounds_mono hin hle, fun i hi => hby i (by omega)⟩

theorem IbLenTables.of_nonwin {ctx : IbCtx} {m1 m2 : Mem} {sf : IbFields} (h : IbLenTables ctx m1 sf)
    (heq : ∀ b, b ≠ ctx.ibw.winBid → m2.blocks b = m1.blocks b) : IbLenTables ctx m2 sf := by
  obtain ⟨a1, a2, a3, a4, ⟨lc, hlc, hld, hll, hlp⟩, ⟨dc, hdc, hdd, hdl, hdp⟩⟩ := h
  refine ⟨a1, a2, a3, a4, ⟨lc, hlc, hld, hll, ?_⟩, ⟨dc, hdc, hdd, hdl, ?_⟩⟩
  · rcases hll with ⟨i, hp, _⟩ | ⟨b, _, hp, _⟩
    · exact PrefixCodeTable.congr_block (by rw [hp]; rfl) (heq _ (hld _ (by rw [hp]; rfl))) hlp
    · exact PrefixCodeTable.congr_block (by rw [hp]; rfl) (heq _ (hld _ (by rw [hp]; rfl))) hlp
  · rcases hdl with ⟨i, hp, _⟩ | ⟨b, _, hp, _⟩
    · exact PrefixCodeTable.congr_block (by rw [hp]; rfl) (heq _ (hdd _ (by rw [hp]; rfl))) hdp
    · exact PrefixCodeTable.congr_block (by rw [hp]; rfl) (heq _ (hdd _ (by rw [hp]; rfl))) hdp

end Zlib.Proof.Infback
