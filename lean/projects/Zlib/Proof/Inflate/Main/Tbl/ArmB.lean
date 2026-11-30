import Zlib.Proof.Inflate.Main.Tbl.ArmA

/-!
# `Zlib.Proof.InflateMainTblArmB` — CODELENS repeat chain `if (val == 16) … else if (val == 17) … else …`

`tl_rep_arms`: `TlRepArmsVC` for `tlRepChain arm16`, given `TlArm16VC` (open: the 16 arm with
`have == 0` → BAD and `len = lens[have - 1]`); the 17 / 18 arms are `tl_arm1718`.
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt)

set_option maxRecDepth 200000

def tlValEq (L : Nat) : CExpr := .binary .eq (.member (.var "here") "val") (.lit L)

def tlRepChain (ctx : IfCtx) (strict : Bool) (arm16 : AnnStmt) : AnnStmt :=
  .ifStmt (tlValEq 16) arm16
    (some (.ifStmt (tlValEq 17) (tlArm1718 ctx strict 3 3) (some (tlArm1718 ctx strict 7 11))))

def tlArm16Raw : CStmt :=
  match tlCdlChainRaw with
  | .ifStmt _ a _ => a
  | _ => .nop

theorem tl_erase_repChain (ctx : IfCtx) (strict : Bool) {arm16 : AnnStmt}
    (h16 : arm16.erase = tlArm16Raw) : (tlRepChain ctx strict arm16).erase = tlCdlChainRaw := by
  show CStmt.ifStmt _ arm16.erase _ = _
  rw [h16]; rfl

theorem tl_repChain_nolbl (ctx : IfCtx) (strict : Bool) {arm16 : AnnStmt}
    (hno : ∀ lbl, AnnStmt.annHasLabel lbl arm16 = false) :
    ∀ lbl, AnnStmt.annHasLabel lbl (tlRepChain ctx strict arm16) = false := by
  intro lbl
  show (AnnStmt.annHasLabel lbl arm16 || AnnStmt.annHasLabel lbl
    (.ifStmt (tlValEq 17) (tlArm1718 ctx strict 3 3) (some (tlArm1718 ctx strict 7 11)))) = false
  rw [hno]; rfl

/-- **Open** (hand-off): the 16 arm. -/
def TlArm16VC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (arm16 : AnnStmt) : Prop :=
  ∀ rv sf sv s rv1 sv1 s1 (cv : CodeVal) (k : ContPost), IfHead ctx rv sf sv s →
    sf.mode.toNat = 16198 → sf.shave.toNat < sf.nlen.toNat + sf.ndist.toNat →
    IfCore ctx rv1 sf sv1 s1 → sv1.here = some cv → NbAgree rv rv1 → rv1.have_ ≤ rv.have_ →
    (∀ b, b ≠ ctx.hereBid → s1.mem.blocks b = s.mem.blocks b) → cv.bits.toNat ≤ 15 →
    (∀ rv2 sv2 s2 (c L : Nat), IfHead ctx rv2 sf sv2 s2 → rv2.copy = .int .u32 (BitVec.ofNat 32 c) →
      rv2.len = .int .u32 (BitVec.ofNat 32 L) → L ≤ 15 → 3 ≤ c → c ≤ 138 →
      ifMeas ctx s2 ≤ ifMeas ctx s → k.normal s2) →
    (∀ rv' sf' sv' s', IfHead ctx rv' sf' sv' s' → sf'.mode.toNat = M_BAD → k.onBreak s') →
    (∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s') →
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s1 arm16

theorem tl_vc_here_val_eq {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    {A B : AnnStmt} {L : Nat} (hL : L < 2 ^ 15)
    (hc : IfCore ctx rv sf sv s) (hhere : sv.here = some cv)
    (hA : cv.val.toNat = L →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s A)
    (hB : cv.val.toNat ≠ L →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s B) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt (tlValEq L) A (some B)) := by
  obtain ⟨_, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨_, _, hr2⟩ := hcv cv hhere
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold tlValEq
  rw [vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine tl_read_here hc (tl_fl_code ctx).2.2 hr2 (fun _ hp => by cases hp) ?_
  try dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.ib_vcBinary_cmp_u16_i32 (op := .eq) (Or.inr rfl)]
  refine ⟨trivial, ?_⟩
  have hLe : (BitVec.ofInt IntKind.i32.bits (L : Int)).toInt = (L : Int) := by
    exact Zlib.Proof.Infback.ib_i32_ofInt_nat_num L (by omega)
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

theorem tl_rep_arms {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {arm16 : AnnStmt}
    (h16 : TlArm16VC ctx strict contracts arm16) :
    TlRepArmsVC ctx strict contracts (tlRepChain ctx strict arm16) := by
  intro rv sf sv s rv1 sv1 s1 cv k hh hmode hlt hc1 hhere hag hhv hblk _ _ hb15 _ hnorm hbrk hg
  unfold tlRepChain
  refine tl_vc_here_val_eq (by decide) hc1 hhere
    (fun _ => h16 rv sf sv s rv1 sv1 s1 cv k hh hmode hlt hc1 hhere hag hhv hblk hb15 hnorm hbrk hg)
    (fun _ => tl_vc_here_val_eq (by decide) hc1 hhere
      (fun _ => tl_arm1718 (Or.inl ⟨rfl, rfl⟩) hh hmode hc1 hhere hag hhv hblk hb15 hnorm hg)
      (fun _ => tl_arm1718 (Or.inr ⟨rfl, rfl⟩) hh hmode hc1 hhere hag hhv hblk hb15 hnorm hg))

end Zlib.Proof.InflateMain.Tbl
