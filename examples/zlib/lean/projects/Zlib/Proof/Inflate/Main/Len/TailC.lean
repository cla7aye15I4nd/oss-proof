import Zlib.Proof.Inflate.Main.Len.TailB
import Zlib.Proof.Inflate.Main.Dx.Dist

/-!
# `Zlib.Proof.InflateMainLenTailC` — LEN items 134..142: shapes, conditions, the second-level
interface `LnLenSubVC`

* `ln_cond_op_bit`: `here.op & k` as a condition; `ln_cond_op0`: `(int)(here.op) == 0`.
* `ln_vc_if_brk`: `if (c) { body } ` for a pure condition and a given then-branch.
* `LnLenFinal`: the final (non-pointer) length/literal entries.
* `LnLenSubVC` (open, mirrors `Dx.DxDistSubVC`): the second-level `if` of LEN.
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl Zlib.Proof.InflateMain.Dx
open Zlib.Proof.Infback (CodeVal)

set_option maxRecDepth 200000

theorem ln_cond_op_bit {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {cv : CodeVal} {k : Nat}
    (hk : k < 2 ^ 31)
    (hc : IfCore ctx rv sf sv s) (hhere : sv.here = some cv) :
    CondEval ctx contracts s (.binary .bitAnd (.member (.var "here") "op") (.lit k))
      (cv.op.toNat &&& k = 0) := by
  intro K hK
  obtain ⟨_, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨hr0, _, _⟩ := hcv cv hhere
  rw [vcExprR_binary_mk]
  refine tl_read_here hc (tl_fl_code ctx).1 hr0 (fun _ hp => by cases hp) ?_
  try dsimp only
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  refine Zlib.Proof.Infback.vcBinary_and_u8_lit _ k hk ?_
  refine hK _ _ _ _ _ (fun h0 => ?_)
  have hop : cv.op.toNat < 256 := cv.op.isLt
  have hlt : cv.op.toNat &&& k < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
  have h1 := congrArg BitVec.toNat h0
  exact (Nat.mod_eq_of_lt hlt).symm.trans h1

theorem ln_cast_u8_i32 {m : Mem} (bv : BitVec IntKind.u8.bits) {K : Val → CTy → Prop} :
    vcCast m (.int .i32) (.int .u8 bv) K = K (.int .i32 (BitVec.ofNat 32 bv.toNat)) (.int .i32) := by
  unfold vcCast vcPureCast?
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast,
    valIntNum, IntKind.signed]
  rw [BitVec.ofInt_natCast]; rfl

def lnOp0Cond : CExpr :=
  .binary .eq (.cast (.int .i32) (.paren (.member (.var "here") "op"))) (.lit 0)

theorem ln_cond_op0 {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {cv : CodeVal}
    (hc : IfCore ctx rv sf sv s) (hhere : sv.here = some cv) :
    CondEval ctx contracts s lnOp0Cond (cv.op.toNat ≠ 0) := by
  intro K hK
  obtain ⟨_, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨hr0, _, _⟩ := hcv cv hhere
  unfold lnOp0Cond
  rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_paren_mk]
  refine tl_read_here hc (tl_fl_code ctx).1 hr0 (fun _ hp => by cases hp) ?_
  try dsimp only
  erw [ln_cast_u8_i32]
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.vcBinary_eq_i32_i32]
  refine ⟨trivial, hK _ _ _ _ _ (fun h0 hz => ?_)⟩
  erw [hz] at h0
  revert h0
  decide

/-- `if (c) then none` for a pure condition `c` (`P` when it is false). -/
theorem ln_vc_if_brk {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {s : SymState} {k : ContPost} {c : CExpr} {P : Prop} {body : AnnStmt}
    (hev : CondEval ctx contracts s c P)
    (hthen : vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s body)
    (hnorm : P → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt c body none) := by
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcStmtGen_ifStmt_none_mk]
  refine hev _ (fun ik v t mv mh hP => ?_)
  unfold vcBranch vcTruthy
  exact ⟨fun _ => hthen, fun heq => hnorm (hP (Classical.not_not.mp heq))⟩

/-- A final LEN entry: a literal, a valid length code, end-of-block (`op & 32`) or invalid (`op & 64`). -/
def LnLenFinal (cv : CodeVal) : Prop :=
  cv.op.toNat = 0 ∨
  (cv.op.toNat &&& 16 ≠ 0 ∧ (cv.op.toNat &&& 15) ≤ 5 ∧ 3 ≤ cv.val.toNat ∧
    cv.val.toNat + ((1 <<< (cv.op.toNat &&& 15)) - 1) ≤ 258) ∨
  cv.op.toNat &&& 32 ≠ 0 ∨ cv.op.toNat &&& 64 ≠ 0

/-- Item 134 (raw). -/
def lnItem134 : CStmt := (ifSwitchList.drop 134).headD .nop

/-- **Open** (hand-off): the second-level `if` of LEN (mirrors `Dx.DxDistSubVC`). -/
def LnLenSubVC (ctx : IfCtx) (strict : Bool) : Prop :=
  ∃ A : AnnStmt, A.erase = lnItem134 ∧ (∀ lbl, AnnStmt.annHasLabel lbl A = false) ∧
  ∀ (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState) (k : ContPost) (cv : CodeVal)
    (R cnt : Nat) (tb : BlockId) (toff : Int64),
    IfHead ctx rv sf sv s → sf.mode.toNat = 16200 → sf.back = 0 → sv.here = some cv → cv.bits.toNat ≤ rv.bits →
    sf.lencode = .ptr tb toff → sf.lenbits.toNat = R →
    CodeTableValid ctx.prog.tags s.mem (.ptr tb toff) R cnt false →
    CodeSlotEntryValid true false cnt R cv.op.toNat cv.bits.toNat cv.val.toNat →
    (∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s') →
    (∀ (rv2 : IfRegs) (B2 : BitVec 32) (sv2 : IfStkVals) (cv2 : CodeVal) (s2 : SymState),
      IfCore ctx rv2 { sf with back := B2 } sv2 s2 → sv2.here = some cv2 → cv2.bits.toNat ≤ rv2.bits →
      1 ≤ cv2.bits.toNat →
      LnLenFinal cv2 → sf.back.toInt ≤ B2.toInt → B2.toInt + cv2.bits.toNat ≤ sf.back.toInt + 15 →
      rv2.ret = rv.ret → rv2.out = rv.out → rv2.left = rv.left → rv2.have_ ≤ rv.have_ →
      8 * rv2.have_ + rv2.bits ≤ 8 * rv.have_ + rv.bits →
      (∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.hereBid → b ≠ ctx.lastBid → s2.mem.blocks b = s.mem.blocks b) →
      DxFrT ctx s.mem s2.mem → s2.os = s.os → k.normal s2) →
    vcStmtGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) k s A

end Zlib.Proof.InflateMain.Len
