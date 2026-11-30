import Zlib.Proof.Inflate.Main.Dx.Dist
import Zlib.Proof.Infback.Modes.Len.Len14

/-!
# `Zlib.Proof.InflateMainDxDistSub` — the guard of DIST's second-level `if`

`dx_distSub_of_link`: `DxDistSubVC` from `DxDistLinkVC` (the taken block only: `last = here;
for (;;) { … } DROPBITS(last.bits); state->back += last.bits;` for a link entry). The guard
`(here.op & 0xf0) == 0` and the not-taken path (a final root entry) are proved here.
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl
open Zlib.Proof.Infback (infStatePtrTy CodeVal)

set_option maxRecDepth 200000

def dxLinkCond : CExpr :=
  .binary .eq (.paren (.binary .bitAnd (.member (.var "here") "op") (.lit 240 .i32 .none .hex))) (.lit 0)

def dxLinkBlk : CStmt :=
  match dxDistItem149 with
  | .ifStmt _ b _ => b
  | _ => .nop

theorem dx_item149 : dxDistItem149 = .ifStmt dxLinkCond dxLinkBlk none := rfl

/-- **Open** (narrowed): the taken block of the second-level `if` (a link root entry). -/
def DxDistLinkVC (ctx : IfCtx) (strict : Bool) : Prop :=
  ∃ Ab : AnnStmt, Ab.erase = dxLinkBlk ∧ (∀ lbl, AnnStmt.annHasLabel lbl Ab = false) ∧
  ∀ (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s : SymState) (k : ContPost) (cv : CodeVal)
    (R cnt : Nat) (tb : BlockId) (toff : Int64),
    IfHead ctx rv sf sv s → sf.mode.toNat = 16202 → sv.here = some cv → cv.bits.toNat ≤ rv.bits →
    sf.distcode = .ptr tb toff → sf.distbits.toNat = R →
    CodeTableValid ctx.prog.tags s.mem (.ptr tb toff) R cnt true →
    CodeSlotEntryValid true true cnt R cv.op.toNat cv.bits.toNat cv.val.toNat →
    cv.op.toNat &&& 240 = 0 →
    (∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s') →
    (∀ (rv2 : IfRegs) (B2 : BitVec 32) (sv2 : IfStkVals) (cv2 : CodeVal) (s2 : SymState),
      IfCore ctx rv2 { sf with back := B2 } sv2 s2 → sv2.here = some cv2 → cv2.bits.toNat ≤ rv2.bits →
      DxDistFinal cv2 → sf.back.toInt ≤ B2.toInt → B2.toInt + cv2.bits.toNat ≤ sf.back.toInt + 15 →
      rv2.ret = rv.ret → rv2.out = rv.out → rv2.left = rv.left → rv2.have_ ≤ rv.have_ →
      8 * rv2.have_ + rv2.bits ≤ 8 * rv.have_ + rv.bits →
      (∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.hereBid → b ≠ ctx.lastBid → s2.mem.blocks b = s.mem.blocks b) →
      DxFrT ctx s.mem s2.mem → s2.os = s.os → k.normal s2) →
    vcStmtGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) k s Ab

theorem dx_vc_link_if {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    {A : AnnStmt}
    (hc : IfCore ctx rv sf sv s) (hhere : sv.here = some cv)
    (hA : cv.op.toNat &&& 240 = 0 →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s A)
    (hB : cv.op.toNat &&& 240 ≠ 0 → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt dxLinkCond A none) := by
  obtain ⟨_, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨hr0, _, _⟩ := hcv cv hhere
  have hop : cv.op.toNat < 256 := cv.op.isLt
  have hc0 := hc
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_ifStmt_none_mk]
  unfold dxLinkCond
  rw [vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk]
  refine tl_read_here hc0 (tl_fl_code ctx).1 hr0 (fun _ hp => by cases hp) ?_
  try dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  refine Zlib.Proof.Infback.vcBinary_and_u8_lit (c := 240) _ (by decide) ?_
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  have hlt : cv.op.toNat &&& 240 < 2 ^ 31 := Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
  refine Zlib.Proof.Infback.vcBinary_eq_i32_lit _ hlt ?_
  by_cases h240 : cv.op.toNat &&& 240 = 0
  · simp only [h240, ↓reduceIte]
    unfold vcBranch vcTruthy
    exact ⟨fun _ => hA h240, fun h => (h (by decide)).elim⟩
  · simp only [h240, ↓reduceIte]
    unfold vcBranch vcTruthy
    exact ⟨fun h => (h rfl).elim, fun _ => hB h240⟩

theorem dx_lt16_and240 : ∀ x, x < 16 → x &&& 240 = 0 := by decide

/-- A root distance entry that is not a link is final. -/
theorem dx_root_final {cnt R : Nat} {cv : CodeVal}
    (h : CodeSlotEntryValid true true cnt R cv.op.toNat cv.bits.toNat cv.val.toNat)
    (h240 : cv.op.toNat &&& 240 ≠ 0) : DxDistFinal cv := by
  obtain ⟨_, _, _, hbody⟩ := h
  by_cases h16 : cv.op.toNat &&& 16 ≠ 0
  · rw [ite_eq_left h16] at hbody
    exact Or.inl ⟨h16, by simpa using hbody.1, hbody.2.2.1, by simpa using hbody.2.2.2⟩
  · rw [ite_eq_right h16] at hbody
    by_cases hl : cv.op.toNat &&& 64 = 0 ∧ cv.op.toNat ≠ 0
    · rw [ite_eq_left hl] at hbody
      obtain ⟨_, _, _, h2, _⟩ := hbody
      exact absurd (dx_lt16_and240 _ (by omega)) h240
    · rw [ite_eq_right hl] at hbody
      rcases hbody with ⟨_, h, _⟩ | h
      · cases h
      · exact Or.inr h

theorem dx_distSub_of_link {ctx : IfCtx} {strict : Bool} (hl : DxDistLinkVC ctx strict) :
    DxDistSubVC ctx strict := by
  obtain ⟨Ab, hAe, hAl, hAv⟩ := hl
  refine ⟨.ifStmt dxLinkCond Ab none, ?_, fun lbl => ?_, ?_⟩
  · show CStmt.ifStmt dxLinkCond Ab.erase none = _
    rw [hAe]; rfl
  · simp only [AnnStmt.annHasLabel, hAl, Bool.false_or]
  intro rv sf sv s k cv R cnt tb toff hh hm hhere hbits htbp hR hct hent hg hk
  refine dx_vc_link_if hh.core hhere (fun h240 => hAv rv sf sv s k cv R cnt tb toff hh hm hhere hbits htbp hR
    hct hent h240 hg hk) (fun h240 => ?_)
  have hR15 := hct.2.1
  have hbR := hent.2.2.1
  simp only [↓reduceIte] at hbR
  exact hk rv sf.back sv cv s hh.core hhere hbits (dx_root_final hent h240) (Int.le_refl _)
    (by omega) rfl rfl rfl (Nat.le_refl _) (Nat.le_refl _) (fun _ _ _ _ => rfl) (DxFrT.refl _ _) rfl

end Zlib.Proof.InflateMain.Dx
