import Zlib.Proof.Inflate.Main.Tbl.Lt4

/-!
# `Zlib.Proof.InflateMainTblBody` — CODELENS decode body (one `while` iteration)

`tlCdlBody ctx strict elseArm = { for (;;) {root decode}; if (here.val < 16) {...} else elseArm }`.
`tl_cdl_body_vc`: `TlCdlBodyVC` for it, given `TlCdlRepVC` (open: the 16 / 17 / 18 repeat arms,
the "invalid bit length repeat" checks and the fill loop).  The table is `codes` (root `lenbits`) or
`lenfix` (root 9 ≥ `lenbits`), so gap G3 is handled here without an assumption.
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt)

set_option maxRecDepth 200000

def tlCdlLtCond : CExpr := .binary .lt (.member (.var "here") "val") (.lit 16)

def tlCdlBody (ctx : IfCtx) (strict : Bool) (elseArm : AnnStmt) : AnnStmt :=
  .block [tlRootLoop ctx strict "lencode" "lenbits", .ifStmt tlCdlLtCond tlArmLt16 (some elseArm)]

/-- The raw `else` branch of `if (here.val < 16)` in the decode body. -/
def tlCdlElseRaw : CStmt :=
  match tlCdlBodyRaw with
  | .block [_, .ifStmt _ _ (some e)] => e
  | _ => .nop

theorem tl_erase_cdlBody (ctx : IfCtx) (strict : Bool) {elseArm : AnnStmt}
    (he : elseArm.erase = tlCdlElseRaw) : (tlCdlBody ctx strict elseArm).erase = tlCdlBodyRaw := by
  show CStmt.block [_, .ifStmt _ _ (some elseArm.erase)] = _
  rw [he]; rfl

theorem tl_cdlBody_nolbl (ctx : IfCtx) (strict : Bool) {elseArm : AnnStmt}
    (hno : ∀ lbl, AnnStmt.annHasLabel lbl elseArm = false) :
    ∀ lbl, AnnStmt.annHasLabel lbl (tlCdlBody ctx strict elseArm) = false := by
  intro lbl
  show (AnnStmt.annHasLabel lbl (tlRootLoop ctx strict "lencode" "lenbits") ||
    ((AnnStmt.annHasLabel lbl tlArmLt16 || AnnStmt.annHasLabel lbl elseArm) || false)) = false
  rw [hno]; rfl

/-- **Open** (hand-off): the `else` branch (`here.val ≥ 16`). -/
def TlCdlRepVC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (elseArm : AnnStmt) : Prop :=
  ∀ rv sf sv s rv1 sv1 s1 (cv : CodeVal) (k : ContPost), IfHead ctx rv sf sv s →
    sf.mode.toNat = 16198 → sf.shave.toNat < sf.nlen.toNat + sf.ndist.toNat →
    IfCore ctx rv1 sf sv1 s1 → sv1.here = some cv → NbAgree rv rv1 → rv1.have_ ≤ rv.have_ →
    (∀ b, b ≠ ctx.hereBid → s1.mem.blocks b = s.mem.blocks b) → s1.os = s.os →
    cv.bits.toNat ≤ rv1.bits → cv.bits.toNat ≤ 15 → 16 ≤ cv.val.toNat →
    (∀ rv' sf' sv' s', TlCdlHead ctx rv' sf' sv' s' → sf.shave.toNat < sf'.shave.toNat →
      ifMeas ctx s' ≤ ifMeas ctx s → k.normal s') →
    (∀ rv' sf' sv' s', IfHead ctx rv' sf' sv' s' → sf'.mode.toNat = M_BAD → k.onBreak s') →
    (∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s') →
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s1 elseArm

/-- The decode table at CODELENS: `codes` or `lenfix`. -/
theorem tl_cdl_table {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16198) :
    ∃ tb toff R cnt, sf.lencode = .ptr tb toff ∧ sf.lenbits.toNat ≤ R ∧ tb ≠ ctx.hereBid ∧
      CodeTableValid ctx.prog.tags s.mem (.ptr tb toff) R cnt false := by
  have hc := hh.core
  have hne_mIn : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.hereBid := fun b hb he => by
    subst he; rw [ctx.hstk_abs.1] at hb; cases hb
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  obtain ⟨_, _, _, _, _, hlb7, ⟨cnt, hct, _⟩, _⟩ := tl_cdl_facts hh hmode
  have hlc := tl_readField_st hc.state_at (fld := "lencode") (get := fun sf => sf.lencode)
    (by zlib_schema_field_tac) (by simp [ifFieldTable])
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcodes, _⟩ := hh.inv
  obtain ⟨lc, dc, hlc', _, hcds⟩ := hcodes
  have hlce : lc = sf.lencode := by
    have := hlc'.symm.trans (show readField? ctx.prog.tags s.mem (.ptr ctx.iw.stBid 0) "inflate_state"
      "lencode" = some sf.lencode from hlc)
    exact Option.some.inj this
  subst hlce
  rcases hcds with ⟨hl, _⟩ | ⟨b_lf, blk_lf, _, _, hlu_lf, hm_lf, hk_lf, _, hl, _⟩
  · exact ⟨_, _, _, cnt, hl, Nat.le_refl _, hne_mIn _ (by rw [hstb0]; rfl), hct⟩
  · refine ⟨b_lf, 0, 9, 512, hl, by omega, fun he => ?_, codeTableValid_of_lenfix ctx.h hc.frame.libOk.2.2 hlu_lf⟩
    subst he
    obtain ⟨_, ⟨⟨hblk', hhb, _, _, _, hkind, _⟩, _⟩, _⟩ := hc.stk_at
    rw [hhb] at hm_lf; cases hm_lf; rw [hkind] at hk_lf; cases hk_lf

theorem tl_cdl_body_vc {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {elseArm : AnnStmt}
    (hno : ∀ lbl, AnnStmt.annHasLabel lbl elseArm = false)
    (hrep : TlCdlRepVC ctx strict contracts elseArm) :
    TlCdlBodyVC ctx strict contracts (tlCdlBody ctx strict elseArm) := by
  intro rv sf sv s k hhd hlt hnorm hbrk hg
  obtain ⟨hh, hmode⟩ := hhd
  have hc := hh.core
  have hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by rw [hmode]; decide
  obtain ⟨tb, toff, R, cnt, hlc, hR, htb, hct⟩ := tl_cdl_table hh hmode
  have hrd_lc : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid
      (Int64.ofInt ((0 : Int64).toInt + ((120 : Nat) : Int))) (.ptr codeConstTy) = some (.ptr tb toff) := by
    rw [← hlc]; exact hc.state_at (120, 8, .ptr codeConstTy, fun sf => sf.lencode) (by simp [ifFieldTable])
  have hrd_lb : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid
      (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 sf.lenbits.toNat)) := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hc.state_at (136, 4, .int .u32, fun sf => .int .u32 sf.lenbits) (by simp [ifFieldTable])
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold tlCdlBody
  rw [vcStmtGen_block_cons_mk]
  let J : SymState → Prop := fun s1 => ∃ (rv1 : IfRegs) (sv1 : IfStkVals) (cv : CodeVal), IfCore ctx rv1 sf sv1 s1 ∧
    sv1.here = some cv ∧ NbAgree rv rv1 ∧ rv1.have_ ≤ rv.have_ ∧
    (∀ b, b ≠ ctx.hereBid → s1.mem.blocks b = m.blocks b) ∧ s1.os = os ∧ cv.bits.toNat ≤ rv1.bits ∧ cv.bits.toNat ≤ 15
  rw [show [tlRootLoop ctx strict "lencode" "lenbits", AnnStmt.ifStmt tlCdlLtCond tlArmLt16 (some elseArm)] =
    [tlRootLoop ctx strict "lencode" "lenbits"] ++ [AnnStmt.ifStmt tlCdlLtCond tlArmLt16 (some elseArm)] from rfl]
  refine vcStmtListGen_append (J := J) (fun _ => rfl)
    (fun lbl => by
      show (AnnStmt.annHasLabel lbl tlArmLt16 || AnnStmt.annHasLabel lbl elseArm || false) = false
      rw [hno]; rfl) ?_ ?_
  · rw [vcStmtListGen_singleton_mk]
    refine tl_vc_root_loop hh hmr (tl_fl_ptr ctx "lencode" 120 codeConstTy (by zlib_schema_field_tac))
      hrd_lc (if_fl_u32 ctx "lenbits" 136 (by zlib_schema_field_tac)) hrd_lb hR htb hct
      (fun s' hp => ?_) (fun rv1 sv1 cv s1 hc1 hhere hag hhv hblk hos hbits hent =>
        ⟨rv1, sv1, cv, hc1, hhere, hag, hhv, hblk, hos, hbits, hent.2.1⟩)
    obtain ⟨rv', sf', sv', hc', _⟩ := id hp
    show k.onGoto "inf_leave" (s'.exitBlock _ _)
    rw [Zlib.Proof.Infback.exitBlock_same_len (by rw [hc'.regs_eq, mkIfRegs_length, mkIfRegs_length])
      (by rw [hc'.stack_eq])]
    exact hg _ hp
  · intro s1 ⟨rv1, sv1, cv, hc1, hhere, hag, hhv, hblk, hos, hbits, hb15⟩
    obtain ⟨_, ⟨_, hcv⟩, _⟩ := hc1.stk_at
    obtain ⟨_, _, hr2⟩ := hcv cv hhere
    rcases s1 with ⟨r1, st1, m1, os1⟩
    have hr1 : r1 = mkIfRegs ctx rv1 := hc1.regs_eq
    have hs1 : st1 = ctx.stkEnv := hc1.stack_eq
    subst hr1 hs1
    rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk]
    unfold tlCdlLtCond
    rw [vcExprR_binary_mk]
    refine tl_read_here hc1 (tl_fl_code ctx).2.2 hr2 (fun _ hp => by cases hp) ?_
    try dsimp only
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, Sem.ofIntCast]
    erw [Zlib.Proof.Infback.ib_vcBinary_cmp_u16_i32 (op := .lt) (Or.inl rfl)]
    refine ⟨trivial, ?_⟩
    have h16e : (BitVec.ofInt IntKind.i32.bits 16).toInt = 16 := rfl
    erw [h16e]
    unfold vcBranch vcTruthy
    try dsimp only
    have hexit : ∀ (s' : SymState) rv' sf' sv', IfCore ctx rv' sf' sv' s' →
        s'.exitBlock (mkIfRegs ctx rv).length ctx.stkEnv.length = s' := fun s' _ _ _ hc' =>
      Zlib.Proof.Infback.exitBlock_same_len (by rw [hc'.regs_eq, mkIfRegs_length, mkIfRegs_length])
        (by rw [hc'.stack_eq])
    refine ⟨fun hne => ?_, fun heq => ?_⟩
    · have h16 : cv.val.toNat < 16 := Classical.byContradiction fun hcon => by
        apply hne; split
        · rename_i h; simp only [Sem.cmpOrd, decide_eq_true_eq] at h
          have h' : ((cv.val.toNat : Nat) : Int) < 16 := h
          omega
        · rfl
      refine tl_vc_arm_lt16 hh hmode hlt hc1 hhere hag hhv hblk hos hbits h16
        (fun rv' sf' sv' s' hh' hgt hme => ?_)
      show k.normal (s'.exitBlock _ _)
      rw [hexit s' _ _ _ hh'.1.core]
      exact hnorm _ _ _ _ hh' hgt hme
    · have h16 : 16 ≤ cv.val.toNat := Classical.byContradiction fun hcon => by
        revert heq; split
        · intro h; revert h; decide
        · rename_i h; simp only [Sem.cmpOrd, decide_eq_true_eq] at h
          have h' : ¬ ((cv.val.toNat : Nat) : Int) < 16 := h
          omega
      refine hrep rv sf sv _ rv1 sv1 _ cv _ hh hmode hlt hc1 hhere hag hhv hblk hos hbits hb15 h16
        (fun rv' sf' sv' s' hh' hgt hme => ?_) (fun rv' sf' sv' s' hh' hbad => ?_) (fun s' hp => ?_)
      · show k.normal (s'.exitBlock _ _)
        rw [hexit s' _ _ _ hh'.1.core]
        exact hnorm _ _ _ _ hh' hgt hme
      · show k.onBreak (s'.exitBlock _ _)
        rw [hexit s' _ _ _ hh'.core]
        exact hbrk _ _ _ _ hh' hbad
      · show k.onGoto "inf_leave" (s'.exitBlock _ _)
        obtain ⟨_, _, _, hc', _⟩ := id hp
        rw [hexit s' _ _ _ hc']
        exact hg _ hp

end Zlib.Proof.InflateMain.Tbl
