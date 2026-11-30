import Zlib.Proof.Inflate.Main.Tbl.Rep4

/-!
# `Zlib.Proof.InflateMainLenA` — the LEN case (items 131..142), skeleton; `LnLenextStep`

## Interface with the LENEXT arm (header agent, `DxLenextStep`)

`LnLenextStep ctx strict contracts n kp rest` : from the shared head `IfHead` in mode LENEXT
(`sf.mode.toNat = 16201`) with `ifMeas ≤ n` (strict), the list `rest` (erasing to
`ifSwitchList.drop 143`, i.e. `case LENEXT:` onwards) is a loop step for `kp`.

## This file
`ln_len_body`: `if (have >= 6 && left >= 258 && bits < 8) fast; tail` from the head in mode LEN,
given `LnLenFastVC` (open: `RESTORE(); inflate_fast(strm, out); LOAD(); if (state->mode == TYPE)
state->back = -1; break;`, with gap G8 on the callee) and `LnLenTailVC` (open: items 132..142,
`state->back = 0;`, the root / second-level decode loops (`tl_vc_root_loop` covers the first), the
literal / end-of-block / invalid arms, `extra`, `mode = LENEXT`, falling into `LnLenextStep`).
`lna_len` is the LEN arm; `ln_len_step` provides `LnLenStep` for LEN_ / CODELENS.
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl

set_option maxRecDepth 200000

/-- **The LENEXT continuation** (to be matched by `DxLenextStep`). -/
def LnLenextStep (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (n : Nat) (kp : ContPost)
    (rest : List AnnStmt) : Prop :=
  ∀ rv sf sv s, IfHead ctx rv sf sv s → sf.mode.toNat = 16201 → (strict = true → ifMeas ctx s ≤ n) →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s rest

def lnFastCond : CExpr :=
  .logAnd (.logAnd (.binary .ge (.var "have") (.lit 6)) (.binary .ge (.var "left") (.lit 258)))
    (.binary .lt (.var "bits") (.lit 8))

/-- Raw then-branch of item 131. -/
def lnFastBodyRaw : CStmt :=
  match (ifSwitchList.drop 131).head? with
  | some (.ifStmt _ b none) => b
  | _ => .nop

theorem ln_item131 : (ifSwitchList.drop 131).take 1 = [.ifStmt lnFastCond lnFastBodyRaw none] := rfl

/-- **Open** (hand-off): the `inflate_fast` path body. -/
def LnLenFastVC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (fast : AnnStmt) : Prop :=
  ∀ rv sf sv s (n : Nat) (k : ContPost), IfHead ctx rv sf sv s → sf.mode.toNat = 16200 →
    (strict = true → ifMeas ctx s ≤ n) → 6 ≤ rv.have_ → 258 ≤ rv.left → rv.bits < 8 →
    (∀ rv' sf' sv' s', IfHead ctx rv' sf' sv' s' → (strict = true → ifMeas ctx s' < n) → k.onBreak s') →
    (∀ s', IfLeavePostG ctx s' → k.onGoto "inf_leave" s') →
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s fast

/-- **Open** (hand-off): items 132..142 (`tail0`), followed by the LENEXT continuation `rest`. -/
def LnLenTailVC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (tail0 : List AnnStmt) : Prop :=
  ∀ rv sf sv s (n : Nat) (kp : ContPost) (rest : List AnnStmt), IfStepK ctx strict n kp →
    LnLenextStep ctx strict contracts n kp rest →
    (∀ lbl, AnnStmt.annHasLabelList lbl (tail0 ++ rest) = false) → IfHead ctx rv sf sv s →
    sf.mode.toNat = 16200 → (strict = true → ifMeas ctx s ≤ n) →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s (tail0 ++ rest)

theorem ln_lt_reg {x c : Nat} {A B : Prop}
    (hA : x < c → A) (hB : c ≤ x → B) :
    ((if Sem.cmpOrd .lt (x : Int) (c : Int) = true then (1 : BitVec 32) else 0) ≠ 0 → A) ∧
    (¬ (if Sem.cmpOrd .lt (x : Int) (c : Int) = true then (1 : BitVec 32) else 0) ≠ 0 → B) := by
  refine ⟨fun hne => hA (Classical.byContradiction fun hcon => hne ?_), fun heq => hB ?_⟩
  · split
    · rename_i h; simp only [Sem.cmpOrd, decide_eq_true_eq] at h; omega
    · rfl
  · refine Classical.byContradiction fun hcon => heq ?_
    split
    · decide
    · rename_i h; simp only [Sem.cmpOrd, decide_eq_true_eq] at h; omega

/-- `if (have >= 6 && left >= 258 && bits < 8) body` -/
theorem ln_vc_fast_if {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {body : AnnStmt}
    (hc : IfCore ctx rv sf sv s)
    (hT : 6 ≤ rv.have_ → 258 ≤ rv.left → rv.bits < 8 →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s body)
    (hF : k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt lnFastCond body none) := by
  have hhv := hc.have_lt
  have hl32 := hc.left_lt
  have hb39 := hc.bits_le
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_ifStmt_none_mk]
  unfold lnFastCond
  rw [vcExprR_logAnd_mk, vcExprR_logAnd_mk, vcExprR_binary_mk, vcExprR_var_mk]
  have hlu_h : (mkIfRegs ctx rv).lookup "have" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.have_), .int .u32) := rfl
  have hlu_l : (mkIfRegs ctx rv).lookup "left" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.left), .int .u32) := rfl
  have hlu_b : (mkIfRegs ctx rv).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_h, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  erw [Zlib.Proof.Infback.vcBinary_ge_u32_i32]
  refine ⟨trivial, ?_⟩
  have e1 : (BitVec.ofNat IntKind.u32.bits rv.have_).toNat = rv.have_ := by
    change (BitVec.ofNat 32 rv.have_).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhv]
  have e2 : (BitVec.ofNat IntKind.u32.bits rv.left).toNat = rv.left := by
    change (BitVec.ofNat 32 rv.left).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl32]
  have e3 : (BitVec.ofNat IntKind.u32.bits rv.bits).toNat = rv.bits := by
    change (BitVec.ofNat 32 rv.bits).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h6 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 6).toInt).toNat = 6 := rfl
  have h258 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 258).toInt).toNat = 258 := rfl
  have h8 : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 8).toInt).toNat = 8 := rfl
  erw [e1, h6]
  unfold vcBranch vcTruthy
  try dsimp only
  refine Zlib.Proof.Infback.ib_ge_reg (c := 6) hhv (fun hh6 => ?_) (fun hlt => ?_)
  · rw [vcExprR_binary_mk, vcExprR_var_mk, hlu_l, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, Sem.ofIntCast]
    erw [Zlib.Proof.Infback.vcBinary_ge_u32_i32]
    refine ⟨trivial, ?_⟩
    erw [e2, h258]
    try dsimp only
    refine Zlib.Proof.Infback.ib_ge_reg (c := 258) hl32 (fun hl258 => ⟨fun _ => ?_, fun h => (h (by decide)).elim⟩)
      (fun _ => ⟨fun h => (h rfl).elim, fun _ => ⟨fun h => (h rfl).elim, fun _ => hF⟩⟩)
    rw [vcExprR_binary_mk, vcExprR_var_mk, hlu_b, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, Sem.ofIntCast]
    erw [Zlib.Proof.Infback.vcBinary_lt_u32_i32]
    refine ⟨trivial, ?_⟩
    erw [e3, h8]
    try dsimp only
    refine ln_lt_reg (c := 8) (fun hb8 => ⟨fun _ => hT hh6 hl258 hb8, fun h => (h (by decide)).elim⟩)
      (fun _ => ⟨fun h => (h rfl).elim, fun _ => hF⟩)
  · exact ⟨fun h => (h rfl).elim, fun _ => ⟨fun h => (h rfl).elim, fun _ => hF⟩⟩

def lnLenAnn (fast : AnnStmt) (tail0 rest : List AnnStmt) : List AnnStmt :=
  .ifStmt lnFastCond fast none :: (tail0 ++ rest)

theorem ln_len_body {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {kp : ContPost} {fast : AnnStmt} {tail0 rest : List AnnStmt}
    (hK : IfStepK ctx strict n kp)
    (hfast : LnLenFastVC ctx strict contracts fast) (hnoF : ∀ lbl, AnnStmt.annHasLabel lbl fast = false)
    (htail : LnLenTailVC ctx strict contracts tail0)
    (hnoT : ∀ lbl, AnnStmt.annHasLabelList lbl (tail0 ++ rest) = false)
    (hlx : LnLenextStep ctx strict contracts n kp rest)
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16200)
    (hn : strict = true → ifMeas ctx s ≤ n) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s
      (lnLenAnn fast tail0 rest) := by
  unfold lnLenAnn
  rw [show (AnnStmt.ifStmt lnFastCond fast none :: (tail0 ++ rest)) =
    [AnnStmt.ifStmt lnFastCond fast none] ++ (tail0 ++ rest) from rfl]
  refine vcStmtListGen_append (J := fun s' => s' = s)
    (fun lbl => by
      show ((AnnStmt.annHasLabel lbl fast || false) || false) = false
      rw [hnoF]; rfl) hnoT ?_ (fun s' hs' => by subst hs'; exact htail rv sf sv _ n kp rest hK hlx hnoT hh hmode hn)
  rcases s with ⟨regs, stk, m, os⟩
  rw [vcStmtListGen_singleton_mk]
  refine ln_vc_fast_if hh.core (fun h6 h258 hb8 => hfast rv sf sv _ n _ hh hmode hn h6 h258 hb8
    (fun rv' sf' sv' s' hh' hme => hK.1 s' rv' sf' sv' hh' hme) (fun s' hp => hK.2 s' hp)) rfl

/-- `case LEN:` followed by LEN (the continuation `LnLenStep` of LEN_ / CODELENS). -/
def lnLenRest (fast : AnnStmt) (tail0 rest : List AnnStmt) : List AnnStmt :=
  .caseStmt 16200 .nop :: lnLenAnn fast tail0 rest

theorem ln_len_step {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {kp : ContPost} {fast : AnnStmt} {tail0 rest : List AnnStmt}
    (hK : IfStepK ctx strict n kp)
    (hfast : LnLenFastVC ctx strict contracts fast) (hnoF : ∀ lbl, AnnStmt.annHasLabel lbl fast = false)
    (htail : LnLenTailVC ctx strict contracts tail0)
    (hnoT : ∀ lbl, AnnStmt.annHasLabelList lbl (tail0 ++ rest) = false)
    (hlx : LnLenextStep ctx strict contracts n kp rest) :
    LnLenStep ctx strict contracts n kp (lnLenRest fast tail0 rest) := by
  intro rv sf sv s hh hm hn
  rcases s with ⟨regs, stk, m, os⟩
  unfold lnLenRest lnLenAnn
  rw [vcStmtListGen_cons_mk, vcStmtGen_caseStmt_mk, vcStmtGen_nop_mk]
  try dsimp only
  have h := ln_len_body hK hfast hnoF htail hnoT hlx hh hm hn
  unfold lnLenAnn at h
  exact h

theorem ln_erase_lenAnn {fast : AnnStmt} {tail0 rest : List AnnStmt}
    (hf : fast.erase = lnFastBodyRaw) (ht : AnnStmt.eraseList tail0 = (ifSwitchList.drop 132).take 11)
    (hr : AnnStmt.eraseList rest = ifSwitchList.drop 143) :
    AnnStmt.eraseList (lnLenAnn fast tail0 rest) = ifSwitchList.drop 131 := by
  unfold lnLenAnn
  rw [AnnStmt.eraseList_cons, tl_eraseList_append, ht, hr]
  have h1 : AnnStmt.erase (.ifStmt lnFastCond fast none) = .ifStmt lnFastCond lnFastBodyRaw none := by
    show CStmt.ifStmt _ fast.erase none = _; rw [hf]
  rw [h1]
  have h2 : ifSwitchList.drop 131 = .ifStmt lnFastCond lnFastBodyRaw none :: ifSwitchList.drop 132 := rfl
  have h3 : ifSwitchList.drop 143 = (ifSwitchList.drop 132).drop 11 := by rw [List.drop_drop]
  rw [h2, h3, List.take_append_drop]

theorem ln_erase_lenRest {fast : AnnStmt} {tail0 rest : List AnnStmt}
    (hf : fast.erase = lnFastBodyRaw) (ht : AnnStmt.eraseList tail0 = (ifSwitchList.drop 132).take 11)
    (hr : AnnStmt.eraseList rest = ifSwitchList.drop 143) :
    AnnStmt.eraseList (lnLenRest fast tail0 rest) = ifSwitchList.drop 130 := by
  unfold lnLenRest
  rw [AnnStmt.eraseList_cons, ln_erase_lenAnn hf ht hr]
  rfl

/-- The LEN arm (entry at `case LEN:`, switch item 130). -/
theorem lna_len {ctx : IfCtx} {strict : Bool} {fast : AnnStmt} {tail0 rest : List AnnStmt}
    (hf : fast.erase = lnFastBodyRaw) (ht : AnnStmt.eraseList tail0 = (ifSwitchList.drop 132).take 11)
    (hr : AnnStmt.eraseList rest = ifSwitchList.drop 143)
    (hfast : LnLenFastVC ctx strict (ctx.contracts strict) fast)
    (hnoF : ∀ lbl, AnnStmt.annHasLabel lbl fast = false)
    (htail : LnLenTailVC ctx strict (ctx.contracts strict) tail0)
    (hnoT : ∀ lbl, AnnStmt.annHasLabelList lbl (tail0 ++ rest) = false)
    (hlx : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      LnLenextStep ctx strict (ctx.contracts strict) n kp rest) :
    IfArmOK ctx strict (ifSwitchList.drop 131) 16200 :=
  IfArmOK.of_list (lnLenAnn fast tail0 rest) (ln_erase_lenAnn hf ht hr)
    (fun n kp _ _ _ _ hK hR hh hm hn =>
      ln_len_body hK hfast hnoF htail hnoT (hlx n kp hK hR) hh hm (fun hs => Nat.le_of_eq (hn hs).symm))

end Zlib.Proof.InflateMain.Len
