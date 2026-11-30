import Zlib.Proof.Inflate.Main.Tbl.Bad
import Zlib.Proof.Inflate.Main.Loop

/-!
# `Zlib.Proof.InflateMainTblLenlens` — the LENLENS case (items 104..112) as a loop step

`tl_lenlens_body`: from the shared head in mode LENLENS (`ifMeas ≤ n`), the annotated list
`tlLenlensBody ctx strict rest` (CL loop, zero-fill loop, items 106..112, then `rest` = CODELENS
onwards) is a loop step: the `NEEDBITS(3)` exit reaches `IfLeavePostG`, the failed-table `BAD` arm
breaks with `IfHead` at measure 0, and the fall-through enters `rest` with `IfHead` in mode
CODELENS, `lencode = codes` (closing gap G3 on this path) and measure `≤ n`.

Open (named hypotheses, hand-off):
* `TlCodesPreVC`: items 106..109 (`state->next = state->codes; state->lencode = state->distcode =
  (const code *)(state->next); state->lenbits = 7; ret = inflate_table(CODES, state->lens, 19,
  &(state->next), &(state->lenbits), state->work);`).  Port plan: `InfbackModesTable6/7`
  (`ib_codes_pre`, `ib_codes_post`, `vc_codes_call`) with `IfCore.step_st_local`
  (`InflateMainFixed`) for the `LocalEffect` footprint and `ctx.hasContract_table`.
* `TlCodelensStep`: the CODELENS case on `rest`.
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (annotateInfbackListAux erase_annotateInfbackList)

set_option maxRecDepth 200000

/-- Items 106..109 (no loops). -/
def tlSegA : List AnnStmt := (annotateInfbackListAux ifAnnCfg0 0 0 ((ifSwitchList.drop 106).take 4)).1

/-- Items 110..112. -/
def tlSegB : List AnnStmt :=
  [ .ifStmt (.var "ret")
      (.block [ .expr (.assign .eq (.arrow (.var "strm") "msg")
          (.cast (.ptr (.const_ (.int .i8))) (.strLit "invalid code lengths set"))),
        .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")), .breakStmt ]) none,
    .expr (.assign .eq (.arrow (.var "state") "have") (.lit 0)),
    .expr (.assign .eq (.arrow (.var "state") "mode") (.var "CODELENS")) ]

noncomputable def tlLenlensPre (ctx : IfCtx) (strict : Bool) : List AnnStmt :=
  tlClLoop ctx strict :: tlZeroLoop ctx strict :: (tlSegA ++ tlSegB)

noncomputable def tlLenlensBody (ctx : IfCtx) (strict : Bool) (rest : List AnnStmt) : List AnnStmt :=
  tlLenlensPre ctx strict ++ rest

theorem tl_eraseList_append (a b : List AnnStmt) :
    AnnStmt.eraseList (a ++ b) = AnnStmt.eraseList a ++ AnnStmt.eraseList b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, AnnStmt.eraseList_cons, ih]

theorem tl_erase_pre (ctx : IfCtx) (strict : Bool) :
    AnnStmt.eraseList (tlLenlensPre ctx strict) = (ifSwitchList.drop 104).take 9 := rfl

theorem tl_erase_body (ctx : IfCtx) (strict : Bool) {rest : List AnnStmt}
    (hr : AnnStmt.eraseList rest = ifSwitchList.drop 113) :
    AnnStmt.eraseList (tlLenlensBody ctx strict rest) = ifSwitchList.drop 104 := by
  unfold tlLenlensBody
  rw [tl_eraseList_append, tl_erase_pre, hr]
  have : ifSwitchList.drop 113 = (ifSwitchList.drop 104).drop 9 := by rw [List.drop_drop]
  rw [this, List.take_append_drop]

/-- **Open** (hand-off): items 106..109 of LENLENS. -/
def TlCodesPreVC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) : Prop :=
  ∀ rv sf sv s (k : ContPost), IfCore ctx rv sf sv s →
    (∀ i < 19, ∃ v : BitVec 16,
      Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid (Int64.ofNat (168 + 2 * i)) (.int .u16) =
        some (.int .u16 v) ∧ v.toNat ≤ 7) →
    (∀ (r : BitVec 32) (L : Nat) (nx : Val) s',
      IfCore ctx { rv with ret := .int .i32 r }
        { sf with snext := nx, lencode := .ptr ctx.iw.stBid 1384, distcode := .ptr ctx.iw.stBid 1384, lenbits := BitVec.ofNat 32 L } sv s' →
      s'.os = s.os →
      (∃ m3, MemMutRange s.mem m3 ctx.iw.stBid 120 8312 ∧ ROExt m3 s'.mem ∧
        s'.mem.blocks ctx.iw.stBid = m3.blocks ctx.iw.stBid) → L ≤ 7 →
      (∃ ni : Nat, ni ≤ 1732 ∧ nx = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * ni))) →
      (r = 0 → ∃ count, CodeTableValid ctx.prog.tags s'.mem (.ptr ctx.iw.stBid 1384) L count false ∧
        count ≤ 128) →
      k.normal s') →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s tlSegA

/-- The CODELENS continuation (`case CODELENS:` onwards), entered with `lencode = codes`. -/
def TlCodelensStep (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (n : Nat) (kp : ContPost)
    (rest : List AnnStmt) : Prop :=
  ∀ rv sf sv s, IfHead ctx rv sf sv s → sf.mode.toNat = 16198 →
    sf.lencode = .ptr ctx.iw.stBid 1384 → (strict = true → ifMeas ctx s ≤ n) →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s rest

theorem tl_meas_pos (l h b : Nat) : 1 ≤ ifMeasOf 16197 l h b := by
  simp [ifMeasOf, ifTerminal, M_DONE, M_HEAD]; omega

theorem tl_lenlens_body {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {kp : ContPost} {rest : List AnnStmt}
    (hK : IfStepK ctx strict n kp) (hpre : TlCodesPreVC ctx strict contracts)
    (hcl : TlCodelensStep ctx strict contracts n kp rest)
    (hno : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hh : IfHead ctx rv sf sv s) (hmode : sf.mode.toNat = 16197)
    (hn : strict = true → ifMeas ctx s ≤ n) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s
      (tlLenlensBody ctx strict rest) := by
  have hpos : 1 ≤ ifMeas ctx s := by rw [hh.core.ifMeas_eq', hmode]; exact tl_meas_pos _ _ _
  let J : SymState → Prop := fun s' => ∃ rv' sf' sv', IfHead ctx rv' sf' sv' s' ∧
    sf'.mode.toNat = 16198 ∧ sf'.lencode = .ptr ctx.iw.stBid 1384 ∧ (strict = true → ifMeas ctx s' ≤ n)
  refine vcStmtListGen_append (J := J) (fun _ => rfl) hno ?_
    (fun s' ⟨rv', sf', sv', hh', hm', hlc', hn'⟩ => hcl rv' sf' sv' s' hh' hm' hlc' hn')
  have hc := hh.core
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold tlLenlensPre
  rw [vcStmtListGen_cons_mk]
  refine tl_vc_cl_loop hh hmode (fun s' hp => ⟨rfl, hK.2 s' hp⟩)
    (fun rv1 sf1 sv1 s1 hh1 hm1 hge hme1 => ?_)
  have hc1 := hh1.core
  rcases s1 with ⟨r1, st1, m1, os1⟩
  have hr1 : r1 = mkIfRegs ctx rv1 := hc1.regs_eq
  have hs1 : st1 = ctx.stkEnv := hc1.stack_eq
  subst hr1 hs1
  dsimp only
  obtain ⟨a0, t0, hat⟩ : ∃ a t, tlSegA ++ tlSegB = a :: t := ⟨_, _, rfl⟩
  rw [hat, vcStmtListGen_cons_mk]
  refine tl_vc_zero_loop hh1 hm1 hge (fun sv' x s2 _ hc2 hx hmut12 hlens => ?_)
  dsimp only
  rw [← hat]
  refine vcStmtListGen_append (fun _ => rfl) (fun _ => rfl)
    (hpre _ _ _ s2 _ hc2 hlens (fun r L nx s3 hc3 hos3 hmut23 hL hnx hsucc => ?_)) (fun s3 h => h)
  -- items 110..112 at `s3`
  obtain ⟨m3a, hm23, hro3, hst3⟩ := hmut23
  have hmutA : MemMutRange m1 m3a ctx.iw.stBid 120 8312 :=
    (hmut12.widen (by omega) (by omega)).trans hm23
  rcases s3 with ⟨r3, st3, m3, os3⟩
  have hr3 := hc3.regs_eq
  have hs3 := hc3.stack_eq
  simp only at hr3 hs3
  subst hr3 hs3
  unfold tlSegB
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_var_mk]
  have hlu : (mkIfRegs ctx { rv1 with ret := .int .i32 r }).lookup "ret" =
      some (.int .i32 r, .int .i32) := rfl
  rw [hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun _ => ?_, fun h0 => ?_⟩
  · -- `if (ret) { msg; BAD; break; }`
    rw [vcStmtGen_block_cons_mk]
    refine vc_msg_bad_brkS (by decide) hc3 (fun s' bid hc' _ hr' hs' _ hbin hrd hblk hch hcs => ?_)
    try dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (by rw [hr']) (by rw [hs'])]
    obtain ⟨hh', hm'⟩ := tl_lenlens_bad_head (L := L) (nx := nx) hh1 hm1 hc' hmutA hro3
      hch hbin hrd hblk hcs hnx
    exact hK.1 s' _ _ _ hh' (fun hs => by rw [hm']; have := hn hs; omega)
  · have hr0 : r = 0 := Classical.byContradiction fun hne => h0 hne
    subst hr0
    obtain ⟨count, hct, hcnt⟩ := hsucc rfl
    rw [vcStmtListGen_cons_mk]
    refine vc_if_set_shave0 hc3 (fun s4 hc4 hr4 hs4 _ hmut4 => ?_)
    rcases s4 with ⟨r4, st4, m4, os4⟩
    simp only at hr4 hs4
    subst hr4 hs4
    try dsimp only
    rw [vcStmtListGen_singleton_mk]
    have henum : Sem.enumConst? ctx.prog.tags "CODELENS" = some ((16198 : Nat) : Int) := by
      rw [ctx.h.prog_tags_eq]; exact enumConst_CODELENS
    refine vc_set_mode_mut hc4 rfl rfl
      (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      henum (by decide) (fun s5 hc5 _ _ _ hmut5 => ?_)
    obtain ⟨hh5, hme5⟩ := tl_codelens_head (x := x) (nx := nx) (L := L) hh1 hm1 hc5 hmutA hro3 hst3 hmut4 hmut5
      hL hct hcnt hnx
    exact ⟨_, _, _, hh5, rfl, rfl, fun hs => by rw [hme5]; exact Nat.le_trans hme1 (hn hs)⟩

/-- LENLENS as the fall-through of TABLE (`IfLenlensStep`, consumed by `ifa_table`). -/
noncomputable def tlLenlensAnn (ctx : IfCtx) (strict : Bool) (rest : List AnnStmt) : List AnnStmt :=
  .caseStmt 16197 .nop :: tlLenlensBody ctx strict rest

theorem tl_erase_lenlensAnn (ctx : IfCtx) (strict : Bool) {rest : List AnnStmt}
    (hr : AnnStmt.eraseList rest = ifSwitchList.drop 113) :
    AnnStmt.eraseList (tlLenlensAnn ctx strict rest) = ifSwitchList.drop 103 := by
  unfold tlLenlensAnn
  rw [AnnStmt.eraseList_cons, tl_erase_body ctx strict hr]
  rfl

theorem tl_lenlens_step {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {kp : ContPost} {rest : List AnnStmt}
    (hK : IfStepK ctx strict n kp) (hpre : TlCodesPreVC ctx strict contracts)
    (hcl : TlCodelensStep ctx strict contracts n kp rest)
    (hno : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false) :
    IfLenlensStep ctx strict contracts n kp (tlLenlensAnn ctx strict rest) := by
  intro rv sf sv s hh hmode hn
  rcases s with ⟨regs, stk, m, os⟩
  unfold tlLenlensAnn tlLenlensBody tlLenlensPre
  rw [List.cons_append, vcStmtListGen_cons_mk, vcStmtGen_caseStmt_mk, vcStmtGen_nop_mk]
  try dsimp only
  have h := tl_lenlens_body hK hpre hcl hno hh hmode (fun hs => Nat.le_of_lt (hn hs))
  unfold tlLenlensBody tlLenlensPre at h
  exact h

/-- The LENLENS arm of the main switch (entry at `case LENLENS:`). -/
theorem tla_lenlens {ctx : IfCtx} {strict : Bool} {rest : List AnnStmt}
    (hr : AnnStmt.eraseList rest = ifSwitchList.drop 113)
    (hno : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (hpre : TlCodesPreVC ctx strict (ctx.contracts strict))
    (hcl : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      TlCodelensStep ctx strict (ctx.contracts strict) n kp rest) :
    IfArmOK ctx strict (ifSwitchList.drop 104) 16197 :=
  IfArmOK.of_list (tlLenlensBody ctx strict rest) (tl_erase_body ctx strict hr)
    (fun n kp _ _ _ _ hK hR hh hm hn =>
      tl_lenlens_body hK hpre (hcl n kp hK hR) hno hh hm (fun hs => Nat.le_of_eq (hn hs).symm))

end Zlib.Proof.InflateMain.Tbl
