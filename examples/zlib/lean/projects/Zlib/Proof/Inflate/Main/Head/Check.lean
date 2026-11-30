import Zlib.Proof.Inflate.Main.Head.Length

/-!
# `Zlib.Proof.InflateMainHeadCheck` — `case CHECK:` of `inflate()` (falls through into LENGTH)

`mode = LENGTH` and the transfer into LENGTH (`IfHead` rebuilt) are proved; the
`if (state->wrap) { NEEDBITS(32); out -= left; … INITBITS(); }` block is the named hypothesis
`hWrap` (G17: `IfCore.left_le` is broken between `out -= left` and `out = left`), with post
`HdChkJ`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.Infback (infStatePtrTy strmParamTy annotateInfbackListAux)

set_option maxRecDepth 200000

/-- The annotated `if (state->wrap) { … }` statement of CHECK. -/
def hdCheckIf : AnnStmt :=
  ((annotateInfbackListAux ifAnnCfg0 0 0 ((ifSwitchList.drop 176).take 1)).1).headD .nop

def hdChkItems : List AnnStmt :=
  match hdCheckIf with
  | .ifStmt _ (.block l) _ => l
  | _ => []

/-- `out -= left; … if (… != state->check) { BAD }` (items 1..6 of the CHECK block). -/
def hdChkMid : List AnnStmt := (hdChkItems.drop 1).take 6

/-- The CHECK `if (state->wrap)` statement with the `NEEDBITS(32)` annotation of these proofs. -/
def hdCheckIf' (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  .ifStmt (.arrow (.var "state") "wrap") (.block (ifNeedAnnM ctx strict 32 :: (hdChkMid ++ [ifInitBitsAnn]))) none

def hdCheckTail (ctx : IfCtx) (strict : Bool) : List AnnStmt := [hdCheckIf' ctx strict, .expr (hdSetMode "LENGTH")]

theorem hd_ifSwitchList_check (ctx : IfCtx) (strict : Bool) :
    (ifSwitchList.drop 175).take 3 = .caseStmt 16206 .nop :: AnnStmt.eraseList (hdCheckTail ctx strict) :=
  rfl

theorem hd_chkMid_nolabel (lbl : String) : AnnStmt.annHasLabelList lbl hdChkMid = false := rfl

/-- Post of the CHECK block: core facts with `check` / `total` updated, frame, progress. -/
def HdChkJ (ctx : IfCtx) (rv : IfRegs) (sf : IfFields) (sv : IfStkVals) (s s1 : SymState) : Prop :=
  ∃ rv1 ck tt, IfCore ctx rv1 { sf with check := ck, total := tt } sv s1 ∧ SetFr ctx s s1 ∧
    rv1.have_ ≤ rv.have_ ∧ rv1.ret = rv.ret ∧ ifProg rv1.left rv1.have_ rv1.bits ≤ ifProg rv.left rv.have_ rv.bits ∧
    rv1.left = rv.left

/-- `case CHECK:` given the block `hWrap`. -/
theorem hd_vc_check_case {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {rest : List AnnStmt}
    (hrest : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (hh : IfHead ctx rv sf sv s) (hn : n = ifMeas ctx s) (hmode : sf.mode.toNat = 16206)
    (_hK : IfCaseK ctx n k)
    (hWrap : vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32)
      { k with normal := HdChkJ ctx rv sf sv s } s (hdCheckIf' ctx strict))
    (hnext : ∀ rv' sf' sv' s', IfHead ctx rv' sf' sv' s' → sf'.mode.toNat = 16207 → ifMeas ctx s' ≤ n →
      vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s' rest) :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (hdCheckTail ctx strict ++ rest) := by
  have hc := hh.core
  have hret0 : rv.ret = .int .i32 0 := hh.ret0 (by rw [hmode]; decide)
  have hho : IfHeadOk ctx s.mem := IfHeadOk.ofHead hh.headC hh.headFix hh.lf.2.2
  have hmeasS : ifMeas ctx s = ifMeasOf sf.mode.toNat rv.left rv.have_ rv.bits :=
    ifMeas_eq hc hc.state_at.hd_readNat_mode
  refine if_seq1 (HdChkJ ctx rv sf sv s) (fun _ => rfl) (fun lbl => hrest lbl) hWrap ?_
  rintro s1 ⟨rv1, ck, tt, hc1, hfr1, hhv1, hret1, hpr1, hlf1⟩
  have hlu_g : ctx.baseEnv.lookup "LENGTH" = none :=
    baseEnv_lookup_none' ctx _ (by decide) (ctx.h.base.gEnv_lookup_none "LENGTH" (by decide))
  have henum : Sem.enumConst? ctx.prog.tags "LENGTH" = some ((16207 : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_LENGTH
  refine if_seq1 (fun s2 => IfCore ctx rv1 { { sf with check := ck, total := tt } with mode := BitVec.ofNat 32 16207 } sv s2 ∧
      SetFr ctx s1 s2) (fun _ => rfl) (fun lbl => hrest lbl)
    (vc_set_mode hc1 rfl rfl hlu_g henum (by decide) (fun s' hc' _ hblk => ⟨hc', SetFr.of_st hblk⟩)) ?_
  rintro s2 ⟨hc2, hfr2⟩
  have hfr := hfr1.trans hfr2
  have hw8 := wbits_ge8_of_mode hh.inv hc.state_at ⟨by omega, by omega⟩
  have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s2.mem ctx.strm ctx.iw :=
    ifInvStep_holds ctx s.mem s2.mem s.os s2.os sf _ hh.inv hc.state_at hc2.state_at
      ⟨rfl, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, Or.inl rfl,
        fun _ => hw8, by dsimp only; decide⟩ hc.base hc2.base hc.frame hc2.frame
  have hmeas' : ifMeas ctx s2 = ifMeasOf 16207 rv1.left rv1.have_ rv1.bits := by
    rw [ifMeas_eq hc2 hc2.state_at.hd_readNat_mode]; rfl
  have hle : ifMeas ctx s2 ≤ n := by
    rw [hn, hmeasS, hmeas', hmode]
    have r1 : ifRank 16207 = 0 := rfl
    have r2 : ifRank 16206 = 0 := rfl
    have t1 : ifTerminal 16207 = false := rfl
    have t2 : ifTerminal 16206 = false := rfl
    simp only [ifMeasOf, t1, t2, r1, r2, Bool.false_eq_true, ↓reduceIte]
    omega
  have hgh : IfGhost ctx rv1 { { sf with check := ck, total := tt } with mode := BitVec.ofNat 32 16207 } := by
    refine ⟨fun hm0 hb0 hhv => ?_, fun _ => Or.inr (Or.inl rfl)⟩
    have hle0 := hc.in_buf.1
    rcases Nat.lt_or_ge rv.have_ ctx.availIn0 with hlt | hge
    · omega
    · obtain ⟨_, _, hmo⟩ := hh.ghost.noInput hm0 hb0 (by omega)
      have e1 : M_HEAD = 16180 := rfl; have e2 : M_TYPEDO = 16192 := rfl
      rcases hmo with h1 | h1 <;> omega
  obtain ⟨rvL, sfL, svL, hhL, _⟩ := IfLoopInvL.mk' (n := ifMeas ctx s2) hc2 hinv' hgh
    (hh.msg.of_fr hc.frame hfr) rfl
    (fun _ => hret1.trans hret0) hh.head_eq (hho.of_fr hfr) (by dsimp only; decide)
    (fun h1 => absurd h1 (by dsimp only; decide))
    ⟨⟨fun _ => by dsimp only; decide, (HdOutFr.of_oth hc hfr.1 hfr.2.1).ou hh.lf.1.2.1 (by first | rfl | assumption | exact hd_nb_left (by assumption)),
      (HdOutFr.of_oth hc hfr.1 hfr.2.1).mc hh.lf.1.2.2.1, hh.head_eq⟩, hh.lf.2.1, (hho.of_fr hfr).2⟩
  exact hnext _ _ _ s2 hhL ((Option.some.inj (hhL.core.state_at.readNat_mode_b.symm.trans
    hc2.state_at.readNat_mode_b)).trans (by dsimp only; decide)) hle

/-- Post of the middle statements `out -= left; … BAD-check` (G17). -/
def HdChkMidJ (ctx : IfCtx) (rv2 : IfRegs) (sf : IfFields) (sv : IfStkVals) (s s3 : SymState) : Prop :=
  ∃ rv3 ck tt, IfCore ctx rv3 { sf with check := ck, total := tt } sv s3 ∧ SetFr ctx s s3 ∧
    rv3.have_ ≤ rv2.have_ ∧ rv3.ret = rv2.ret ∧ rv3.left = rv2.left ∧ rv3.have_ = rv2.have_ ∧ rv3.bits = rv2.bits

/-- G17: the middle statements of the CHECK block, after `NEEDBITS(32)`. -/
abbrev HdChkMidVC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) : Prop :=
  ∀ (n : Nat) (rv rv2 : IfRegs) (sf : IfFields) (sv : IfStkVals) (s s2 : SymState) (k' : ContPost),
    IfHead ctx rv sf sv s → sf.mode.toNat = 16206 → n = ifMeas ctx s → IfCore ctx rv2 sf sv s2 →
    NbAgree rv rv2 → rv2.have_ ≤ rv.have_ → s2.mem = s.mem → 32 ≤ rv2.bits →
    (∀ s', ifMeas ctx s' < n → IfLoopInvL ctx (ifMeas ctx s') s' → k'.onBreak s') →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32)
      { k' with normal := HdChkMidJ ctx rv2 sf sv s } s2 hdChkMid

set_option linter.unusedSimpArgs false in
/-- The CHECK block from the middle statements: `NEEDBITS(32)` (with its `inf_leave` exit),
the `wrap == 0` skip and `INITBITS()` are proved. -/
theorem hd_check_wrap {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    (hh : IfHead ctx rv sf sv s) (hn : n = ifMeas ctx s) (hmode : sf.mode.toNat = 16206)
    (hK : IfCaseK ctx n k) (hMid : HdChkMidVC ctx strict contracts) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32)
      { k with normal := HdChkJ ctx rv sf sv s } s (hdCheckIf' ctx strict) := by
  have hc := hh.core
  have hret0 : rv.ret = .int .i32 0 := hh.ret0 (by rw [hmode]; decide)
  have hmeasS : ifMeas ctx s = ifMeasOf sf.mode.toNat rv.left rv.have_ rv.bits :=
    ifMeas_eq hc hc.state_at.hd_readNat_mode
  have hfl_wr : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wrap" = some (16, .int .i32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wrap" = some _)
  have h16 : Int64.ofInt ((0 : Int64).toInt + (16 : Nat)) = Int64.ofNat 16 := rfl
  have hnorm : HdChkJ ctx rv sf sv s s := ⟨rv, sf.check, sf.total, hc, SetFr.refl _ _, Nat.le_refl _, rfl, Nat.le_refl _, rfl⟩
  have hblock : vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32)
      { k with normal := HdChkJ ctx rv sf sv s } s
      (.block (ifNeedAnnM ctx strict 32 :: (hdChkMid ++ [ifInitBitsAnn]))) := by
    rcases s with ⟨regs, stk, m, os⟩
    have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
    have hstk0 : stk = ctx.stkEnv := hc.stack_eq
    subst hregs0 hstk0
    rw [vcStmtGen_block_cons_mk]
    refine if_seq1 (fun s2 => ∃ rv2, IfCore ctx rv2 sf sv s2 ∧ 32 ≤ rv2.bits ∧ NbAgree rv rv2 ∧
        rv2.have_ ≤ rv.have_ ∧ s2.mem = m ∧ s2.os = os) (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · unfold ifNeedAnnM
      refine vc_needbitsM (e := .lit ((32 : Nat) : Int)) (nValFn := fun _ => 32) (ik := .i32)
        (nbv := BitVec.ofInt IntKind.i32.bits ((32 : Nat) : Int)) hc (by decide) rfl
        (fun rv1 s1 K _ _ _ hK => by rcases s1; rw [vcExprR_lit_mk]; exact hK) ?_ ?_
      · intro rv' s' hc' h0 _ hag hmem _
        refine hK.leave _ ?_
        try dsimp only
        rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (rLen := (mkIfRegs ctx rv).length)
          (sLen := ctx.stkEnv.length) (by rw [hc'.regs_eq]; rfl) (by rw [hc'.stack_eq])]
        obtain ⟨a1, _, _, _, a5, _, a7, _, a9⟩ := hag
        have hret' : rv'.ret = .int .i32 0 := a1.trans hret0
        refine ⟨rv', sf, sv, hc', by rw [hmem]; exact hh.inv, ⟨?_, ?_⟩, by rw [hmem]; exact hh.msg,
          ⟨0, hret', fun _ => Or.inl h0, Or.inl rfl⟩, ?_,
          ⟨⟨fun _ => by rw [hmode]; decide, (HdOutFr.of_eq hmem).ou hh.lf.1.2.1 a7,
            (HdOutFr.of_eq hmem).mc hh.lf.1.2.2.1, hh.head_eq⟩, hh.lf.2.1, hd_tot_of_eq hh.lf.2.2 hmem⟩⟩
        · intro hm0 hb0 hhv
          have hle0 := hc.in_buf.1
          rcases Nat.lt_or_ge rv.have_ ctx.availIn0 with hlt | hge
          · omega
          · obtain ⟨_, _, hmo⟩ := hh.ghost.noInput hm0 hb0 (by omega)
            have e1 : M_HEAD = 16180 := rfl; have e2 : M_TYPEDO = 16192 := rfl
            rcases hmo with h1 | h1 <;> omega
        · intro _
          exact Or.inl (by rw [hmode])
        · intro r hr h1 _ _
          rw [hret'] at hr; cases hr; exact absurd h1 (by decide)
      · intro rv' s' hc' hlo _ hag hhv hmem hos
        exact ⟨rv', hc', hlo, hag, hhv, hmem, hos⟩
    rintro s2 ⟨rv2, hc2, hlo2, hag2, hhv2, hmem2, _⟩
    refine vcStmtListGen_append (J := HdChkMidJ ctx rv2 sf sv ⟨mkIfRegs ctx rv, ctx.stkEnv, m, os⟩)
      hd_chkMid_nolabel (fun _ => rfl)
      (hMid n rv rv2 sf sv _ s2 _ hh hmode hn hc2 hag2 hhv2 hmem2 hlo2 (fun s' hlt hinv => ?_)) ?_
    · obtain ⟨rv', sf', sv', hh', _⟩ := hinv
      try dsimp only
      rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (rLen := (mkIfRegs ctx rv).length)
        (sLen := ctx.stkEnv.length) (by rw [hh'.core.regs_eq]; rfl) (by rw [hh'.core.stack_eq])]
      exact hK.brk s' hlt ⟨rv', sf', sv', hh', rfl⟩
    rintro s3 ⟨rv3, ck, tt, hc3, hfr3, hhv3, hret3, hl3, hh3, hb3⟩
    rcases s3 with ⟨regs3, stk3, m3, os3⟩
    rw [vcStmtListGen_singleton_mk]
    unfold ifInitBitsAnn ifDw0
    refine vc_initbits hc3 (fun s4 hc4 hm4 _ => ?_)
    rcases s4 with ⟨regs4, stk4, m4, os4⟩
    have hr4 := hc4.regs_eq; have hs4 := hc4.stack_eq
    dsimp only at hr4 hs4 hm4
    subst hr4 hs4 hm4
    try dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (s := ⟨mkIfRegs ctx { rv3 with hold := 0, bits := 0 },
      ctx.stkEnv, _, os4⟩) (rLen := (mkIfRegs ctx rv).length) (sLen := ctx.stkEnv.length) rfl rfl]
    refine ⟨_, ck, tt, hc4, hfr3.trans (SetFr.of_mem_eq' rfl), by dsimp only; omega,
      by dsimp only; rw [hret3]; exact hag2.1, ?_, by dsimp only; rw [hl3]; exact hag2.2.2.2.2.2.2.1⟩
    unfold ifProg; dsimp only; rw [hl3, hh3, hag2.2.2.2.2.2.2.1]; omega
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  subst hregs0
  have hlu_st : (mkIfRegs ctx rv).lookup "state" =
      some (.ptr ctx.iw.stBid 0, Zlib.Proof.Infback.infStatePtrTy) := rfl
  have hrd_wr := hc.state_at.rd_wrap
  obtain ⟨stblk, hstb, _⟩ := hc.base.st_meta
  unfold hdCheckIf'
  rw [vcStmtGen_ifStmt_none_mk]
  simp only [vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some,
    infStatePtrTy, CTy.unqual, CTy.decay, hfl_wr, vcReadHeapPlace, h16, hrd_wr, vcBranch, vcTruthy]
  repeat' (first | exact hblock | exact hnorm | exact ⟨stblk, hstb⟩ | decide | exact Val.noConfusion | exact List.not_mem_nil | exact (fun h => absurd h (by decide)) | trivial | rfl | apply And.intro | intro _)

end Zlib.Proof.InflateMain
