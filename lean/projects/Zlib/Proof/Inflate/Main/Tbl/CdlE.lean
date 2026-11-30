import Zlib.Proof.Inflate.Main.Tbl.CdlD

/-!
# `Zlib.Proof.InflateMainTblCdlE` — the CODELENS arm and LENLENS without its continuation hypothesis

* `tla_codelens`: `IfArmOK ctx strict (ifSwitchList.drop 114) 16198`, given the decode body
  (`TlCdlBodyVC`), the tables segment (`TlCdlTablesVC`) and the LEN case (`LnLenStep`).
* `tla_lenlens_full`: LENLENS with CODELENS plugged in (only the same three plus `TlG40`).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Len

set_option maxRecDepth 200000

theorem tla_codelens {ctx : IfCtx} {strict : Bool} {body : AnnStmt} {restLen : List AnnStmt}
    (hb : body.erase = tlCdlBodyRaw) (hnolbl : ∀ lbl, AnnStmt.annHasLabel lbl body = false)
    (hbody : TlCdlBodyVC ctx strict (ctx.contracts strict) body)
    (htab : TlCdlTablesVC ctx strict (ctx.contracts strict))
    (hr : AnnStmt.eraseList restLen = ifSwitchList.drop 130)
    (hno : ∀ lbl, AnnStmt.annHasLabelList lbl restLen = false)
    (hlen : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      LnLenStep ctx strict (ctx.contracts strict) n kp restLen) :
    IfArmOK ctx strict (ifSwitchList.drop 114) 16198 := by
  cases restLen with
  | nil =>
    have := congrArg List.length hr
    rw [List.length_drop, ifSwitchList_length] at this
    exact absurd this (by decide)
  | cons a tl =>
    exact IfArmOK.of_list (tlCodelensAnn ctx strict body (a :: tl)) (tl_erase_codelens ctx strict hb hr)
      (fun n kp _ _ _ _ hK hR hh hm hn =>
        tl_codelens_body hK hbody hnolbl htab (hlen n kp hK hR) hno hh hm
          (fun hs => Nat.le_of_eq (hn hs).symm))

/-- `case CODELENS:` followed by CODELENS (the LENLENS fall-through continuation). -/
noncomputable def tlCdlRest (ctx : IfCtx) (strict : Bool) (body : AnnStmt) (restLen : List AnnStmt) :
    List AnnStmt :=
  .caseStmt 16198 .nop :: tlCodelensAnn ctx strict body restLen

theorem tl_codelens_step {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {n : Nat}
    {kp : ContPost} {body a : AnnStmt} {tl : List AnnStmt}
    (hK : IfStepK ctx strict n kp)
    (hbody : TlCdlBodyVC ctx strict contracts body)
    (hnolbl : ∀ lbl, AnnStmt.annHasLabel lbl body = false)
    (htab : TlCdlTablesVC ctx strict contracts)
    (hlen : LnLenStep ctx strict contracts n kp (a :: tl))
    (hno : ∀ lbl, AnnStmt.annHasLabelList lbl (a :: tl) = false) :
    TlCodelensStep ctx strict contracts n kp (tlCdlRest ctx strict body (a :: tl)) := by
  intro rv sf sv s hh hm _ hn
  rcases s with ⟨regs, stk, m, os⟩
  unfold tlCdlRest tlCodelensAnn
  rw [List.cons_append, vcStmtListGen_cons_mk, vcStmtGen_caseStmt_mk, vcStmtGen_nop_mk]
  try dsimp only
  have h := tl_codelens_body hK hbody hnolbl htab hlen hno hh hm hn
  unfold tlCodelensAnn at h
  rw [List.cons_append] at h
  exact h

theorem tl_annHasLabelList_append (lbl : String) (a b : List AnnStmt) :
    AnnStmt.annHasLabelList lbl (a ++ b) = (AnnStmt.annHasLabelList lbl a || AnnStmt.annHasLabelList lbl b) := by
  induction a with
  | nil => simp [AnnStmt.annHasLabelList]
  | cons x xs ih => simp only [List.cons_append, AnnStmt.annHasLabelList, ih, Bool.or_assoc]

theorem tl_annHasLabel_loop (lbl : String) (ctx : IfCtx) (strict : Bool) (body : AnnStmt) :
    AnnStmt.annHasLabel lbl (tlCdlLoop ctx strict body) = AnnStmt.annHasLabel lbl body := rfl

theorem tl_cdlRest_nolbl {ctx : IfCtx} {strict : Bool} {body a : AnnStmt} {tl : List AnnStmt}
    (hnolbl : ∀ lbl, AnnStmt.annHasLabel lbl body = false)
    (hno : ∀ lbl, AnnStmt.annHasLabelList lbl (a :: tl) = false) :
    ∀ lbl, AnnStmt.annHasLabelList lbl (tlCdlRest ctx strict body (a :: tl)) = false := by
  intro lbl
  have h1 := hno lbl
  have hmid : AnnStmt.annHasLabelList lbl tlCdlMid = false := rfl
  have hc1 : AnnStmt.annHasLabel lbl (.caseStmt 16198 .nop) = false := rfl
  have hc2 : AnnStmt.annHasLabel lbl (.caseStmt 16199 .nop) = false := rfl
  have hc3 : AnnStmt.annHasLabel lbl
      (.expr (.assign .eq (.arrow (.var "state") "mode") (.var "LEN"))) = false := rfl
  unfold tlCdlRest tlCodelensAnn lnLen_Ann
  simp only [AnnStmt.annHasLabelList, tl_annHasLabelList_append, tl_annHasLabel_loop, hnolbl, hmid,
    hc1, hc2, hc3, Bool.or_false, Bool.false_or]
  exact h1

theorem tl_erase_cdlRest (ctx : IfCtx) (strict : Bool) {body : AnnStmt} {restLen : List AnnStmt}
    (hb : body.erase = tlCdlBodyRaw) (hr : AnnStmt.eraseList restLen = ifSwitchList.drop 130) :
    AnnStmt.eraseList (tlCdlRest ctx strict body restLen) = ifSwitchList.drop 113 := by
  unfold tlCdlRest
  rw [AnnStmt.eraseList_cons, tl_erase_codelens ctx strict hb hr]
  rfl

/-- LENLENS with its CODELENS continuation discharged (open: `TlG40`, the decode body, the tables
segment, LEN). -/
theorem tla_lenlens_full {ctx : IfCtx} {strict : Bool} {body : AnnStmt} {restLen : List AnnStmt}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) (hG : TlG40 ctx)
    (hb : body.erase = tlCdlBodyRaw) (hnolbl : ∀ lbl, AnnStmt.annHasLabel lbl body = false)
    (hbody : TlCdlBodyVC ctx strict (ctx.contracts strict) body)
    (htab : TlCdlTablesVC ctx strict (ctx.contracts strict))
    (hr : AnnStmt.eraseList restLen = ifSwitchList.drop 130)
    (hno : ∀ lbl, AnnStmt.annHasLabelList lbl restLen = false)
    (hlen : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      LnLenStep ctx strict (ctx.contracts strict) n kp restLen) :
    IfArmOK ctx strict (ifSwitchList.drop 104) 16197 := by
  cases restLen with
  | nil =>
    have := congrArg List.length hr
    rw [List.length_drop, ifSwitchList_length] at this
    exact absurd this (by decide)
  | cons a tl =>
    exact tla_lenlens_G40 hbud hG (tl_erase_cdlRest ctx strict hb hr) (tl_cdlRest_nolbl hnolbl hno)
      (fun n kp hK hR => tl_codelens_step hK hbody hnolbl htab (hlen n kp hK hR) hno)

end Zlib.Proof.InflateMain.Tbl
