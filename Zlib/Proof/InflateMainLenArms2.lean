import Zlib.Proof.InflateMainLenArms
import Zlib.Proof.InflateMainLenTailG

/-!
# `Zlib.Proof.InflateMainLenArms2` — the arms with LEN items 132..142 discharged except the
second-level `if` (`LnLenSubVC`, item 134)

Hypotheses of the arms: callee gaps `TlG40`, `TlG40Lens`, `TlG40Dists`; invariant gaps `TlG3`,
`LnG42` (= `Dx.DxG50`); open `LnLenFastVC` (fast path body), `LnLenSubVC` (item 134), and the
LENEXT continuation `LnLenextStep`.

## Hand-off (current state of the `InflateMainTbl*` / `InflateMainLen*` files)

* Closed: LIT (`lna_lit`); CODELENS decode loop with repeat arms; CODELENS tables 117..125
  (`tl_cdl_tables`); LEN items 131 (fast-path test), 132 (`back = 0`), 133 (root loop),
  135..142 (`ln_len_post`: DROPBITS, `back +=`, `length`, LIT / TYPE / BAD exits, `extra`,
  `mode = LENEXT`, head in mode 16201 with the LENEXT clause).
* Open: `LnLenSubVC` (item 134, second-level `if`; same shape as `Dx.DxDistSubVC`, port
  `InfbackModesLen13..22`), `LnLenFastVC` (RESTORE / `inflate_fast` / LOAD / `back = -1`;
  `vc_restore_inv`, `vc_load` (`InflateMainMacros`), `IfCtx.hasContract_fast`; `InflateFastPost`
  gives `mode' ∈ {16200, 16191, 16209}` and strict `8 * have + bits` progress for the first two).
* These files import `InflateMainDxFr` / `InflateMainDxDist` (`DxG50`, `DxFrT`, `dxInvStep`,
  `dx_vc_back_add_u8`, `dx_vc_if_bad`): the Dx files must not import `InflateMainLenTail*`.
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl

set_option maxRecDepth 200000

theorem ln_tail_nolbl {ctx : IfCtx} {strict : Bool} {A : AnnStmt} {rest : List AnnStmt}
    (hAl : ∀ lbl, AnnStmt.annHasLabel lbl A = false)
    (hnoR : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false) :
    ∀ lbl, AnnStmt.annHasLabelList lbl (lnTail0 ctx strict (A :: lnPost8) ++ rest) = false := by
  have hnl : ∀ (a : AnnStmt) (L : List AnnStmt), (∀ lbl, AnnStmt.annHasLabel lbl a = false) →
      (∀ lbl, AnnStmt.annHasLabelList lbl L = false) → ∀ lbl, AnnStmt.annHasLabelList lbl (a :: L) = false :=
    fun a L ha hL lbl => by simp only [AnnStmt.annHasLabelList, ha, Bool.false_or]; exact hL lbl
  unfold lnTail0 lnPost8
  simp only [List.cons_append, List.nil_append]
  exact hnl _ _ (fun _ => rfl) (hnl _ _ (fun _ => rfl) (hnl _ _ hAl (hnl _ _ (fun _ => rfl)
    (hnl _ _ (fun _ => rfl) (hnl _ _ (fun _ => rfl) (hnl _ _ (fun _ => rfl) (hnl _ _ (fun _ => rfl)
      (hnl _ _ (fun _ => rfl) (hnl _ _ (fun _ => rfl) (hnl _ _ (fun _ => rfl) hnoR))))))))))

/-- **LEN arm** (16200). -/
theorem lna_len_arm3 {ctx : IfCtx} {strict : Bool} {fast : AnnStmt} {rest : List AnnStmt}
    (hG42 : LnG42 ctx) (hsub : LnLenSubVC ctx strict)
    (hf : fast.erase = lnFastBodyRaw) (hr : AnnStmt.eraseList rest = ifSwitchList.drop 143)
    (hfast : LnLenFastVC ctx strict (ctx.contracts strict) fast)
    (hnoF : ∀ lbl, AnnStmt.annHasLabel lbl fast = false)
    (hnoR : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (hlx : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      LnLenextStep ctx strict (ctx.contracts strict) n kp rest) :
    IfArmOK ctx strict (ifSwitchList.drop 131) 16200 := by
  obtain ⟨A, hAe, hAl, h2⟩ := ln_len_tail_c hG42 hsub
  exact lna_len_arm hG42 hf (ln_erase_tail2 hAe) hr hfast hnoF h2 (ln_tail_nolbl hAl hnoR) hlx

/-- **LEN_ arm** (16199). -/
theorem lna_len__arm3 {ctx : IfCtx} {strict : Bool} {fast : AnnStmt} {rest : List AnnStmt}
    (hG42 : LnG42 ctx) (hsub : LnLenSubVC ctx strict)
    (hf : fast.erase = lnFastBodyRaw) (hr : AnnStmt.eraseList rest = ifSwitchList.drop 143)
    (hfast : LnLenFastVC ctx strict (ctx.contracts strict) fast)
    (hnoF : ∀ lbl, AnnStmt.annHasLabel lbl fast = false)
    (hnoR : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (hlx : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      LnLenextStep ctx strict (ctx.contracts strict) n kp rest) :
    IfArmOK ctx strict (ifSwitchList.drop 129) 16199 := by
  obtain ⟨A, hAe, hAl, h2⟩ := ln_len_tail_c hG42 hsub
  exact lna_len__arm hG42 hf (ln_erase_tail2 hAe) hr hfast hnoF h2 (ln_tail_nolbl hAl hnoR) hlx

/-- **CODELENS arm** (16198). -/
theorem tla_codelens_arm3 {ctx : IfCtx} {strict : Bool} {fast : AnnStmt} {rest : List AnnStmt}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hGL : TlG40Lens ctx) (hGD : TlG40Dists ctx) (hG3 : TlG3 ctx) (hG42 : LnG42 ctx)
    (hsub : LnLenSubVC ctx strict)
    (hf : fast.erase = lnFastBodyRaw) (hr : AnnStmt.eraseList rest = ifSwitchList.drop 143)
    (hfast : LnLenFastVC ctx strict (ctx.contracts strict) fast)
    (hnoF : ∀ lbl, AnnStmt.annHasLabel lbl fast = false)
    (hnoR : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (hlx : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      LnLenextStep ctx strict (ctx.contracts strict) n kp rest) :
    IfArmOK ctx strict (ifSwitchList.drop 114) 16198 := by
  obtain ⟨A, hAe, hAl, h2⟩ := ln_len_tail_c hG42 hsub
  exact tla_codelens_arm2 hbud hGL hGD hG3 hG42 hf (ln_erase_tail2 hAe) hr hfast hnoF h2
    (ln_tail_nolbl hAl hnoR) hlx

/-- **LENLENS arm** (16197). -/
theorem tla_lenlens_arm3 {ctx : IfCtx} {strict : Bool} {fast : AnnStmt} {rest : List AnnStmt}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true) (hG : TlG40 ctx)
    (hGL : TlG40Lens ctx) (hGD : TlG40Dists ctx) (hG3 : TlG3 ctx) (hG42 : LnG42 ctx)
    (hsub : LnLenSubVC ctx strict)
    (hf : fast.erase = lnFastBodyRaw) (hr : AnnStmt.eraseList rest = ifSwitchList.drop 143)
    (hfast : LnLenFastVC ctx strict (ctx.contracts strict) fast)
    (hnoF : ∀ lbl, AnnStmt.annHasLabel lbl fast = false)
    (hnoR : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false)
    (hlx : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      LnLenextStep ctx strict (ctx.contracts strict) n kp rest) :
    IfArmOK ctx strict (ifSwitchList.drop 104) 16197 := by
  obtain ⟨A, hAe, hAl, h2⟩ := ln_len_tail_c hG42 hsub
  exact tla_lenlens_arm2 hbud hG hGL hGD hG3 hG42 hf (ln_erase_tail2 hAe) hr hfast hnoF h2
    (ln_tail_nolbl hAl hnoR) hlx

end Zlib.Proof.InflateMain.Len
