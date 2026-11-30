import Zlib.Proof.Inflate.Main.Len.Arms2
import Zlib.Proof.Inflate.Main.Dx.All

/-!
# `Zlib.Proof.InflateMainTblTail` — TABLE's fall-through into `case LENLENS:` (`IfLenlensStep`)

The same chain as `Len.tla_lenlens_arm3` (third agent: LEN tail, CODELENS tables and body; header
agent: `Dx.dx_lenext_chain'`), ending in `Tbl.tl_lenlens_step_G40` instead of the arm form.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

private theorem iftt_append {L1 L2 : List AnnStmt}
    (h1 : ∀ lbl, AnnStmt.annHasLabelList lbl L1 = false) (h2 : ∀ lbl, AnnStmt.annHasLabelList lbl L2 = false) :
    ∀ lbl, AnnStmt.annHasLabelList lbl (L1 ++ L2) = false := by
  induction L1 with
  | nil => exact h2
  | cons a t ih =>
    intro lbl
    have ha := h1 lbl
    simp only [AnnStmt.annHasLabelList, Bool.or_eq_false_iff] at ha
    simp only [List.cons_append, AnnStmt.annHasLabelList, Bool.or_eq_false_iff]
    exact ⟨ha.1, ih (fun l => by
      have := h1 l
      simp only [AnnStmt.annHasLabelList, Bool.or_eq_false_iff] at this
      exact this.2) lbl⟩

theorem if_tableTail {ctx : IfCtx} {strict : Bool}
    (hbud : strict = true → ctx.osIn.readBudget.isSome = true)
    (hG : Tbl.TlG40 ctx) (hGL : Tbl.TlG40Lens ctx) (hGD : Tbl.TlG40Dists ctx) (hG3 : Tbl.TlG3 ctx)
    (hg50 : Dx.DxG50 ctx) (hsub : Len.LnLenSubVC ctx strict)
    (hlf : ∃ fast : AnnStmt, fast.erase = Len.lnFastBodyRaw ∧ (∀ lbl, AnnStmt.annHasLabel lbl fast = false) ∧
      Len.LnLenFastVC ctx strict (ctx.contracts strict) fast) :
    ∃ tl : List AnnStmt, AnnStmt.eraseList tl = ifSwitchList.drop 103 ∧
      (∀ lbl, AnnStmt.annHasLabelList lbl tl = false) ∧
      (∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
        IfLenlensStep ctx strict (ctx.contracts strict) n kp tl) := by
  obtain ⟨rest, hr, hnoR, hlx⟩ := Dx.dx_lenext_chain' (Dx.dx_open_of_g50 (strict := strict) hg50)
  have hlx' : ∀ n kp, IfStepK ctx strict n kp → IfRetKG ctx kp →
      Len.LnLenextStep ctx strict (ctx.contracts strict) n kp rest := hlx
  obtain ⟨fast, hf, hnoF, hfast⟩ := hlf
  obtain ⟨A, hAe, hAl, h2⟩ := Len.ln_len_tail_c hg50 hsub
  have ht := Len.ln_erase_tail0 (ctx := ctx) (strict := strict) (Len.ln_erase_tail2 hAe)
  have htail := Len.ln_tail0_vc h2
  have hnoT := Len.ln_tail_nolbl (ctx := ctx) (strict := strict) hAl hnoR
  have htab := Tbl.tl_cdl_tables (strict := strict) (ctx.hasContract_table strict hbud) hGL hGD hG3
  have hrL := Len.ln_erase_lenRest hf ht hr
  have hnoL := Tbl.ln_lenRest_nolbl hnoF hnoT
  have hlen := fun n kp (hK : IfStepK ctx strict n kp) (hR : IfRetKG ctx kp) =>
    Len.ln_len_step hK hfast hnoF htail hnoT (hlx' n kp hK hR)
  generalize hRL : Len.lnLenRest fast (Len.lnTail0 ctx strict (A :: Len.lnPost8)) rest = restLen at hrL hnoL hlen
  cases restLen with
  | nil =>
    have := congrArg List.length hrL
    rw [List.length_drop, ifSwitchList_length] at this
    exact absurd this (by decide)
  | cons a tl =>
    have hr2 := Tbl.tl_erase_cdlRest ctx strict (Tbl.tl_erase_cdlBodyFull ctx strict) hrL
    have hno2 := Tbl.tl_cdlRest_nolbl (ctx := ctx) (strict := strict) (Tbl.tl_cdlBodyFull_nolbl ctx strict) hnoL
    refine ⟨Tbl.tlLenlensAnn ctx strict _, Tbl.tl_erase_lenlensAnn ctx strict hr2, ?_,
      fun n kp hK hR => Tbl.tl_lenlens_step_G40 hbud hG hK
        (Tbl.tl_codelens_step hK Tbl.tl_cdlBodyFull_vc (Tbl.tl_cdlBodyFull_nolbl ctx strict) htab
          (hlen n kp hK hR) hnoL) hno2⟩
    intro lbl
    unfold Tbl.tlLenlensAnn Tbl.tlLenlensBody
    simp only [AnnStmt.annHasLabelList, Bool.or_eq_false_iff]
    exact ⟨rfl, iftt_append (fun _ => rfl) hno2 lbl⟩

end Zlib.Proof.InflateMain
