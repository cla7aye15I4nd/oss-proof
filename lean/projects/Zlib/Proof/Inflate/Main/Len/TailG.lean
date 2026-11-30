import Zlib.Proof.Inflate.Main.Len.TailF

/-!
# `Zlib.Proof.InflateMainLenTailG` — `LnLenTail2VC` from the second-level `if` (`LnLenSubVC`)
and `ln_len_post`
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl Zlib.Proof.InflateMain.Dx
open Zlib.Proof.Infback (CodeVal)

set_option maxRecDepth 200000

def lnPost8 : List AnnStmt :=
  [tlDropHere, dxBackHere, lnLengthSet, lnLitIf, lnEobIf, lnBadIf, dxExtraSet, lnModeSet "LENEXT"]

theorem ln_post8_append (R : List AnnStmt) : lnPost8 ++ R = lnPostList R := rfl

theorem ln_erase_tail2 {A : AnnStmt} (hA : A.erase = lnItem134) :
    AnnStmt.eraseList (A :: lnPost8) = (ifSwitchList.drop 134).take 9 := by
  rw [AnnStmt.eraseList_cons, hA]; rfl

theorem ln_len_tail_c {ctx : IfCtx} {strict : Bool} (hg50 : DxG50 ctx) (hsub : LnLenSubVC ctx strict) :
    ∃ A : AnnStmt, A.erase = lnItem134 ∧ (∀ lbl, AnnStmt.annHasLabel lbl A = false) ∧
      LnLenTail2VC ctx strict (ctx.contracts strict) (A :: lnPost8) := by
  obtain ⟨A, hAe, hAl, hA⟩ := hsub
  refine ⟨A, hAe, hAl, ?_⟩
  intro rv sf sv s n kp rest rv' sv' cv s' cnt tb toff hK hlx hno hh hm hb0 hn hlc htb hct
    hc' hhere hag hhv hblk _ hbits hent
  have hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  have hh' := tl_head_regs hh hmr hc' hblk hag.1 hag.2.2.2.2.1 hhv hag.2.2.2.2.2.2.1
  have hct' : CodeTableValid ctx.prog.tags s'.mem (.ptr tb toff) sf.lenbits.toNat cnt false :=
    CodeTableValid.congr_block rfl (hblk tb htb) hct
  have hn' : strict = true → ifMeas ctx s' ≤ n := fun hs => by
    have := hn hs
    rw [hh.core.ifMeas_eq'] at this
    rw [hc'.ifMeas_eq', hag.2.2.2.2.2.2.1]
    have he : 8 * rv'.have_ + rv'.bits = 8 * rv.have_ + rv.bits := hag.2.2.2.2.2.2.2.2
    unfold ifMeasOf ifProg at this ⊢
    rw [he]
    exact this
  have hRl : ∀ lbl, AnnStmt.annHasLabelList lbl rest = false := fun lbl => by
    have := hno lbl
    rw [List.cons_append, ln_post8_append] at this
    unfold lnPostList at this
    simp only [AnnStmt.annHasLabelList, hAl, Bool.false_or, Bool.or_eq_false_iff] at this
    exact this.2.2.2.2.2.2.2.2
  have hno2 : ∀ lbl, AnnStmt.annHasLabelList lbl (lnPost8 ++ rest) = false := fun lbl => by
    have := hno lbl
    rw [List.cons_append] at this
    simpa only [AnnStmt.annHasLabelList, hAl, Bool.false_or] using this
  rw [List.cons_append]
  refine if_seq1 (fun s2 => ∃ (rv2 : IfRegs) (B2 : BitVec 32) (sv2 : IfStkVals) (cv2 : CodeVal),
      IfCore ctx rv2 { sf with back := B2 } sv2 s2 ∧ sv2.here = some cv2 ∧ cv2.bits.toNat ≤ rv2.bits ∧
      1 ≤ cv2.bits.toNat ∧
      LnLenFinal cv2 ∧ sf.back.toInt ≤ B2.toInt ∧ B2.toInt + cv2.bits.toNat ≤ sf.back.toInt + 15 ∧
      rv2.ret = rv'.ret ∧ rv2.out = rv'.out ∧ rv2.left = rv'.left ∧ rv2.have_ ≤ rv'.have_ ∧
      8 * rv2.have_ + rv2.bits ≤ 8 * rv'.have_ + rv'.bits ∧
      (∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.hereBid → b ≠ ctx.lastBid → s2.mem.blocks b = s'.mem.blocks b) ∧
      DxFrT ctx s'.mem s2.mem ∧ s2.os = s'.os)
    hAl hno2 ?_ ?_
  · refine hA rv' sf sv' s' _ cv sf.lenbits.toNat cnt tb toff hh' hm hb0 hhere hbits hlc rfl hct' hent
      (fun s'' hp => hK.2 s'' hp) (fun rv2 B2 sv2 cv2 s2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
        ⟨rv2, B2, sv2, cv2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩)
  · rintro s2 ⟨rv2, B2, sv2, cv2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩
    rw [ln_post8_append]
    exact ln_len_post hg50 hK hRl hlx hh' hm hn' (by rw [hb0]; rfl) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      h13 h14

end Zlib.Proof.InflateMain.Len
