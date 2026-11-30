import Zlib.Proof.Inflate.Main.Len.TailA

/-!
# `Zlib.Proof.InflateMainLenTailB` — LEN item 133 (the first-level decode loop)

`ln_len_table`: in modes 16199..16205 `lencode` is a valid table of root `lenbits` not in the
`here` cell's block.  `ln_len_tail_b`: `LnLenTail1VC` for `tlRootLoop … "lencode" "lenbits" :: tail2`
from the open rest `LnLenTail2VC` (items 134..142 from the loop exit, `here` a valid root entry).
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl
open Zlib.Proof.Infback (CodeVal)

set_option maxRecDepth 200000

theorem ln_len_table {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hh : IfHead ctx rv sf sv s) (hmr : 16199 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205) :
    ∃ tb toff cnt, sf.lencode = .ptr tb toff ∧ tb ≠ ctx.hereBid ∧ sf.lenbits.toNat ≤ 10 ∧
      CodeTableValid ctx.prog.tags s.mem (.ptr tb toff) sf.lenbits.toNat cnt false := by
  have hc := hh.core
  have hne_mIn : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.hereBid := fun b hb he => by
    subst he; rw [ctx.hstk_abs.1] at hb; cases hb
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have rLC0 := tl_readField_st hc.state_at (fld := "lencode") (get := fun sf => sf.lencode)
    (by zlib_schema_field_tac) (by simp [ifFieldTable])
  have rLB0 := IfStateAt.readNat_u32 hc.state_at (fld := "lenbits") (off := 136) (get := fun sf => sf.lenbits)
    (by simp [ifFieldTable]) (by zlib_schema_field_tac)
  obtain ⟨lc, _, lb, _, _, _, _, _, _, hLC, _, hLB, _, _, _, _, _, _, hlb, _,
    ⟨lcnt, hlct, _⟩, _⟩ := (tlModeCl_of_inv hh.inv _ hc.readNat_mode).2.2 hmr
  rw [rLC0] at hLC; injection hLC with hLC; subst hLC
  rw [rLB0] at hLB; injection hLB with hLB; subst hLB
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcodes, _⟩ := hh.inv
  obtain ⟨lc', dc', hLC', _, hcds⟩ := hcodes
  rw [rLC0] at hLC'; injection hLC' with hLC'; subst hLC'
  rcases hcds with ⟨hl, _⟩ | ⟨b_lf, blk_lf, _, _, _, hm_lf, hk_lf, _, hl, _⟩
  · rw [hl] at hlct ⊢
    exact ⟨_, _, lcnt, rfl, hne_mIn _ (by rw [hstb0]; rfl), hlb, hlct⟩
  · rw [hl] at hlct ⊢
    refine ⟨b_lf, 0, lcnt, rfl, fun he => ?_, hlb, hlct⟩
    subst he
    obtain ⟨_, ⟨⟨hblk', hhb, _, _, _, hkind, _⟩, _⟩, _⟩ := hc.stk_at
    rw [hhb] at hm_lf; cases hm_lf; rw [hkind] at hk_lf; cases hk_lf

/-- **Open** (hand-off): LEN items 134..142 from the first-level loop exit, then LENEXT. -/
def LnLenTail2VC (ctx : IfCtx) (strict : Bool) (contracts : ContractEnv) (tail2 : List AnnStmt) : Prop :=
  ∀ rv sf sv s (n : Nat) (kp : ContPost) (rest : List AnnStmt) rv' sv' (cv : CodeVal) s' (cnt : Nat)
    (tb : BlockId) (toff : Int64),
    IfStepK ctx strict n kp → LnLenextStep ctx strict contracts n kp rest →
    (∀ lbl, AnnStmt.annHasLabelList lbl (tail2 ++ rest) = false) → IfHead ctx rv sf sv s →
    sf.mode.toNat = 16200 → sf.back = 0 → (strict = true → ifMeas ctx s ≤ n) →
    sf.lencode = .ptr tb toff → tb ≠ ctx.hereBid →
    CodeTableValid ctx.prog.tags s.mem (.ptr tb toff) sf.lenbits.toNat cnt false →
    IfCore ctx rv' sf sv' s' → sv'.here = some cv → NbAgree rv rv' → rv'.have_ ≤ rv.have_ →
    (∀ b, b ≠ ctx.hereBid → s'.mem.blocks b = s.mem.blocks b) → s'.os = s.os →
    cv.bits.toNat ≤ rv'.bits →
    CodeSlotEntryValid true false cnt sf.lenbits.toNat cv.op.toNat cv.bits.toNat cv.val.toNat →
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) kp s' (tail2 ++ rest)

theorem ln_erase_tail_b {ctx : IfCtx} {strict : Bool} {tail2 : List AnnStmt}
    (h2 : AnnStmt.eraseList tail2 = (ifSwitchList.drop 134).take 9) :
    AnnStmt.eraseList (tlRootLoop ctx strict "lencode" "lenbits" :: tail2) = (ifSwitchList.drop 133).take 10 := by
  rw [AnnStmt.eraseList_cons, h2]; rfl

theorem ln_len_tail_b {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv} {tail2 : List AnnStmt}
    (h2 : LnLenTail2VC ctx strict contracts tail2) :
    LnLenTail1VC ctx strict contracts (tlRootLoop ctx strict "lencode" "lenbits" :: tail2) := by
  intro rv sf sv s n kp rest hK hlx hno hh hm hb0 hn
  have hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  obtain ⟨tb, toff, cnt, hlc, htb, _, hct⟩ := ln_len_table hh (by omega)
  have hc := hh.core
  have hrd_lc : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid
      (Int64.ofInt ((0 : Int64).toInt + ((120 : Nat) : Int))) (.ptr codeConstTy) = some (.ptr tb toff) := by
    rw [← hlc]; exact hc.state_at (120, 8, .ptr codeConstTy, fun sf => sf.lencode) (by simp [ifFieldTable])
  have hrd_lb : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid
      (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 sf.lenbits.toNat)) := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hc.state_at (136, 4, .int .u32, fun sf => .int .u32 sf.lenbits) (by simp [ifFieldTable])
  have hno2 : ∀ lbl, AnnStmt.annHasLabelList lbl (tail2 ++ rest) = false := fun lbl => by
    have := hno lbl
    rw [List.cons_append] at this
    revert this
    show (AnnStmt.annHasLabel lbl (tlRootLoop ctx strict "lencode" "lenbits") ||
      AnnStmt.annHasLabelList lbl (tail2 ++ rest)) = false → _
    intro h; simp only [Bool.or_eq_false_iff] at h; exact h.2
  rw [List.cons_append, show tlRootLoop ctx strict "lencode" "lenbits" :: (tail2 ++ rest) =
    [tlRootLoop ctx strict "lencode" "lenbits"] ++ (tail2 ++ rest) from rfl]
  refine vcStmtListGen_append (J := fun s' => ∃ (rv' : IfRegs) (sv' : IfStkVals) (cv : CodeVal), IfCore ctx rv' sf sv' s' ∧
      sv'.here = some cv ∧ NbAgree rv rv' ∧ rv'.have_ ≤ rv.have_ ∧
      (∀ b, b ≠ ctx.hereBid → s'.mem.blocks b = s.mem.blocks b) ∧ s'.os = s.os ∧
      cv.bits.toNat ≤ rv'.bits ∧
      CodeSlotEntryValid true false cnt sf.lenbits.toNat cv.op.toNat cv.bits.toNat cv.val.toNat)
    (fun lbl => by
      have := hno lbl
      rw [List.cons_append] at this
      revert this
      show (AnnStmt.annHasLabel lbl (tlRootLoop ctx strict "lencode" "lenbits") ||
        AnnStmt.annHasLabelList lbl (tail2 ++ rest)) = false →
          (AnnStmt.annHasLabel lbl (tlRootLoop ctx strict "lencode" "lenbits") || false) = false
      intro h; simp only [Bool.or_eq_false_iff] at h ⊢; exact ⟨h.1, trivial⟩) hno2 ?_ ?_
  · rcases s with ⟨regs, stk, m, os⟩
    rw [vcStmtListGen_singleton_mk]
    exact tl_vc_root_loop hh hmr (tl_fl_ptr ctx "lencode" 120 codeConstTy (by zlib_schema_field_tac))
      hrd_lc (if_fl_u32 ctx "lenbits" 136 (by zlib_schema_field_tac)) hrd_lb (Nat.le_refl _) htb hct
      (fun s' hp => hK.2 s' hp) (fun rv' sv' cv s' hc' hhere hag hhv hblk hos hbits hent =>
        ⟨rv', sv', cv, hc', hhere, hag, hhv, hblk, hos, hbits, hent⟩)
  · rintro s' ⟨rv', sv', cv, hc', hhere, hag, hhv, hblk, hos, hbits, hent⟩
    exact h2 rv sf sv s n kp rest rv' sv' cv s' cnt tb toff hK hlx hno2 hh hm hb0 hn hlc htb hct hc' hhere hag hhv hblk hos hbits hent

end Zlib.Proof.InflateMain.Len
