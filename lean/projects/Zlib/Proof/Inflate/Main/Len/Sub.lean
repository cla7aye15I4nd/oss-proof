import Zlib.Proof.Inflate.Main.Len.TailG
import Zlib.Proof.Inflate.Main.Tbl.SubLoop
import Zlib.Proof.Infback.Modes.Len.Len14

/-!
# `Zlib.Proof.InflateMainLenSub` — LEN item 134 (`LnLenSubVC`)

`if (here.op && (here.op & 0xf0) == 0) { last = here; for (;;) { … } DROPBITS(last.bits);
state->back += last.bits; }` from the generic `Tbl.tl_vc_link_block` on `lencode` / `lenbits`.
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl Zlib.Proof.InflateMain.Dx
open Zlib.Proof.Infback (CodeVal)

set_option maxRecDepth 200000

def lnLenSubCond : CExpr :=
  .logAnd (.member (.var "here") "op")
    (.binary .eq (.paren (.binary .bitAnd (.member (.var "here") "op") (.lit 240 .i32 .none .hex)))
      (.lit 0))

def lnSubA (ctx : IfCtx) (strict : Bool) : AnnStmt :=
  .ifStmt lnLenSubCond (tlLinkBlock ctx strict "lencode") none

theorem ln_erase_subA (ctx : IfCtx) (strict : Bool) : (lnSubA ctx strict).erase = lnItem134 := rfl

theorem ln_subA_nolbl (ctx : IfCtx) (strict : Bool) :
    ∀ lbl, AnnStmt.annHasLabel lbl (lnSubA ctx strict) = false := fun _ => rfl

/-- `if (here.op && (here.op & 0xf0) == 0) A` -/
theorem ln_vc_len_sub_if {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    {A : AnnStmt}
    (hc : IfCore ctx rv sf sv s) (hhere : sv.here = some cv)
    (hA : cv.op.toNat ≠ 0 → cv.op.toNat &&& 240 = 0 →
      vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s A)
    (hB : (cv.op.toNat = 0 ∨ cv.op.toNat &&& 240 ≠ 0) → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt lnLenSubCond A none) := by
  obtain ⟨_, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨hr0, _, _⟩ := hcv cv hhere
  have hop : cv.op.toNat < 256 := cv.op.isLt
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_ifStmt_none_mk]
  unfold lnLenSubCond
  rw [vcExprR_logAnd_mk]
  refine tl_read_here hc (tl_fl_code ctx).1 hr0 (fun _ hp => by cases hp) ?_
  unfold vcBranch vcTruthy
  try dsimp only
  have hop0 : cv.op = 0 ↔ cv.op.toNat = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have hne' : cv.op.toNat ≠ 0 := fun h => hne (hop0.mpr h)
    rw [vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk]
    refine tl_read_here hc (tl_fl_code ctx).1 hr0 (fun _ hp => by cases hp) ?_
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
      try dsimp only
      exact ⟨fun _ => ⟨fun _ => hA hne' h240, fun h => (h (by decide)).elim⟩,
        fun h => (h (by decide)).elim⟩
    · simp only [h240, ↓reduceIte]
      try dsimp only
      exact ⟨fun h => (h rfl).elim, fun _ => ⟨fun h => (h rfl).elim, fun _ => hB (Or.inr h240)⟩⟩
  · have h0 : cv.op.toNat = 0 := hop0.mp (Classical.byContradiction heq)
    exact ⟨fun h => (h rfl).elim, fun _ => hB (Or.inl h0)⟩

theorem ln_lt16_and240 : ∀ x, x < 16 → x &&& 240 = 0 := by decide
theorem ln_and240 : ∀ x, x < 256 → x &&& 240 = 0 → x &&& 16 = 0 ∧ x &&& 64 = 0 := by decide

/-- `lencode` is not the `last` cell's block. -/
theorem ln_len_table_last {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {tb : BlockId} {toff : Int64}
    (hh : IfHead ctx rv sf sv s) (hlc : sf.lencode = .ptr tb toff) : tb ≠ ctx.lastBid := by
  have hc := hh.core
  have hne_mIn : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.lastBid := fun b hb he => by
    subst he; rw [ctx.hstk_abs.2.1] at hb; cases hb
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have rLC0 := tl_readField_st hc.state_at (fld := "lencode") (get := fun sf => sf.lencode)
    (by zlib_schema_field_tac) (by simp [ifFieldTable])
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcodes, _⟩ := hh.inv
  obtain ⟨lc', dc', hLC', _, hcds⟩ := hcodes
  rw [rLC0] at hLC'; injection hLC' with hLC'; subst hLC'
  rcases hcds with ⟨hl, _⟩ | ⟨b_lf, blk_lf, _, _, _, hm_lf, hk_lf, _, hl, _⟩
  · rw [hl] at hlc; injection hlc with hlc; subst hlc
    exact hne_mIn _ (by rw [hstb0]; rfl)
  · rw [hl] at hlc; injection hlc with hlc; subst hlc
    intro he; subst he
    obtain ⟨_, _, ⟨⟨lblk, hlb, _, _, _, lkind, _⟩, _⟩⟩ := hc.stk_at
    rw [hlb] at hm_lf; cases hm_lf; rw [lkind] at hk_lf; cases hk_lf

theorem ln_len_sub {ctx : IfCtx} {strict : Bool} : LnLenSubVC ctx strict := by
  refine ⟨lnSubA ctx strict, ln_erase_subA ctx strict, ln_subA_nolbl ctx strict, ?_⟩
  intro rv sf sv s k cv R cnt tb toff hh hm hb0 hhere hbits hlc hR hct hent hg hk
  have hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  have hc := hh.core
  have hop256 : cv.op.toNat < 256 := cv.op.isLt
  have hback0 : sf.back.toInt = 0 := by rw [hb0]; rfl
  unfold lnSubA
  refine ln_vc_len_sub_if hc hhere (fun hne h240 => ?_) (fun hnot => ?_)
  · -- taken: a link root entry
    obtain ⟨h16, h64⟩ := ln_and240 _ hop256 h240
    obtain ⟨hb1, hb15, _, hbody⟩ := hent
    have h16' : ¬ (cv.op.toNat &&& 16 ≠ 0) := fun h => h h16
    simp only [h16', ↓reduceIte] at hbody
    have hl : cv.op.toNat &&& 64 = 0 ∧ cv.op.toNat ≠ 0 := ⟨h64, hne⟩
    simp only [hl, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hbody
    obtain ⟨_, _, hbR, hopR, hpow, hcntv⟩ := hbody
    have hcnt2 : cv.val.toNat + 2 ^ cv.op.toNat ≤ cnt := by
      rw [Nat.shiftLeft_eq, Nat.one_mul] at hcntv; exact hcntv
    have hrd_lc : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid
        (Int64.ofInt ((0 : Int64).toInt + ((120 : Nat) : Int))) (.ptr codeConstTy) = some (.ptr tb toff) := by
      rw [← hlc]; exact hc.state_at (120, 8, .ptr codeConstTy, fun sf => sf.lencode) (by simp [ifFieldTable])
    have htb : tb ≠ ctx.hereBid := by
      obtain ⟨tb', toff', _, hlc', htb', _⟩ := ln_len_table hh (by omega)
      rw [hlc] at hlc'; injection hlc' with e _; subst e; exact htb'
    refine tl_vc_link_block hh hmr hhere hbits
      (tl_fl_ptr ctx "lencode" 120 codeConstTy (by zlib_schema_field_tac)) hrd_lc htb
      (ln_len_table_last hh hlc) hct hbR (by omega) hpow hcnt2 (by omega) (by omega) hg
      (fun rv' sv' cv' s' hc' hhere' hbits' hent' hret hout hleft hhv hprog hblk hm' hos => ?_)
    obtain ⟨m', hm'b, hmut'⟩ := hm'
    have hBv := tlBackAddU8_toInt (b := sf.back) (w := cv.bits) (by omega) (by omega)
    obtain ⟨hc1, hc15, hcR, hcbody⟩ := hent'
    simp only [Bool.false_eq_true, ↓reduceIte] at hcR
    have hfin : LnLenFinal cv' := by
      by_cases h16c : cv'.op.toNat &&& 16 ≠ 0
      · simp only [h16c, ne_eq, not_false_eq_true, ↓reduceIte] at hcbody
        obtain ⟨hx, _, hv3, hv258⟩ := hcbody
        exact Or.inr (Or.inl ⟨h16c, by simpa using hx, by simpa using hv3, by simpa using hv258⟩)
      · simp only [h16c, ↓reduceIte] at hcbody
        by_cases hlc2 : cv'.op.toNat &&& 64 = 0 ∧ cv'.op.toNat ≠ 0
        · simp only [hlc2, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hcbody
          exact absurd hcbody.1 (by decide)
        · simp only [hlc2, ↓reduceIte] at hcbody
          rcases hcbody with ⟨h0, _, _⟩ | h64'
          · exact Or.inl h0
          · exact Or.inr (Or.inr (Or.inr h64'))
    refine hk rv' (tlBackAddU8 sf.back cv.bits) sv' cv' s' hc' hhere' hbits' hc1 hfin
      (by omega) (by omega) hret hout hleft hhv (by omega)
      (fun b hbs hbh hbl => by rw [hblk b hbh hbl hbs])
      ((DxFrT.of_blocks (m := s.mem) (m' := m') (fun b h1 h2 _ => hm'b b h1 h2)).trans
        (DxFrT.of_mut_st hmut' (Or.inr (by decide)))) hos
  · -- not taken: a final root entry
    obtain ⟨hb1, hb15, _, hbody⟩ := hent
    have hfin : LnLenFinal cv := by
      by_cases h16c : cv.op.toNat &&& 16 ≠ 0
      · simp only [h16c, ne_eq, not_false_eq_true, ↓reduceIte] at hbody
        obtain ⟨hx, _, hv3, hv258⟩ := hbody
        exact Or.inr (Or.inl ⟨h16c, by simpa using hx, by simpa using hv3, by simpa using hv258⟩)
      · simp only [h16c, ↓reduceIte] at hbody
        by_cases hlc2 : cv.op.toNat &&& 64 = 0 ∧ cv.op.toNat ≠ 0
        · simp only [hlc2, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hbody
          obtain ⟨_, _, _, hopR, _, _⟩ := hbody
          rcases hnot with h0 | h240
          · exact absurd h0 hlc2.2
          · exact absurd (ln_lt16_and240 _ (by omega)) h240
        · simp only [hlc2, ↓reduceIte] at hbody
          rcases hbody with ⟨h0, _, _⟩ | h64'
          · exact Or.inl h0
          · exact Or.inr (Or.inr (Or.inr h64'))
    exact hk rv sf.back sv cv s hc hhere hbits hb1 hfin (Int.le_refl _) (by omega) rfl rfl rfl
      (Nat.le_refl _) (Nat.le_refl _) (fun _ _ _ _ => rfl) (DxFrT.refl ctx _) rfl

end Zlib.Proof.InflateMain.Len
