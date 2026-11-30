import Zlib.Proof.Inflate.Main.Tbl.Sub1

/-!
# `Zlib.Proof.InflateMainTblSub2` — `here = state->lcf[last.val + (BITS(last.bits + last.op) >> last.bits)];`
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt subIdx subIdx_lt)

set_option maxRecDepth 200000

def tlSubIdxE : CExpr :=
  .binary .add (.member (.var "last") "val")
    (.paren (.binary .shr
      (ifBitsE (.paren (.binary .add (.member (.var "last") "bits") (.member (.var "last") "op"))))
      (.member (.var "last") "bits")))

theorem tl_sub_index_expr {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {lv : CodeVal}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IfCore ctx rv sf sv s) (hlast : sv.last = some lv)
    (hL : lv.bits.toNat + lv.op.toNat ≤ 15)
    (hK : K (.int .u32 (BitVec.ofNat 32 (lv.val.toNat + subIdx lv.bits.toNat lv.op.toNat rv.hold)))
      (.int .u32) s [] []) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s [] [] tlSubIdxE K := by
  obtain ⟨_, _, ⟨_, hlcv⟩⟩ := hc.stk_at
  obtain ⟨hl0, hl1, hl2⟩ := hlcv lv hlast
  have hh64 := hc.hold64
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold tlSubIdxE
  rw [vcExprR_binary_mk]
  refine tl_read_last hc (tl_fl_code ctx).2.2 hl2 (fun _ hp => by cases hp) ?_
  try dsimp only
  rw [vcExprR_paren_mk, vcExprR_binary_mk]
  unfold ifBitsE
  refine vc_bits_reg (ctx := ctx) (n := lv.bits.toNat + lv.op.toNat) (ik := .i32)
    (nbv := BitVec.ofNat 32 (lv.bits.toNat + lv.op.toNat)) rfl hh64 (by omega)
    (Zlib.Proof.Infback.ib_i32_ofNat_num _ (by omega)) (by simp) (fun K' hK' => ?_) ?_
  · rw [vcExprR_paren_mk, vcExprR_binary_mk]
    refine tl_read_last hc (tl_fl_code ctx).2.1 hl1 (fun _ hp => by cases hp) ?_
    try dsimp only
    refine tl_read_last hc (tl_fl_code ctx).1 hl0 (fun _ hp => by cases hp) ?_
    try dsimp only
    exact Zlib.Proof.Infback.vcBinary_add_u8_u8 _ _ hK'
  · refine tl_read_last hc (tl_fl_code ctx).2.1 hl1 (fun _ hp => by cases hp) ?_
    try dsimp only
    have hmlt : rv.hold % 2 ^ (lv.bits.toNat + lv.op.toNat) < 2 ^ 32 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
    refine Zlib.Proof.Infback.vcBinary_shr_u32_u8 _ hmlt _ (by show lv.bits.toNat < 32; omega) ?_
    try dsimp only
    have hsl : subIdx lv.bits.toNat lv.op.toNat rv.hold < 2 ^ 31 :=
      Nat.lt_of_lt_of_le (subIdx_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by omega))
    exact Zlib.Proof.Infback.vcBinary_add_u16_u32 _ _ hsl hK

def tlSubHereAssign (lcf : String) : AnnStmt :=
  .expr (.assign .eq (.var "here") (.index (.arrow (.var "state") lcf) tlSubIdxE))

theorem tl_vc_sub_here_assign {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {lcf : String} {lcoff : Nat} {tb : BlockId} {toff : Int64} {R cnt : Nat}
    {isDist : Bool} {lv : CodeVal}
    (hc : IfCore ctx rv sf sv s)
    (hfl_lc : fieldLayout? ctx.prog.tags (.structTy "inflate_state") lcf = some (lcoff, .ptr codeConstTy))
    (hrd_lc : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid
      (Int64.ofInt ((0 : Int64).toInt + (lcoff : Nat))) (.ptr codeConstTy) = some (.ptr tb toff))
    (hct : CodeTableValid ctx.prog.tags s.mem (.ptr tb toff) R cnt isDist)
    (hlast : sv.last = some lv) (hLop : lv.bits.toNat + lv.op.toNat ≤ 15)
    (hpowv : 2 ^ R ≤ lv.val.toNat) (hcntv : lv.val.toNat + 2 ^ lv.op.toNat ≤ cnt)
    (hk : ∀ (cv : CodeVal) s', IfCore ctx rv sf { sv with here := some cv } s' → s'.os = s.os →
      MemMutRange s.mem s'.mem ctx.hereBid 0 4 →
      CodeSlotEntryValid false isDist cnt R cv.op.toNat cv.bits.toNat cv.val.toNat →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (tlSubHereAssign lcf) := by
  obtain ⟨hR1, hR15, hpow, hcnt, b, off, blk, hp, hb, hin, hal, _⟩ := id hct
  injection hp with e1 e2
  subst e1 e2
  obtain ⟨hoff0, hoffsz⟩ := inBounds_iff.mp hin
  have hsz := blk.sizeLt; rw [ptrDiffLimit_val] at hsz
  have hh64 := hc.hold64
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold tlSubHereAssign
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_h : (mkIfRegs ctx rv).lookup "here" = none := rfl
  rw [hlu_h, vcDiscardAssignVarCont_none, vcExprL_var_mk, hlu_h]
  refine ⟨rfl, ?_⟩
  have hlu_hs : ctx.stkEnv.lookup "here" = some (ctx.hereBid, codeCTy) := rfl
  rw [hlu_hs]
  try dsimp only
  have hagg : isAggTy codeCTy = true := rfl
  simp only [hagg, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  rw [vcExprAgg_index_mk]
  refine tl_read_state_ptrf hc hfl_lc hrd_lc (by simp) rfl ?_
  refine tl_sub_index_expr hc hlast hLop ?_
  dsimp only [CTy.decay, CTy.unqual]
  have hsi := subIdx_lt lv.bits.toNat lv.op.toNat rv.hold
  have hidxc : lv.val.toNat + subIdx lv.bits.toNat lv.op.toNat rv.hold < cnt := by omega
  have hidx32 : lv.val.toNat + subIdx lv.bits.toNat lv.op.toNat rv.hold < 2 ^ 32 := by omega
  have hva : Sem.valAsInt? (.int .u32 (BitVec.ofNat 32 (lv.val.toNat + subIdx lv.bits.toNat lv.op.toNat rv.hold))) =
      some (.u32, ((lv.val.toNat + subIdx lv.bits.toNat lv.op.toNat rv.hold : Nat) : Int)) := by
    simp only [Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq, true_and]
    change ((BitVec.ofNat 32 (lv.val.toNat + subIdx lv.bits.toNat lv.op.toNat rv.hold)).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx32]
  erw [hva]
  try dsimp only
  rw [Zlib.Proof.Infback.ib_evalPtrAdd_code hb hoff0 (by omega)]
  try dsimp only
  obtain ⟨tb2, off2, op, bits, val, hp2, hro, hrb, hrv, hop, hbits, hval, hslot⟩ := hct.readSlot hidxc
  injection hp2 with h1 h2
  subst h1 h2
  have hso : Int64.ofInt (toff.toInt + ((lv.val.toNat + subIdx lv.bits.toNat lv.op.toNat rv.hold : Nat) : Int) * 4) =
      Int64.ofInt (toff.toInt + 4 * ((lv.val.toNat + subIdx lv.bits.toNat lv.op.toNat rv.hold : Nat) : Int)) := by rw [Int.mul_comm]
  rw [hso]
  have hsoi : (Int64.ofInt (toff.toInt + 4 * ((lv.val.toNat + subIdx lv.bits.toNat lv.op.toNat rv.hold : Nat) : Int))).toInt =
      toff.toInt + 4 * ((lv.val.toNat + subIdx lv.bits.toNat lv.op.toNat rv.hold : Nat) : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  let cv : CodeVal := ⟨BitVec.ofNat 8 op, BitVec.ofNat 8 bits, BitVec.ofNat 16 val⟩
  have hin4 : Mem.inBounds blk (Int64.ofInt (toff.toInt + 4 * ((lv.val.toNat + subIdx lv.bits.toNat lv.op.toNat rv.hold : Nat) : Int))) 4 = true := by
    rw [inBounds_iff, hsoi]; refine ⟨by omega, ?_⟩; omega
  obtain ⟨_, hereC, _⟩ := hc.stk_at
  obtain ⟨bs, m', hrbs, hbsl, hwr, hmut, hcell⟩ := Zlib.Proof.Infback.copy_code4_to_stack (cv := cv) hb hin4 hro
    (by rw [hsoi]; exact hrb) (by rw [hsoi]; exact hrv) hereC
  unfold vcReadAggPlace
  have hszc : sizeofTy ctx.prog.tags codeConstTy = 4 := by
    rw [← sizeofTy_unqual, show codeConstTy.unqual = codeCTy.unqual from rfl, sizeofTy_unqual]
    exact sizeofTy_codeCTy _
  simp only [hszc]
  refine ⟨rfl, ⟨blk, hb⟩, (fun _ hp => by cases hp), ?_⟩
  rw [hrbs]
  try dsimp only
  unfold vcWriteAggPlace
  obtain ⟨⟨hblk, hhb, _⟩, _⟩ := hereC
  simp only [sizeofTy_codeCTy]
  refine ⟨rfl, ⟨hblk, hhb⟩, (fun _ hp => by cases hp), hbsl, ?_⟩
  rw [hwr]
  try dsimp only
  have hc' := tl_core_step_here hc hmut hcell
  have hb1 : (BitVec.ofNat 8 bits).toNat = bits := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits]
  have ho1 : (BitVec.ofNat 8 op).toNat = op := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hop]
  have hv1 : (BitVec.ofNat 16 val).toNat = val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval]
  have hroot : decide (lv.val.toNat + subIdx lv.bits.toNat lv.op.toNat rv.hold < 2 ^ R) = false :=
    decide_eq_false (by omega)
  rw [hroot] at hslot
  refine hk cv _ hc' rfl hmut ?_
  show CodeSlotEntryValid false isDist cnt R (BitVec.ofNat 8 op).toNat (BitVec.ofNat 8 bits).toNat
    (BitVec.ofNat 16 val).toNat
  rw [hb1, ho1, hv1]; exact hslot

end Zlib.Proof.InflateMain.Tbl
