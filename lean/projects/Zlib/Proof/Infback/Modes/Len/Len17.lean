import Zlib.Proof.Infback.Modes.Len.Len16

/-!
# `Zlib.Proof.InfbackModesLen17` — `last = here;`, `last.fld` reads, and the subtable index
expression `last.val + (BITS(last.bits + last.op) >> last.bits)`
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem ib_read_last {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {fld : String} {off : Nat} {ik : IntKind}
    {v : BitVec ik.bits}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IbCore ctx strict rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags codeCTy fld = some (off, .int ik))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.lastBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.int ik) = some (.int ik v))
    (hmh : ∀ p ∈ mh, p.1 ≠ ctx.lastBid)
    (hK : K (.int ik v) (.int ik) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh (.member (.var "last") fld) K := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  obtain ⟨_, _, _, ⟨⟨lblk, hlb, _⟩, _⟩⟩ := hc.stk_at
  rw [vcExprR_member_mk, vcExprL_var_mk]
  refine ⟨rfl, ?_⟩
  have hlu : ctx.stkEnv.lookup "last" = some (ctx.lastBid, codeCTy) := rfl
  rw [hlu]
  try dsimp only
  rw [hfl]
  try dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  dsimp only at hrd
  rw [hrd]
  exact ⟨rfl, ⟨lblk, hlb⟩, fun p hp => Or.inl (hmh p hp), hK⟩

/-- `last = here;` -/
theorem vc_last_assign {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    (hc : IbCore ctx strict rv sf sv s) (hhere : sv.here = some cv)
    (hk : ∀ s', IbCore ctx strict rv sf { sv with last := some cv } s' → s'.os = s.os →
      (∀ b, b ≠ ctx.lastBid → s'.mem.blocks b = s.mem.blocks b) → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "last") (.var "here"))) := by
  obtain ⟨⟨nblk, hnb, hn1, hn2, hn3, hn4, hn5⟩, hrdn, hereC, hlastC⟩ := hc.stk_at
  have hereC' := hereC
  obtain ⟨⟨hblk, hhb, hhsz, _⟩, hcv⟩ := hereC'
  obtain ⟨hr0, hr1, hr2⟩ := hcv cv hhere
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_l : (mkIbRegs ctx rv).lookup "last" = none := rfl
  rw [hlu_l, vcDiscardAssignVarCont_none, vcExprL_var_mk, hlu_l]
  refine ⟨rfl, ?_⟩
  have hlu_ls : ctx.stkEnv.lookup "last" = some (ctx.lastBid, codeCTy) := rfl
  rw [hlu_ls]
  try dsimp only
  have hagg : isAggTy codeCTy = true := rfl
  simp only [hagg, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  rw [vcExprAgg_var_mk]
  refine ⟨rfl, ?_⟩
  have hlu_hs : ctx.stkEnv.lookup "here" = some (ctx.hereBid, codeCTy) := rfl
  rw [hlu_hs]
  try dsimp only
  have hin4 : Mem.inBounds hblk 0 4 = true := by
    rw [inBounds_iff]; exact ⟨by decide, by rw [hhsz]; decide⟩
  obtain ⟨bs, m', hrbs, hbsl, hwr, hmut, hcell⟩ := copy_code4_to_stack (cv := cv) hhb hin4 hr0 hr1 hr2 hlastC
  unfold vcReadAggPlace
  simp only [sizeofTy_codeCTy]
  refine ⟨rfl, ⟨hblk, hhb⟩, (fun _ hp => by cases hp), ?_⟩
  rw [hrbs]
  try dsimp only
  unfold vcWriteAggPlace
  obtain ⟨⟨lblk, hlb, _⟩, _⟩ := hlastC
  simp only [sizeofTy_codeCTy]
  refine ⟨rfl, ⟨lblk, hlb⟩, (fun _ hp => by cases hp), hbsl, ?_⟩
  rw [hwr]
  try dsimp only
  obtain ⟨_, hn_ne_l, hh_ne_l⟩ := ctx.hstk_nd
  have hsv' : IbStkAt ctx m' { sv with last := some cv } :=
    ⟨⟨nblk, (hmut.2.1 _ hn_ne_l).trans hnb, hn1, hn2, hn3, hn4, hn5⟩,
     (readVal_eq_of_blocks_eq _ (hmut.2.1 _ hn_ne_l) _ _).trans hrdn,
     hereC.congr_block (hmut.2.1 _ hh_ne_l), hcell⟩
  have hc' := hc.step_stk_mut rv (by simp [IbCtx.stkBlks]) hmut hsv'
    (hc.in_buf.congr_blocks (fun ib _ _ _ h4 _ _ => hmut.2.1 ib (fun h => h4 (h ▸ by simp [IbCtx.stkBlks]))))
    hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty hc.bits_le hc.hold_lt hc.have_lt hc.win_ok
  exact hk _ hc' rfl (fun b hb => hmut.2.1 b hb)

end Zlib.Proof.Infback
