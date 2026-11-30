import Zlib.Proof.Inflate.Main.Tbl.Here
import Zlib.Proof.Infback.Modes.Len.Len19

/-!
# `Zlib.Proof.InflateMainTblSub1` — the `last` stack cell; the sub-table index read

* `tl_core_step_last`, `tl_read_last`, `tl_vc_last_assign` (`last = here;`);
* `tlSubHereAssign lcf`, `tl_vc_sub_here_assign`: `here = state->lcf[last.val + (BITS(last.bits +
  last.op) >> last.bits)];` for any table valid with root `R` and a link entry `last`
  (ports of `InfbackModesLen17..19` over `CodeTableValid`).
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt subIdx subIdx_lt)

set_option maxRecDepth 200000

theorem tl_core_step_last {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} {m' : Mem} {cv : CodeVal}
    (hc : IfCore ctx rv sf sv s) (hmut : MemMutRange s.mem m' ctx.lastBid 0 4)
    (hcell : CodeCellAt ctx.prog.tags m' ctx.lastBid (some cv)) :
    IfCore ctx rv sf { sv with last := some cv } { s with mem := m' } := by
  obtain ⟨hn_ne_l, hn_ne_h, hl_ne_h⟩ := ctx.hstk_nd
  have hhere_stk : ctx.lastBid ∈ ctx.stkBlks := by simp [IfCtx.stkBlks]
  have hne_mIn : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.lastBid := fun b hb he => by
    subst he; rw [ctx.hstk_abs.2.1] at hb; cases hb
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have hst_ne : ctx.iw.stBid ≠ ctx.lastBid := hne_mIn _ (by rw [hstb0]; rfl)
  have hsb_ne : ctx.sb ≠ ctx.lastBid := hne_mIn _ (by
    obtain ⟨_, _, sblk, hinj, hsb, _⟩ := ctx.htc0; cases hinj; rw [hsb]; rfl)
  have hsb_eq : m'.blocks ctx.sb = s.mem.blocks ctx.sb := hmut.2.1 _ hsb_ne
  have hst_eq : m'.blocks ctx.iw.stBid = s.mem.blocks ctx.iw.stBid := hmut.2.1 _ hst_ne
  have hforeign : ∀ b, ctx.Foreign b → (s.mem.blocks b).isSome = true →
      m'.blocks b = s.mem.blocks b :=
    fun b hf _ => hmut.2.1 b (fun h => hf.2.2 (h ▸ hhere_stk))
  have hbase : IfBase ctx m' :=
    { st_meta := hc.base.st_meta.congr hst_eq
      win_ne := hc.base.win_ne
      s_state := (readField?_congr_block _ hsb_eq).trans hc.base.s_state
      s_zalloc := (readField?_congr_block _ hsb_eq).trans hc.base.s_zalloc
      s_zfree := (readField?_congr_block _ hsb_eq).trans hc.base.s_zfree
      s_opaque := by
        obtain ⟨op, hop, hop'⟩ := hc.base.s_opaque
        exact ⟨op, (readField?_congr_block _ hsb_eq).trans hop, hop'⟩
      win_blk := fun wb hw => ⟨(hc.base.win_blk wb hw).1,
        (hmut.2.1 wb (hne_mIn _ (hc.base.win_blk wb hw).1)).trans (hc.base.win_blk wb hw).2⟩ }
  obtain ⟨⟨hblk, hhb, hhr⟩, hereC, hlastC⟩ := hc.stk_at
  have hsome : (s.mem.blocks ctx.lastBid).isSome = true := by
    obtain ⟨⟨blk0, hb0, _⟩, _⟩ := hlastC
    rw [hb0]; rfl
  exact
    { regs_eq := hc.regs_eq
      stack_eq := hc.stack_eq
      frame := hc.frame.step_memMutRange (herr := (fun he => absurd he (hc.frame.stk_ne_errno hhere_stk))) hmut hsome (Or.inr (Or.inr (Or.inr (Or.inl hhere_stk))))
      sb_tc := Zlib.Proof.Infback.TypedCell.congr_block hsb_eq hc.sb_tc
      base := hbase
      ret_ty := hc.ret_ty
      len_ty := hc.len_ty
      from_ty := hc.from_ty
      copy_ty := hc.copy_ty
      bits_le := hc.bits_le
      hold_lt := hc.hold_lt
      in_eq := hc.in_eq
      left_le := hc.left_le
      out_le := hc.out_le
      out_lt := hc.out_lt
      in_lt := hc.in_lt
      state_at := hc.state_at.congr_st hst_eq
      stk_at := ⟨⟨hblk, (hmut.2.1 _ (Ne.symm hl_ne_h)).trans hhb, hhr⟩,
        hereC.congr_block (hmut.2.1 _ hn_ne_l), hcell⟩
      in_buf := hc.in_buf.congr hforeign
      out_buf := hc.out_buf.congr hforeign }

theorem tl_read_last {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {fld : String} {off : Nat} {ik : IntKind}
    {v : BitVec ik.bits}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IfCore ctx rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags codeCTy fld = some (off, .int ik))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.lastBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.int ik) = some (.int ik v))
    (hmh : ∀ p ∈ mh, p.1 ≠ ctx.lastBid)
    (hK : K (.int ik v) (.int ik) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh (.member (.var "last") fld) K := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  obtain ⟨_, _, ⟨⟨hblk, hhb, _⟩, _⟩⟩ := hc.stk_at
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
  exact ⟨rfl, ⟨hblk, hhb⟩, fun p hp => Or.inl (hmh p hp), hK⟩

/-- `last = here;` -/
theorem tl_vc_last_assign {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    (hc : IfCore ctx rv sf sv s) (hhere : sv.here = some cv)
    (hk : ∀ s', IfCore ctx rv sf { sv with last := some cv } s' → s'.os = s.os →
      MemMutRange s.mem s'.mem ctx.lastBid 0 4 → k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.var "last") (.var "here"))) := by
  obtain ⟨_, hereC, hlastC⟩ := hc.stk_at
  have hereC' := hereC
  obtain ⟨⟨hblk, hhb, hhsz, _⟩, hcv⟩ := hereC'
  obtain ⟨hr0, hr1, hr2⟩ := hcv cv hhere
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_l : (mkIfRegs ctx rv).lookup "last" = none := rfl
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
  obtain ⟨bs, m', hrbs, hbsl, hwr, hmut, hcell⟩ :=
    Zlib.Proof.Infback.copy_code4_to_stack (cv := cv) hhb hin4 hr0 hr1 hr2 hlastC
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
  exact hk _ (tl_core_step_last hc hmut hcell) rfl hmut

end Zlib.Proof.InflateMain.Tbl
