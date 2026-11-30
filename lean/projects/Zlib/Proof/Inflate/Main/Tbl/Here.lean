import Zlib.Proof.Inflate.Main.Tbl.CdlE
import Zlib.Proof.Infback.Modes.Table.Table20

/-!
# `Zlib.Proof.InflateMainTblHere` — `here = state->{len,dist}code[BITS(state->{len,dist}bits)];`

Shared by CODELENS, LEN and DIST (root decode loops).  Ported from `InfbackModesTable19/20`
(`vc_here_assign`, `vc_here_break`) over `CodeTableValid` (instead of `PrefixCodeTable`):
* `tl_core_step_here`: `IfCore` after a 4-byte write of the `here` stack cell.
* `tl_vc_here_assign`: the table read, for any table `.ptr tb toff` valid with root `R ≥ lb`.
* `tl_vc_here_break`: `if ((unsigned)(here.bits) <= bits) break;`.
-/

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt)

set_option maxRecDepth 200000

theorem tl_core_step_here {ctx : IfCtx} {rv : IfRegs} {sf : IfFields} {sv : IfStkVals}
    {s : SymState} {m' : Mem} {cv : CodeVal}
    (hc : IfCore ctx rv sf sv s) (hmut : MemMutRange s.mem m' ctx.hereBid 0 4)
    (hcell : CodeCellAt ctx.prog.tags m' ctx.hereBid (some cv)) :
    IfCore ctx rv sf { sv with here := some cv } { s with mem := m' } := by
  obtain ⟨hn_ne_l, hn_ne_h, hl_ne_h⟩ := ctx.hstk_nd
  have hhere_stk : ctx.hereBid ∈ ctx.stkBlks := by simp [IfCtx.stkBlks]
  have hne_mIn : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.hereBid := fun b hb he => by
    subst he; rw [ctx.hstk_abs.1] at hb; cases hb
  obtain ⟨_, hstb0, _⟩ := ctx.hinv0.1
  have hst_ne : ctx.iw.stBid ≠ ctx.hereBid := hne_mIn _ (by rw [hstb0]; rfl)
  have hsb_ne : ctx.sb ≠ ctx.hereBid := hne_mIn _ (by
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
  have hsome : (s.mem.blocks ctx.hereBid).isSome = true := by
    obtain ⟨⟨blk0, hb0, _⟩, _⟩ := hereC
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
      stk_at := ⟨⟨hblk, (hmut.2.1 _ (Ne.symm hn_ne_h)).trans hhb, hhr⟩, hcell,
        hlastC.congr_block (hmut.2.1 _ (Ne.symm hn_ne_l))⟩
      in_buf := hc.in_buf.congr hforeign
      out_buf := hc.out_buf.congr hforeign }

end Zlib.Proof.InflateMain.Tbl

namespace Zlib.Proof.InflateMain.Tbl

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain
open Zlib.Proof.Infback (CodeVal CodeCellAt)

def tlHereAssign (lcf lbf : String) : AnnStmt :=
  .expr (.assign .eq (.var "here")
    (.index (.arrow (.var "state") lcf) (ifBitsE (.arrow (.var "state") lbf))))

/-- `here = state->lcf[BITS(state->lbf)];` for a table `.ptr tb toff` valid with root `R ≥ lb`. -/
theorem tl_vc_here_assign {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {lcf lbf : String} {lcoff lboff : Nat} {tb : BlockId} {toff : Int64} {lb R cnt : Nat}
    {isDist : Bool}
    (hc : IfCore ctx rv sf sv s)
    (hfl_lc : fieldLayout? ctx.prog.tags (.structTy "inflate_state") lcf = some (lcoff, .ptr codeConstTy))
    (hrd_lc : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid
      (Int64.ofInt ((0 : Int64).toInt + (lcoff : Nat))) (.ptr codeConstTy) = some (.ptr tb toff))
    (hfl_lb : fieldLayout? ctx.prog.tags (.structTy "inflate_state") lbf = some (lboff, .int .u32))
    (hrd_lb : Sem.readVal ctx.prog.tags s.mem ctx.iw.stBid
      (Int64.ofInt ((0 : Int64).toInt + (lboff : Nat))) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 lb)))
    (hR : lb ≤ R)
    (hct : CodeTableValid ctx.prog.tags s.mem (.ptr tb toff) R cnt isDist)
    (hk : ∀ (cv : CodeVal) s', IfCore ctx rv sf { sv with here := some cv } s' → s'.os = s.os →
      MemMutRange s.mem s'.mem ctx.hereBid 0 4 →
      CodeSlotEntryValid true isDist cnt R cv.op.toNat cv.bits.toNat cv.val.toNat →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (tlHereAssign lcf lbf) := by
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
  unfold tlHereAssign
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
  unfold ifBitsE
  have hlb32 : lb < 32 := by omega
  have hnbv : valIntNum IntKind.u32 (BitVec.ofNat IntKind.u32.bits lb) = (lb : Int) := by
    change ((BitVec.ofNat 32 lb).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine vc_bits_reg (ctx := ctx) (n := lb) (ik := .u32) (nbv := BitVec.ofNat IntKind.u32.bits lb)
    rfl hh64 hlb32 hnbv (by simp)
    (fun K' hK' => if_read_state_u32 hc hfl_lb hrd_lb (by simp) rfl hK') ?_
  dsimp only [CTy.decay, CTy.unqual]
  have hidx : rv.hold % 2 ^ lb < 2 ^ lb := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpowR : 2 ^ lb ≤ 2 ^ R := Nat.pow_le_pow_right (by decide) hR
  have hidxc : rv.hold % 2 ^ lb < cnt := by omega
  have hidx32 : rv.hold % 2 ^ lb < 2 ^ 32 := by
    have : 2 ^ lb ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hva : Sem.valAsInt? (.int .u32 (BitVec.ofNat 32 (rv.hold % 2 ^ lb))) =
      some (.u32, ((rv.hold % 2 ^ lb : Nat) : Int)) := by
    simp only [Sem.valAsInt?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq, true_and]
    change ((BitVec.ofNat 32 (rv.hold % 2 ^ lb)).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx32]
  erw [hva]
  try dsimp only
  rw [Zlib.Proof.Infback.ib_evalPtrAdd_code hb hoff0 (by omega)]
  try dsimp only
  obtain ⟨tb2, off2, op, bits, val, hp2, hro, hrb, hrv, hop, hbits, hval, hslot⟩ := hct.readSlot hidxc
  injection hp2 with h1 h2
  subst h1 h2
  have hso : Int64.ofInt (toff.toInt + ((rv.hold % 2 ^ lb : Nat) : Int) * 4) =
      Int64.ofInt (toff.toInt + 4 * ((rv.hold % 2 ^ lb : Nat) : Int)) := by rw [Int.mul_comm]
  rw [hso]
  have hsoi : (Int64.ofInt (toff.toInt + 4 * ((rv.hold % 2 ^ lb : Nat) : Int))).toInt =
      toff.toInt + 4 * ((rv.hold % 2 ^ lb : Nat) : Int) :=
    int64_ofInt_toInt (by omega) (by omega)
  let cv : CodeVal := ⟨BitVec.ofNat 8 op, BitVec.ofNat 8 bits, BitVec.ofNat 16 val⟩
  have hin4 : Mem.inBounds blk (Int64.ofInt (toff.toInt + 4 * ((rv.hold % 2 ^ lb : Nat) : Int))) 4 = true := by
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
  have hroot : decide (rv.hold % 2 ^ lb < 2 ^ R) = true := decide_eq_true (by omega)
  rw [hroot] at hslot
  refine hk cv _ hc' rfl hmut ?_
  show CodeSlotEntryValid true isDist cnt R (BitVec.ofNat 8 op).toNat (BitVec.ofNat 8 bits).toNat
    (BitVec.ofNat 16 val).toNat
  rw [hb1, ho1, hv1]; exact hslot

def tlHereBreak : AnnStmt :=
  .ifStmt (.binary .le (.cast (.int .u32) (.paren (.member (.var "here") "bits"))) (.var "bits"))
    .breakStmt none

theorem tl_read_here {ctx : IfCtx} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    {mv : List String} {mh : List (BlockId × Int64 × Nat)} {fld : String} {off : Nat} {ik : IntKind}
    {v : BitVec ik.bits}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hc : IfCore ctx rv sf sv s)
    (hfl : fieldLayout? ctx.prog.tags codeCTy fld = some (off, .int ik))
    (hrd : Sem.readVal ctx.prog.tags s.mem ctx.hereBid (Int64.ofInt ((0 : Int64).toInt + (off : Nat)))
      (.int ik) = some (.int ik v))
    (hmh : ∀ p ∈ mh, p.1 ≠ ctx.hereBid)
    (hK : K (.int ik v) (.int ik) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh (.member (.var "here") fld) K := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  obtain ⟨_, ⟨⟨hblk, hhb, _⟩, _⟩, _⟩ := hc.stk_at
  rw [vcExprR_member_mk, vcExprL_var_mk]
  refine ⟨rfl, ?_⟩
  have hlu : ctx.stkEnv.lookup "here" = some (ctx.hereBid, codeCTy) := rfl
  rw [hlu]
  try dsimp only
  rw [hfl]
  try dsimp only
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  dsimp only at hrd
  rw [hrd]
  exact ⟨rfl, ⟨hblk, hhb⟩, fun p hp => Or.inl (hmh p hp), hK⟩

theorem tl_fl_code (ctx : IfCtx) :
    fieldLayout? ctx.prog.tags codeCTy "op" = some (0, .int .u8) ∧
    fieldLayout? ctx.prog.tags codeCTy "bits" = some (1, .int .u8) ∧
    fieldLayout? ctx.prog.tags codeCTy "val" = some (2, .int .u16) :=
  ⟨(codeCTyLayoutOK_of_init ctx.h).fieldLayoutSome ⟨"op", 0, .int .u8, 1, 1⟩ (by simp [codeCTySchema, codeSchema]),
   (codeCTyLayoutOK_of_init ctx.h).fieldLayoutSome ⟨"bits", 1, .int .u8, 1, 1⟩ (by simp [codeCTySchema, codeSchema]),
   (codeCTyLayoutOK_of_init ctx.h).fieldLayoutSome ⟨"val", 2, .int .u16, 2, 2⟩ (by simp [codeCTySchema, codeSchema])⟩

/-- `if ((unsigned)(here.bits) <= bits) break;` -/
theorem tl_vc_here_break {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {cv : CodeVal}
    (hc : IfCore ctx rv sf sv s) (hhere : sv.here = some cv)
    (hbrk : cv.bits.toNat ≤ rv.bits → k.onBreak s) (hnorm : rv.bits < cv.bits.toNat → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s tlHereBreak := by
  have hb56 := hc.bits_le
  obtain ⟨_, ⟨_, hcv⟩, _⟩ := hc.stk_at
  obtain ⟨_, hr1, _⟩ := hcv cv hhere
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold tlHereBreak
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_paren_mk]
  refine tl_read_here hc (tl_fl_code ctx).2.1 hr1 (fun _ hp => by cases hp) ?_
  try dsimp only
  erw [Zlib.Proof.Infback.ib_cast_u8_u32]
  rw [vcExprR_var_mk]
  have hlu_b : (mkIfRegs ctx rv).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_b, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay]
  erw [Zlib.Proof.Infback.vcBinary_le_u32_u32]
  refine ⟨trivial, ?_⟩
  have hcb : cv.bits.toNat < 2 ^ 32 := Nat.lt_trans cv.bits.isLt (by decide)
  have e1 : (BitVec.ofNat 32 cv.bits.toNat).toNat = cv.bits.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcb]
  have e2 : (BitVec.ofNat IntKind.u32.bits rv.bits).toNat = rv.bits := by
    change (BitVec.ofNat 32 rv.bits).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  erw [e1, e2]
  unfold vcBranch vcTruthy
  try dsimp only
  refine ⟨fun hne => ?_, fun heq => hnorm ?_⟩
  · rw [vcStmtGen_breakStmt_mk]
    refine hbrk (Classical.byContradiction fun hcon => ?_)
    apply hne; simp [Sem.cmpOrd]; omega
  · refine Classical.byContradiction fun hcon => ?_
    apply heq; simp [Sem.cmpOrd]; exact ⟨by omega, by decide⟩

end Zlib.Proof.InflateMain.Tbl
