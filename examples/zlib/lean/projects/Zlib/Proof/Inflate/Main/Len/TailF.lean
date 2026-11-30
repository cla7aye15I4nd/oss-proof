import Zlib.Proof.Inflate.Main.Len.TailE

/-!
# `Zlib.Proof.InflateMainLenTailF` — `ln_len_post`: LEN items 135..142 (port of `Dx.dx_dist_tail`
with the LIT and end-of-block exits added)
-/

namespace Zlib.Proof.InflateMain.Len

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl Zlib.Proof.InflateMain.Dx
open Zlib.Proof.Infback (infStatePtrTy CodeVal)

set_option maxRecDepth 200000

/-- `dx_vc_if_bad` also handing the `CString` fact of the stored literal to the continuation. -/
theorem ln_vc_if_badS {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {c : CExpr} {str : String} {P : Prop}
    (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hc : IfCore ctx rv sf sv s) (hev : CondEval ctx contracts s c P)
    (hbad : ∀ s' bid, IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      CString s'.mem (.ptr bid 0) →
      (∀ b, (s.mem.blocks b).isSome = true → b ≠ ctx.iw.stBid → b ≠ ctx.sb →
        s'.mem.blocks b = s.mem.blocks b) →
      (∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.sb → b ≠ bid → s'.mem.blocks b = s.mem.blocks b) →
      (IfTotals ctx s.mem → IfTotals ctx s'.mem) →
      (∀ (p : Val) (r c : Nat) (d : Bool), (∀ off, p = .ptr ctx.iw.stBid off → 12 ≤ off.toInt) →
        (∀ off, p ≠ .ptr ctx.sb off) →
        CodeTableValid ctx.prog.tags s.mem p r c d → CodeTableValid ctx.prog.tags s'.mem p r c d) →
      k.onBreak s')
    (hnorm : P → k.normal s) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.ifStmt c (ifBadBlock str) none) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  rw [vcStmtGen_ifStmt_none_mk]
  refine hev _ (fun ik v t mv mh hP => ?_)
  unfold vcBranch vcTruthy
  refine ⟨fun _ => ?_, fun heq => hnorm (hP (Classical.not_not.mp heq))⟩
  unfold ifBadBlock ifMsg hdSetMode
  rw [vcStmtGen_block_cons_mk]
  refine dx_vc_bad_msg_fr hsz hc (fun s' bid hc' _ hr hst _ hin hrd hblk hcs hfr hfr2 htf htb => ?_)
  dsimp only
  rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (by rw [hr, hregs0])
    (by rw [hst, hstk0])]
  exact hbad s' bid hc' hin hrd hblk hcs hfr hfr2 htf htb

set_option maxHeartbeats 400000 in
theorem ln_len_post {ctx : IfCtx} {strict : Bool} {n : Nat} {kp : ContPost} {R : List AnnStmt}
    (hg50 : DxG50 ctx) (hK : IfStepK ctx strict n kp)
    (hRl : ∀ lbl, AnnStmt.annHasLabelList lbl R = false)
    (hnext : LnLenextStep ctx strict (ctx.contracts strict) n kp R)
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState}
    (hh : IfHead ctx rv sf sv s) (hm : sf.mode.toNat = 16200) (hn : strict = true → ifMeas ctx s ≤ n)
    (hB0 : sf.back.toInt = 0)
    {rv2 : IfRegs} {B2 : BitVec 32} {sv2 : IfStkVals} {cv2 : CodeVal} {s2 : SymState}
    (hc2 : IfCore ctx rv2 { sf with back := B2 } sv2 s2) (hhere : sv2.here = some cv2)
    (hbits : cv2.bits.toNat ≤ rv2.bits) (hbits1 : 1 ≤ cv2.bits.toNat) (hfin : LnLenFinal cv2)
    (hb1 : sf.back.toInt ≤ B2.toInt) (hb2 : B2.toInt + cv2.bits.toNat ≤ sf.back.toInt + 15)
    (hret : rv2.ret = rv.ret) (hout : rv2.out = rv.out) (hleft : rv2.left = rv.left)
    (hhv : rv2.have_ ≤ rv.have_) (hprog : 8 * rv2.have_ + rv2.bits ≤ 8 * rv.have_ + rv.bits)
    (hfrB : ∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.hereBid → b ≠ ctx.lastBid → s2.mem.blocks b = s.mem.blocks b)
    (hfrT : DxFrT ctx s.mem s2.mem) :
    vcStmtListGen strict ctx.prog zlibPointerConfig (ctx.contracts strict) ctx.baseEnv (.int .i32) kp s2
      (lnPostList R) := by
  have hc := hh.core
  have hmr : 16197 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  have hmo : 16199 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205 := by omega
  have hret0 : rv2.ret = .int .i32 0 := hret.trans (hh.ret0 (by rw [hm]; decide))
  have hnl : ∀ (a : AnnStmt) (L : List AnnStmt), (∀ lbl, AnnStmt.annHasLabel lbl a = false) →
      (∀ lbl, AnnStmt.annHasLabelList lbl L = false) → ∀ lbl, AnnStmt.annHasLabelList lbl (a :: L) = false :=
    fun a L ha hL lbl => by simp only [AnnStmt.annHasLabelList, ha, Bool.false_or]; exact hL lbl
  have nM : ∀ lbl, AnnStmt.annHasLabelList lbl (lnModeSet "LENEXT" :: R) = false := hnl _ _ (fun _ => rfl) hRl
  have nE : ∀ lbl, AnnStmt.annHasLabelList lbl (dxExtraSet :: lnModeSet "LENEXT" :: R) = false :=
    hnl _ _ (fun _ => rfl) nM
  have nB : ∀ lbl, AnnStmt.annHasLabelList lbl (lnBadIf :: dxExtraSet :: lnModeSet "LENEXT" :: R) = false :=
    hnl _ _ (fun _ => rfl) nE
  have nT : ∀ lbl, AnnStmt.annHasLabelList lbl (lnEobIf :: lnBadIf :: dxExtraSet :: lnModeSet "LENEXT" :: R) = false :=
    hnl _ _ (fun _ => rfl) nB
  have nL : ∀ lbl, AnnStmt.annHasLabelList lbl
      (lnLitIf :: lnEobIf :: lnBadIf :: dxExtraSet :: lnModeSet "LENEXT" :: R) = false :=
    hnl _ _ (fun _ => rfl) nT
  have nG : ∀ lbl, AnnStmt.annHasLabelList lbl
      (lnLengthSet :: lnLitIf :: lnEobIf :: lnBadIf :: dxExtraSet :: lnModeSet "LENEXT" :: R) = false :=
    hnl _ _ (fun _ => rfl) nL
  have nH : ∀ lbl, AnnStmt.annHasLabelList lbl
      (dxBackHere :: lnLengthSet :: lnLitIf :: lnEobIf :: lnBadIf :: dxExtraSet :: lnModeSet "LENEXT" :: R) = false :=
    hnl _ _ (fun _ => rfl) nG
  have hsbne : ∀ b, (ctx.mIn.blocks b).isSome = true → b ≠ ctx.hereBid ∧ b ≠ ctx.lastBid := fun b hb =>
    ⟨fun he => (by subst he; rw [ctx.hstk_abs.1] at hb; cases hb),
     fun he => (by subst he; rw [ctx.hstk_abs.2.1] at hb; cases hb)⟩
  have hsb_in : (ctx.mIn.blocks ctx.sb).isSome = true := by
    obtain ⟨_, _, sblk, hinj, hsb, _⟩ := ctx.htc0; cases hinj; rw [hsb]; rfl
  have hbl := cv2.bits.isLt
  have hvl := cv2.val.isLt
  have hmsT : ∀ (l h b h' b' : Nat) (m' : Nat), ifTerminal m' = false → ifRank m' ≤ 3 →
      8 * h' + b' < 8 * h + b → ifMeasOf m' l h' b' < ifMeasOf 16200 l h b :=
    fun l h b h' b' m' ht hr hp => ln_meas_lt (m := 16200) ⟨by decide, by decide⟩ ht hr hp
  unfold lnPostList
  -- `DROPBITS(here.bits);`
  refine if_seq1 (fun s3 => IfCore ctx { rv2 with hold := rv2.hold / 2 ^ cv2.bits.toNat, bits := rv2.bits - cv2.bits.toNat } { sf with back := B2 } sv2 s3 ∧ s3.mem = s2.mem ∧ s3.os = s2.os)
    (fun _ => rfl) nH (tl_vc_drop_here hc2 hhere hbits (fun s' hc' hm' ho => ⟨hc', hm', ho⟩)) ?_
  rintro s3 ⟨hc3, hm3, ho3⟩
  -- `state->back += here.bits;`
  refine if_seq1 (fun s4 => IfCore ctx { rv2 with hold := rv2.hold / 2 ^ cv2.bits.toNat, bits := rv2.bits - cv2.bits.toNat } { sf with back := dxBackAddU8 B2 cv2.bits } sv2 s4 ∧ s4.os = s3.os ∧ MemMutRange s3.mem s4.mem ctx.iw.stBid 8316 (8316 + 4))
    (fun _ => rfl) nG (dx_vc_back_add_u8 hc3 hhere (by show 0 ≤ B2.toInt; omega) (by show B2.toInt + cv2.bits.toNat < 2 ^ 31; omega) (fun s' hc' _ _ ho hmut => ⟨hc', ho, hmut⟩)) ?_
  rintro s4 ⟨hc4, ho4, hmut4⟩
  have hBv := dxBackAddU8_toInt (w := cv2.bits) (show 0 ≤ B2.toInt by omega) (by omega)
  have hfrT4 : DxFrT ctx s.mem s4.mem :=
    (hfrT.trans (DxFrT.of_eq hm3)).trans (DxFrT.of_mut_st hmut4 (Or.inr (by decide)))
  have hfrB4 : ∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.hereBid → b ≠ ctx.lastBid → s4.mem.blocks b = s.mem.blocks b :=
    fun b h1 h2 h3 => by rw [hmut4.2.1 b h1, hm3]; exact hfrB b h1 h2 h3
  obtain ⟨_, ⟨_, hcv⟩, _⟩ := hc4.stk_at
  obtain ⟨hr0, _, hr2⟩ := hcv cv2 hhere
  -- `state->length = (unsigned)here.val;`
  refine if_seq1 (fun s5 => IfCore ctx { rv2 with hold := rv2.hold / 2 ^ cv2.bits.toNat, bits := rv2.bits - cv2.bits.toNat } { sf with back := dxBackAddU8 B2 cv2.bits, length := BitVec.ofNat 32 cv2.val.toNat } sv2 s5 ∧ s5.os = s4.os ∧ MemMutRange s4.mem s5.mem ctx.iw.stBid 108 (108 + 4))
    (fun _ => rfl) nL ?_ ?_
  · refine vc_st_set_e (sf' := { sf with back := dxBackAddU8 B2 cv2.bits, length := BitVec.ofNat 32 cv2.val.toNat })
      (v := .int .u32 (BitVec.ofNat 32 cv2.val.toNat)) (vty := .int .u32) (cv := .int .u32 (BitVec.ofNat 32 cv2.val.toNat))
      hc4 (dx_fl_length ctx) rfl (fun K hK => ?_)
      (fun _ _ => Zlib.Proof.Infback.vcCast_u32_id _) ⟨_, rfl⟩ rfl (sizeofTy_int _ _) (alignofTy_int _ _)
      (by decide) (by decide) (by decide)
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
      (fun s' hc' _ _ ho hmut => ⟨hc', ho, hmut⟩)
    rw [vcExprR_cast_mk]
    refine tl_read_here hc4 (tl_fl_code ctx).2.2 hr2 (fun _ hp => by cases hp) ?_
    try dsimp only
    erw [Zlib.Proof.Infback.ib_cast_u16_u32]
    exact hK
  rintro s5 ⟨hc5, ho5, hmut5⟩
  have hfrT5 : DxFrT ctx s.mem s5.mem := hfrT4.trans (DxFrT.of_mut_st hmut5 (Or.inl (by decide)))
  have hfrB5 : ∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.hereBid → b ≠ ctx.lastBid → s5.mem.blocks b = s.mem.blocks b :=
    fun b h1 h2 h3 => by rw [hmut5.2.1 b h1]; exact hfrB4 b h1 h2 h3
  have hbk : -1 ≤ (dxBackAddU8 B2 cv2.bits).toInt ∧ (dxBackAddU8 B2 cv2.bits).toInt ≤ 256 := by
    rw [hBv]; omega
  have hpr : 8 * rv2.have_ + (rv2.bits - cv2.bits.toNat) < 8 * rv.have_ + rv.bits := by omega
  -- `if ((int)(here.op) == 0) { state->mode = LIT; break; }`
  refine if_seq1 (fun s' => s' = s5 ∧ cv2.op.toNat ≠ 0) (fun _ => rfl) nT
    (ln_vc_if_brk (ln_cond_op0 hc5 hhere) ?_ (fun hP => ⟨rfl, hP⟩)) ?_
  · unfold lnModeSet
    rcases s5 with ⟨r5, st5, m5, o5⟩
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    refine vc_set_mode_mut (name := "LIT") (mv := 16205) hc5 rfl rfl
      (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_LIT) (by decide) (fun s' hc' _ hr' hs' hmut => ?_)
    rcases s' with ⟨r', st', m', o'⟩
    dsimp only at hr' hs' hmut ⊢
    rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
    dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (by rw [hr']; try exact congrArg List.length hc5.regs_eq.symm)
      (by rw [hs']; try exact congrArg List.length hc5.stack_eq.symm)]
    have hmd' : ({ sf with back := dxBackAddU8 B2 cv2.bits, length := BitVec.ofNat 32 cv2.val.toNat, mode := BitVec.ofNat 32 16205 } : IfFields).mode.toNat = 16205 := rfl
    have hfrT' : DxFrT ctx s.mem m' := hfrT5.trans (DxFrT.of_mut_st hmut (Or.inl (by decide)))
    have tabs := dx_tabsT hg50 hc hh.inv hfrT'
    have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm ctx.iw :=
      dxInvStep hh.inv hc.state_at hc'.state_at rfl hmo (Or.inl (by rw [hmd']; decide)) hc.base hc'.base
        hc.frame hc'.frame tabs.1 tabs.2 hbk
        ⟨fun h => absurd h (by rw [hmd']; decide), fun h => absurd h (by rw [hmd']; decide),
          fun h => absurd h (by rw [hmd']; decide), fun h => absurd h (by rw [hmd']; decide)⟩
    have hh' := ln_mk_head hh hmr hc' hinv' (by rw [hmd']; decide) (fun _ => hret0) hout hleft
      (by dsimp only; omega) rfl rfl
      (fun b h1 h2 h3 => by rw [hmut.2.1 b h1]; exact hfrB5 b h1 h2 h3)
    refine hK.1 _ _ _ _ hh' (fun hs => ?_)
    have := hn hs
    rw [hc.ifMeas_eq', hm] at this
    rw [hc'.ifMeas_eq', hmd']
    dsimp only
    rw [hleft]
    exact Nat.lt_of_lt_of_le (hmsT _ _ _ _ _ 16205 (by decide) (by decide) hpr) this
  rintro s6 ⟨hs6, hop0⟩
  rw [hs6]
  -- `if (here.op & 32) { state->back = -1; state->mode = TYPE; break; }`
  refine if_seq1 (fun s' => s' = s5 ∧ cv2.op.toNat &&& 32 = 0) (fun _ => rfl) nB
    (ln_vc_if_brk (ln_cond_op_bit (k := 32) (by decide) hc5 hhere) ?_ (fun hP => ⟨rfl, hP⟩)) ?_
  · rcases s5 with ⟨r5, st5, m5, o5⟩
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    refine ln_vc_backm1 hc5 (fun sM hcM _ hmutM => ?_)
    -- the intermediate head (mode LEN, `back = -1`)
    have hfrTM : DxFrT ctx s.mem sM.mem := hfrT5.trans (DxFrT.of_mut_st hmutM (Or.inr (by decide)))
    have tabsM := dx_tabsT hg50 hc hh.inv hfrTM
    have hmdM : ({ sf with back := lnBM1, length := BitVec.ofNat 32 cv2.val.toNat } : IfFields).mode.toNat = 16200 := hm
    have hinvM : InflateStateInv ctx.prog.tags ctx.gEnv sM.mem ctx.strm ctx.iw :=
      dxInvStep hh.inv hc.state_at hcM.state_at rfl hmo (Or.inl (by rw [hmdM]; decide)) hc.base hcM.base
        hc.frame hcM.frame tabsM.1 tabsM.2 ⟨by rw [lnBM1_toInt]; decide, by rw [lnBM1_toInt]; decide⟩
        ⟨fun h => absurd h (by rw [hmdM]; decide), fun h => absurd h (by rw [hmdM]; decide),
          fun h => absurd h (by rw [hmdM]; decide), fun h => absurd h (by rw [hmdM]; decide)⟩
    have hhM := ln_mk_head hh hmr hcM hinvM (by rw [hmdM]; decide) (fun _ => hret0) hout hleft
      (by dsimp only; omega) rfl rfl
      (fun b h1 h2 h3 => by rw [hmutM.2.1 b h1]; exact hfrB5 b h1 h2 h3)
    rcases sM with ⟨rM, stM, mM, oM⟩
    have hrM := hcM.regs_eq
    have hsM := hcM.stack_eq
    simp only at hrM hsM
    subst hrM hsM
    dsimp only
    rw [vcStmtListGen_cons_mk]
    unfold lnModeSet
    refine vc_set_mode_mut (name := "TYPE") (mv := 16191) hcM rfl rfl
      (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_TYPE) (by decide) (fun s' hc' _ hr' hs' hmut => ?_)
    rcases s' with ⟨r', st', m', o'⟩
    dsimp only at hr' hs' hmut ⊢
    rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
    dsimp only
    rw [Zlib.Proof.Infback.exitBlock_same_len (by rw [hr']; exact congrArg List.length hc5.regs_eq.symm)
      (by rw [hs']; exact congrArg List.length hc5.stack_eq.symm)]
    have hmd' : ({ sf with back := lnBM1, length := BitVec.ofNat 32 cv2.val.toNat, mode := BitVec.ofNat 32 16191 } : IfFields).mode.toNat = 16191 := rfl
    have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv m' (.ptr ctx.sb ctx.soff) ctx.iw :=
      InflateStateInv.of_mode (ctx := ctx) hhM.inv hmut 16191 (by rw [hc'.readNat_mode, hmd'])
        (by decide) (by decide)
        (fun w hw _ => InflateStateInv.wbits8 hhM.inv hhM.core.readNat_mode (by rw [hmdM]; decide) hw)
    have hsbeq : m'.blocks ctx.sb = mM.blocks ctx.sb := hmut.2.1 _ ctx.sb_ne_st
    have hh' := tl_head_mk2 hhM (by rw [hmdM]; decide) hc' hinv'
      (IfMsgOk.of_pres hhM.msg hsbeq (fun b blk hb hk => hmut.2.1 b (hc'.glob_ne_st (by rw [hmut.2.1 b (hhM.core.glob_ne_st hb hk)]; exact hb) hk)))
      (by rw [hmd']; decide) (fun _ => hret0) rfl (Nat.le_refl _) rfl rfl
      (fun b h1 _ _ => hmut.2.1 b h1) (hhM.lf.2.2.of_sb_eq hsbeq) rfl
      (tl_mc_of_pres hhM hsbeq (fun b blk hb hk => hmut.2.1 b (hhM.core.glob_ne_st hb hk)))
    refine hK.1 _ _ _ _ hh' (fun hs => ?_)
    have := hn hs
    rw [hc.ifMeas_eq', hm] at this
    rw [hc'.ifMeas_eq', hmd']
    dsimp only
    rw [hleft]
    exact Nat.lt_of_lt_of_le (hmsT _ _ _ _ _ 16191 (by decide) (by decide) hpr) this
  rintro s7 ⟨hs7, hop32⟩
  rw [hs7]
  -- `if (here.op & 64) { "invalid literal/length code"; BAD; break; }`
  refine if_seq1 (fun s' => s' = s5 ∧ cv2.op.toNat &&& 64 = 0) (fun _ => rfl) nE
    (ln_vc_if_badS (by decide) hc5 (dx_cond_op64 hc5 hhere)
      (fun s' bid hc' hin hrd hblk hcs _ hfr2 htf htb => ?_) (fun hP => ⟨rfl, hP⟩)) ?_
  · have hfrT' : DxFrT ctx s.mem s'.mem := hfrT5.trans (DxFrT.of_bad htb)
    have tabs := dx_tabsT hg50 hc hh.inv hfrT'
    have hmd' : ({ sf with back := dxBackAddU8 B2 cv2.bits, length := BitVec.ofNat 32 cv2.val.toNat, mode := BitVec.ofNat 32 M_BAD } : IfFields).mode.toNat
        = 16209 := rfl
    have hinv' : InflateStateInv ctx.prog.tags ctx.gEnv s'.mem ctx.strm ctx.iw :=
      dxInvStep hh.inv hc.state_at hc'.state_at rfl hmo (Or.inr hmd') hc.base hc'.base hc.frame hc'.frame
        tabs.1 tabs.2 hbk
        ⟨fun h => absurd h (by rw [hmd']; decide), fun h => absurd h (by rw [hmd']; decide),
          fun h => absurd h (by rw [hmd']; decide), fun h => absurd h (by rw [hmd']; decide)⟩
    have hsb5 : s5.mem.blocks ctx.sb = s.mem.blocks ctx.sb :=
      hfrB5 _ (fun e => ctx.sb_ne_st e) (hsbne _ hsb_in).1 (hsbne _ hsb_in).2
    have ht5 : IfTotals ctx s5.mem := hh.lf.2.2.of_sb_eq hsb5
    have hh' := tl_head_mk2 hh hmr hc' hinv' (IfMsgOk.of_fresh hrd hin hblk) (by rw [hmd']; decide)
      (fun h => absurd hmd' h) (by rw [← hout]) (by dsimp only; omega) rfl rfl
      (fun b h1 h2 h3 => by
        have hbid : b ≠ bid := fun e => by subst e; rw [hin] at h3; cases h3
        rw [hfr2 b h1 h2 hbid]
        exact hfrB5 b h1 (hsbne b h3).1 (hsbne b h3).2) (htf ht5) hleft (tl_mc_lit hin hrd hblk hcs)
    refine hK.1 s' _ _ _ hh' (fun hs => ?_)
    have := hn hs
    rw [hc.ifMeas_eq', hm] at this
    rw [hc'.ifMeas_eq', hmd']
    have hmb := fun a b c => dx_meas_bad a b c 16200 rv.left rv.have_ rv.bits ⟨by decide, by decide⟩
    rw [(hmb _ _ _).1]
    have := (hmb 0 0 0).2
    omega
  rintro s8 ⟨hs8, hop64⟩
  rw [hs8]
  have hfinv : cv2.op.toNat &&& 16 ≠ 0 ∧ (cv2.op.toNat &&& 15) ≤ 5 ∧ 3 ≤ cv2.val.toNat ∧
      cv2.val.toNat + ((1 <<< (cv2.op.toNat &&& 15)) - 1) ≤ 258 := by
    rcases hfin with h | h | h | h
    · exact absurd h hop0
    · exact h
    · exact absurd hop32 h
    · exact absurd hop64 h
  obtain ⟨_, hx5, hv3, hv258⟩ := hfinv
  -- `state->extra = (unsigned)(here.op) & 15;`
  refine if_seq1 (fun s9 => IfCore ctx { rv2 with hold := rv2.hold / 2 ^ cv2.bits.toNat, bits := rv2.bits - cv2.bits.toNat } { sf with back := dxBackAddU8 B2 cv2.bits, length := BitVec.ofNat 32 cv2.val.toNat, extra := dxExV cv2.op } sv2 s9 ∧ s9.os = s5.os ∧ MemMutRange s5.mem s9.mem ctx.iw.stBid 116 (116 + 4))
    (fun _ => rfl) nM ?_ ?_
  · obtain ⟨_, ⟨_, hcv5⟩, _⟩ := hc5.stk_at
    obtain ⟨hr05, _, _⟩ := hcv5 cv2 hhere
    refine vc_st_set_e (sf' := { sf with back := dxBackAddU8 B2 cv2.bits, length := BitVec.ofNat 32 cv2.val.toNat, extra := dxExV cv2.op })
      (v := .int .u32 (dxExV cv2.op)) (vty := .int .u32) (cv := .int .u32 (dxExV cv2.op))
      hc5 (dx_fl_extra ctx) rfl (fun K hK => ?_)
      (fun _ _ => Zlib.Proof.Infback.vcCast_u32_id _) ⟨_, rfl⟩ rfl (sizeofTy_int _ _) (alignofTy_int _ _)
      (by decide) (by decide) (by decide)
      (fun e he hd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hd (by decide))
      (fun e he hnd => by
        simp only [ifFieldTable, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact ⟨rfl, rfl, rfl⟩ | exact absurd (by decide) hnd)
      (fun s' hc' _ _ ho hmut => ⟨hc', ho, hmut⟩)
    rw [vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_paren_mk]
    refine tl_read_here hc5 (tl_fl_code ctx).1 hr05 (fun _ hp => by cases hp) ?_
    try dsimp only
    erw [Zlib.Proof.Infback.ib_cast_u8_u32]
    rcases s5 with ⟨r6, st6, m6, o6⟩
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, Sem.ofIntCast]
    erw [Zlib.Proof.Infback.vcBinary_bitAnd_u32_i32]
    exact ⟨trivial, hK⟩
  rintro s9 ⟨hc9, ho9, hmut9⟩
  -- `state->mode = LENEXT;`
  refine if_seq1 (fun s10 => IfCore ctx { rv2 with hold := rv2.hold / 2 ^ cv2.bits.toNat, bits := rv2.bits - cv2.bits.toNat } { sf with back := dxBackAddU8 B2 cv2.bits, length := BitVec.ofNat 32 cv2.val.toNat, extra := dxExV cv2.op, mode := BitVec.ofNat 32 16201 } sv2 s10 ∧ s10.os = s9.os ∧ MemMutRange s9.mem s10.mem ctx.iw.stBid 8 (8 + 4))
    (fun _ => rfl) hRl ?_ ?_
  · exact vc_set_mode_mut (name := "LENEXT") (mv := 16201) hc9 rfl rfl
      (ifCtx_baseEnv_lookup_none ctx _ (by decide) (ctx.h.base.gEnv_lookup_none _ (by decide)))
      (by rw [ctx.h.prog_tags_eq]; exact enumConst_LENEXT) (by decide)
      (fun s' hc' ho _ _ hmut => ⟨hc', ho, hmut⟩)
  rintro s10 ⟨hc10, ho10, hmut10⟩
  have hfrT10 : DxFrT ctx s.mem s10.mem :=
    (hfrT5.trans (DxFrT.of_mut_st hmut9 (Or.inl (by decide)))).trans
      (DxFrT.of_mut_st hmut10 (Or.inl (by decide)))
  have hfrB10 : ∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.hereBid → b ≠ ctx.lastBid → s10.mem.blocks b = s.mem.blocks b :=
    fun b h1 h2 h3 => by rw [hmut10.2.1 b h1, hmut9.2.1 b h1]; exact hfrB5 b h1 h2 h3
  have hmd10 : ({ sf with back := dxBackAddU8 B2 cv2.bits, length := BitVec.ofNat 32 cv2.val.toNat, extra := dxExV cv2.op, mode := BitVec.ofNat 32 16201 } : IfFields).mode.toNat = 16201 := rfl
  have hL : (BitVec.ofNat 32 cv2.val.toNat).toNat = cv2.val.toNat := by
    rw [BitVec.toNat_ofNat]; omega
  have tabs := dx_tabsT hg50 hc hh.inv hfrT10
  have hinv10 : InflateStateInv ctx.prog.tags ctx.gEnv s10.mem ctx.strm ctx.iw :=
    dxInvStep hh.inv hc.state_at hc10.state_at rfl hmo (Or.inl (by rw [hmd10]; decide)) hc.base hc10.base
      hc.frame hc10.frame tabs.1 tabs.2 hbk
      ⟨fun _ => ⟨by show 1 ≤ (BitVec.ofNat 32 cv2.val.toNat).toNat; rw [hL]; omega,
          by show (dxExV cv2.op).toNat ≤ 15; rw [dxExV_toNat]; omega,
          by show (BitVec.ofNat 32 cv2.val.toNat).toNat + (1 <<< (dxExV cv2.op).toNat) - 1 ≤ 258
             rw [hL, dxExV_toNat]; omega,
          by show 0 ≤ (dxBackAddU8 B2 cv2.bits).toInt; omega,
          by show (dxBackAddU8 B2 cv2.bits).toInt ≤ 15; omega⟩,
        fun h => absurd h (by rw [hmd10]; decide), fun h => absurd h (by rw [hmd10]; decide),
        fun h => absurd h (by rw [hmd10]; decide)⟩
  have hh10 := ln_mk_head hh hmr hc10 hinv10 (by rw [hmd10]; decide) (fun _ => hret0) hout hleft
    (by dsimp only; omega) rfl rfl hfrB10
  refine hnext _ _ sv2 s10 hh10 hmd10 (fun hs => ?_)
  rw [hc10.ifMeas_eq']
  have := hn hs
  rw [hc.ifMeas_eq'] at this
  refine Nat.le_trans (dx_meas_le hmo (by rw [hmd10]; decide) ?_) this
  unfold ifProg; dsimp only; rw [hleft]; omega

end Zlib.Proof.InflateMain.Len
