import Zlib.Proof.Inflate.Main.Dx.DistSt
import Zlib.Proof.Inflate.Main.MsgLit

/-!
# `Zlib.Proof.InflateMainDxBad` — `strm->msg = "..."; state->mode = BAD; break;` exporting the
code tables (the state block is written only at `mode`, `[8, 12)`): `dx_vc_bad_msg_fr`, `dx_vc_if_bad`
(copies of `vc_bad_msg_fr` / `vc_if_bad` with one more exported fact).
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl
open Zlib.Proof.Infback (infStatePtrTy strmParamTy)

set_option maxRecDepth 200000

theorem dx_vc_bad_msg_fr {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost} {str : String}
    (hsz_str : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hc : IfCore ctx rv sf sv s)
    (hk_brk : ∀ s' bid,
      IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      s'.os = s.os → s'.regs = mkIfRegs ctx rv → s'.stack = ctx.stkEnv →
      s.mem.blocks bid = none → ctx.mIn.blocks bid = none →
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
      k.onBreak s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      [ .expr (.assign .eq (.arrow (.var "strm") "msg")
          (.cast (.ptr (.const_ (.int .i8))) (.strLit str))),
        .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")),
        .breakStmt ] := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIfRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_strm : (mkIfRegs ctx rv).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  rw [hlu_strm]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_msg : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "msg" =
      some (48, .ptr (.const_ (.int .i8))) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "msg" = some _)
  try dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_msg]
  try dsimp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_cast_mk, vcExprR_strLit_mk]
  unfold vcStrLit
  refine ⟨hsz_str, fun bid hle base => ?_⟩
  let m1 := allocAt m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz_str (by decide) (Nat.mod_one _)
  have hro1 : ROExt m m1 := allocAt_roExt_h m bid hle _ 1 base _ hsz_str (by decide) (Nat.mod_one _)
  have hc1 := hc.step_roExt hro1
  try dsimp only [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, vcAssignPlaceFinish,
    Sem.assignOpToBin?]
  obtain ⟨sblk1, hsb1, hsp1, h0, hsize, hal1⟩ := hc1.strm_bounds
  have hsz := sblk1.sizeLt
  rw [ptrDiffLimit_val] at hsz
  have ho48 : (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int))).toInt = ctx.soff.toInt + 48 :=
    int64_ofInt_toInt (by omega) (by omega)
  have hsz_p : sizeofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := sizeofTy_ptr _ _
  have hal_p : alignofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := by
    unfold alignofTy alignofAux; rfl
  have hin48 : Mem.inBounds sblk1 (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int)))
      (sizeofTy ctx.prog.tags (.ptr (.const_ (.int .i8)))) = true := by
    rw [inBounds_iff, ho48, hsz_p]; omega
  have hal48 : Mem.isAligned sblk1 (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int)))
      (alignofTy ctx.prog.tags (.ptr (.const_ (.int .i8)))) = true := by
    rw [hal_p]
    unfold Mem.isAligned at hal1 ⊢
    rw [ho48]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hal1 ⊢
    omega
  obtain ⟨m2, hwr_msg, hrd_msg, hmut_msg⟩ :=
    Zlib.Proof.Infback.writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags)
      (off := Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int))) (ty := .ptr (.const_ (.int .i8)))
      (v := .ptr bid 0) hsb1 hsp1 hin48 hal48 rfl (Or.inr ⟨bid, 0, rfl⟩)
  have htn48 : (Int64.ofInt (ctx.soff.toInt + ((48 : Nat) : Int))).toInt.toNat =
      ctx.soff.toInt.toNat + 48 := by rw [ho48]; omega
  rw [htn48, hsz_p] at hmut_msg
  have hc2 := hc1.step_sb_mut hmut_msg (by omega) (by omega) (Or.inl (by omega))
  refine ⟨⟨sblk1, hsb1⟩, (fun _ hp => by cases hp), Or.inr ⟨bid, 0, rfl⟩, ?_⟩
  rw [hwr_msg]
  try dsimp only
  have hlu_bad_r : (mkIfRegs ctx rv).lookup "BAD" = none := rfl
  have hlu_bad_s : ctx.stkEnv.lookup "BAD" = none := rfl
  have hlu_bad_g : ctx.baseEnv.lookup "BAD" = none := by
    simp only [IfCtx.baseEnv, List.cons_append, List.nil_append]
    rw [lookup_cons_ne _ (by decide)]
    exact ctx.h.base.gEnv_lookup_none "BAD" (by decide)
  have henum_bad : Sem.enumConst? ctx.prog.tags "BAD" = some ((M_BAD : Nat) : Int) := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_BAD
  rw [vcStmtListGen_cons_mk]
  refine vc_set_mode_mut hc2 hlu_bad_r hlu_bad_s hlu_bad_g henum_bad (by decide)
    (fun s3 hc3 hos3 _ _ hmut3 => ?_)
  have hblk3 : ∀ b, b ≠ ctx.iw.stBid → s3.mem.blocks b = m2.blocks b := fun b hb => hmut3.2.1 b hb
  rcases s3 with ⟨regs3, stk3, m3, os3⟩
  have hr3 : regs3 = mkIfRegs ctx rv := hc3.regs_eq
  have hs3 : stk3 = ctx.stkEnv := hc3.stack_eq
  subst hr3 hs3
  try dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
  have hbid_m : m.blocks bid = none := m.fresh bid hle
  have hbid_in : ctx.mIn.blocks bid = none :=
    ctx.mIn.fresh bid (Nat.le_trans hc.frame.next_le hle)
  obtain ⟨stblk0, hstb0, _⟩ := hc.base.st_meta
  obtain ⟨sblk0, hsb0, _⟩ := hc.strm_bounds
  have hbid_st : bid ≠ ctx.iw.stBid := by
    intro h; rw [h] at hbid_m; change m.blocks ctx.iw.stBid = none at hbid_m
    rw [hbid_m] at hstb0; cases hstb0
  have hbid_sb : bid ≠ ctx.sb := by
    intro h; rw [h] at hbid_m; change m.blocks ctx.sb = none at hbid_m
    rw [hbid_m] at hsb0; cases hsb0
  have hm3_bid : m3.blocks bid = m2.blocks bid := hblk3 bid hbid_st
  have hm2_bid : m2.blocks bid = m1.blocks bid := hmut_msg.2.1 bid hbid_sb
  have hrd_msg3 : readField? ctx.prog.tags m3 ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) := by
    have hsb3 : m3.blocks ctx.sb = m2.blocks ctx.sb := hblk3 _ ctx.sb_ne_st
    rw [show ctx.strm = .ptr ctx.sb ctx.soff from rfl, readField?_congr_block _ hsb3]
    rw [show (Val.ptr ctx.sb ctx.soff) = ctx.strm from rfl, readField?_strm_eq]
    exact hrd_msg
  have hb3 : m3.blocks bid = some ⟨str.utf8ByteSize + 1, 1, .ro, .global, base,
      fun i => .byte ((str.toUTF8[i]?).getD 0), hsz_str, by decide, Nat.mod_one _⟩ := by
    rw [hm3_bid, hm2_bid]; exact allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨len, hlen⟩ := ifl_strlen_of_zero hb3 (fun i _ => ⟨_, rfl⟩)
    ⟨str.utf8ByteSize, Nat.lt_succ_self _, by simp⟩
  exact hk_brk _ bid hc3 hos3 rfl rfl hbid_m hbid_in hrd_msg3
    ⟨_, hb3, rfl, rfl⟩ ⟨bid, 0, len, rfl, hlen⟩
    (fun b hs hst hsb => by
      rcases Option.isSome_iff_exists.mp hs with ⟨_, hb⟩
      dsimp only
      rw [hblk3 b hst, hmut_msg.2.1 b hsb]
      exact hro1.2.1 b (mem_lt_nextBlock hb))
    (fun b hst hsb hbid => by
      dsimp only
      rw [hblk3 b hst, hmut_msg.2.1 b hsb]
      exact allocAt_blocks_ne m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
        (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz_str (by decide) (Nat.mod_one _) hbid)
    (fun ht => hd_tot_ne_st ((ht.of_roExt hro1 (by rw [hsb0]; rfl)).of_mut hmut_msg
      (Or.inr ⟨Or.inr (by omega), Or.inr (by omega)⟩) ⟨sblk1, hsb1, h0, hsize⟩) hblk3)
    (fun p r c d h1 h2 hct => dx_ctv_of_mut hmut3 (fun off hp => Or.inl (by have := h1 off hp; omega))
      (dx_ctv_of_mut hmut_msg (fun off hp => absurd hp (h2 off)) (hct.roExt hro1)))




/-- `if (c) { strm->msg = "..."; state->mode = BAD; break; }` for a pure condition. -/
theorem dx_vc_if_bad {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {c : CExpr} {str : String} {P : Prop}
    (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hc : IfCore ctx rv sf sv s) (hev : CondEval ctx contracts s c P)
    (hbad : ∀ s' bid, IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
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
  refine dx_vc_bad_msg_fr hsz hc (fun s' bid hc' _ hr hst _ hin hrd hblk _ hfr hfr2 htf htb => ?_)
  dsimp only
  rw [Zlib.Proof.Infback.exitBlock_same_len (s := s') (by rw [hr, hregs0])
    (by rw [hst, hstk0])]
  exact hbad s' bid hc' hin hrd hblk hfr hfr2 htf htb

/-- `if (c) { strm->msg = "..."; state->mode = BAD; break; }` for a pure condition (exports the
literal's C string). -/
theorem dx_vc_if_badS {ctx : IfCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IfRegs} {sf : IfFields} {sv : IfStkVals} {s : SymState} {k : ContPost}
    {c : CExpr} {str : String} {P : Prop}
    (hsz : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hc : IfCore ctx rv sf sv s) (hev : CondEval ctx contracts s c P)
    (hbad : ∀ s' bid, IfCore ctx rv { sf with mode := BitVec.ofNat 32 M_BAD } sv s' →
      ctx.mIn.blocks bid = none →
      readField? ctx.prog.tags s'.mem ctx.strm "z_stream_s" "msg" = some (.ptr bid 0) →
      (∃ blk, s'.mem.blocks bid = some blk ∧ blk.kind = .global ∧ blk.perm = .ro) →
      (∀ b, (s.mem.blocks b).isSome = true → b ≠ ctx.iw.stBid → b ≠ ctx.sb →
        s'.mem.blocks b = s.mem.blocks b) →
      (∀ b, b ≠ ctx.iw.stBid → b ≠ ctx.sb → b ≠ bid → s'.mem.blocks b = s.mem.blocks b) →
      (IfTotals ctx s.mem → IfTotals ctx s'.mem) →
      (∀ (p : Val) (r c : Nat) (d : Bool), (∀ off, p = .ptr ctx.iw.stBid off → 12 ≤ off.toInt) →
        (∀ off, p ≠ .ptr ctx.sb off) →
        CodeTableValid ctx.prog.tags s.mem p r c d → CodeTableValid ctx.prog.tags s'.mem p r c d) →
      CString s'.mem (.ptr bid 0) → k.onBreak s')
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
  exact hbad s' bid hc' hin hrd hblk hfr hfr2 htf htb hcs


end Zlib.Proof.InflateMain.Dx
