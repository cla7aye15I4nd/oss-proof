import Zlib.Proof.Infback.Env

/-!
# `Zlib.Proof.InfbackMacros` — `vcStmtList_bad_msg`, `inf_leave_vc`, and Bit Macro VCs

Provides:
1. `vcStmtList_bad_msg`: `strm->msg = (z_const char *)str; state->mode = BAD; break;`
2. `inf_leave_vc`: `inf_leave:` epilogue (`if (left < state->wsize) out(...); strm->...; return ret;`)
3. Pure bit-manipulation macro VCs (`vc_initbits`, `vc_bytebits`, `vc_dropbits_expr`, `vc_bits_expr`).
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-! ## 1. `vcStmtList_bad_msg` & `inf_leave_vc` -/

private theorem allocAt_roExt (m : Mem) (bid : BlockId) (hle : m.nextBlock ≤ bid)
    (sz al : Nat) (base : UInt64) (init : Nat → MemByte)
    (hsz : sz < ptrDiffLimit) (hal : al > 0) (hba : base.toNat % al = 0) :
    ROExt m (allocAt m bid hle sz al .ro .global base init hsz hal hba) := by
  refine ⟨by rw [allocAt_nextBlock]; exact Nat.le_trans hle (Nat.le_succ bid),
    fun b hb => allocAt_blocks_ne m bid hle sz al .ro .global base init hsz hal hba
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hle)),
    fun b blk hge hs => ?_⟩
  by_cases heq : b = bid
  · subst heq; rw [allocAt_blocks_eq] at hs; injection hs with hblk; subst hblk; exact ⟨rfl, rfl⟩
  · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ heq, m.fresh b hge] at hs; cases hs

/-- Step `strm->msg = (z_const char *)str; state->mode = BAD; break;` from any `IbCore` state. -/
theorem vcStmtList_bad_msg {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState}
    {k : ContPost} {str : String}
    (hsz_str : str.utf8ByteSize + 1 < ptrDiffLimit)
    (hc : IbCore ctx strict rv sf sv s)
    (hk_brk : ∀ s',
      IbCore ctx strict rv { sf with mode := MODE_BAD } sv s' →
      s'.os = s.os →
      s'.regs = mkIbRegs ctx rv →
      s'.stack = ctx.stkEnv →
      k.onBreak s') :
    vcStmtListGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      [ .expr (.assign .eq (.arrow (.var "strm") "msg")
          (.cast (.ptr (.const_ (.int .i8))) (.strLit str))),
        .expr (.assign .eq (.arrow (.var "state") "mode") (.var "BAD")),
        .breakStmt ] := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_strm : (mkIbRegs ctx rv).lookup "strm" = some (.ptr ctx.sb 0, strmParamTy) := rfl
  rw [hlu_strm]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_msg : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "msg" =
      some (48, .ptr (.const_ (.int .i8))) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "msg" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_msg]
  dsimp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_cast_mk, vcExprR_strLit_mk]
  unfold vcStrLit
  refine ⟨hsz_str, fun bid hle base => ?_⟩
  let m1 := allocAt m bid hle (str.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((str.toUTF8[i]?).getD 0)) hsz_str (by decide) (Nat.mod_one _)
  have hro1 : ROExt m m1 := allocAt_roExt m bid hle _ 1 base _ hsz_str (by decide) (Nat.mod_one _)
  have hc1 := hc.step_roExt hro1
  dsimp only [vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, vcAssignPlaceFinish,
    Sem.assignOpToBin?]
  rcases hc1.sb_tc with ⟨_, _, sblk1, hinj1, hsb1, hsp1, hsin1, hsal1⟩; cases hinj1
  have h48 : Int64.ofInt ((0 : Int64).toInt + (48 : Nat)) = 48 := rfl
  rw [h48]
  have hsz_z : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 :=
    (zStreamLayoutOK_of_init ctx.h).sizeEq
  have hal_z : alignofTy ctx.prog.tags (.structTy "z_stream_s") = 8 :=
    (zStreamLayoutOK_of_init ctx.h).alignEq
  have hsz_p : sizeofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := by
    unfold sizeofTy sizeofAux; rfl
  have hal_p : alignofTy ctx.prog.tags (.ptr (.const_ (.int .i8))) = 8 := by
    unfold alignofTy alignofAux; rfl
  have hin48 : Mem.inBounds sblk1 48 (sizeofTy ctx.prog.tags (.ptr (.const_ (.int .i8)))) = true := by
    have hbnd := inBounds_iff.mp hsin1
    rw [hsz_z] at hbnd
    have h48tn : (48 : Int64).toInt.toNat = 48 := rfl
    rw [inBounds_iff, h48tn, hsz_p]; refine ⟨by decide, by omega⟩
  have hal48 : Mem.isAligned sblk1 48 (alignofTy ctx.prog.tags (.ptr (.const_ (.int .i8)))) = true := by
    rw [hal_z] at hsal1; rw [hal_p]
    unfold Mem.isAligned at hsal1 ⊢
    have h0 : (0 : Int64).toInt = 0 := rfl
    have h48i : (48 : Int64).toInt = 48 := rfl
    rw [h0] at hsal1; rw [h48i]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsal1 ⊢
    exact ⟨⟨by decide, by decide⟩, by omega⟩
  obtain ⟨m2, hwr_msg, _, hmut_msg⟩ :=
    writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags) (off := 48) (ty := .ptr (.const_ (.int .i8)))
      (v := .ptr bid 0) hsb1 hsp1 hin48 hal48 rfl (Or.inr ⟨bid, 0, rfl⟩)
  have htn48 : (48 : Int64).toInt.toNat = 48 := rfl
  rw [htn48, hsz_p] at hmut_msg
  have hc2 := hc1.step_sb_mut hmut_msg (Or.inl (by decide))
  refine ⟨⟨sblk1, hsb1⟩, (fun _ hp => by cases hp), Or.inr ⟨bid, 0, rfl⟩, ?_⟩
  rw [hwr_msg]
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  have hlu_bad_r : (mkIbRegs ctx rv).lookup "BAD" = none := rfl
  have hlu_bad_s : ctx.stkEnv.lookup "BAD" = none := rfl
  have hlu_bad_g : ctx.baseEnv.lookup "BAD" = none := by
    simp only [IbCtx.baseEnv, List.cons_append, List.nil_append]
    rw [lookup_cons_ne _ (by decide)]
    exact ctx.h.base.gEnv_lookup_none "BAD" (by decide)
  have henum_bad : Sem.enumConst? ctx.prog.tags "BAD" = some 16209 := by
    rw [ctx.h.prog_tags_eq]; exact enumConst_BAD
  rw [hlu_st]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_mode : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "mode" =
      some (8, .typedef "inflate_mode" (.int .u32)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "mode" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_mode]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_var_mk, hlu_bad_r, vcVarCont_none]
  rw [hlu_bad_s, hlu_bad_g, henum_bad]
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?, vcCast, vcPureCast?, CTy.unqual,
    CTy.isVoid, CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum,
    Sem.ofIntCast]
  have h8 : Int64.ofInt ((0 : Int64).toInt + (8 : Nat)) = 8 := rfl
  rw [h8]
  have hbv_bad : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 16209).toInt =
      BitVec.ofNat 32 MODE_BAD := rfl
  rw [hbv_bad]
  obtain ⟨stblk2, hstb2, _⟩ := hc2.ibw_inv.1
  have hsz_m : sizeofTy ctx.prog.tags (.typedef "inflate_mode" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have hal_m : alignofTy ctx.prog.tags (.typedef "inflate_mode" (.int .u32)) = 4 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ _
  obtain ⟨m3, hwr_mode, hrd_mode, hmut_mode⟩ :=
    writeVal_state_scalar (m := m2) hc2.ibw_inv 8 (.typedef "inflate_mode" (.int .u32))
      (.int .u32 (BitVec.ofNat 32 MODE_BAD)) (by rw [hsz_m]; decide)
      ⟨2, by rw [hal_m]⟩ (by rw [hal_m]) rfl ⟨_, rfl⟩
  rw [hsz_m] at hmut_mode
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ⟨_, rfl⟩, ?_⟩
  change Sem.writeVal m2 ctx.ibw.stBid 8 (.typedef "inflate_mode" (.int .u32))
    (.int .u32 (BitVec.ofNat 32 MODE_BAD)) = some m3 at hwr_mode
  rw [hwr_mode]
  dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
  have hsf3 : IbStateAt ctx m3 { sf with mode := MODE_BAD } := by
    rcases hc2.state_at with ⟨_, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
      _, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
    have hdisj := fun off ty (hlo : 12 ≤ off) (hhi : off + sizeofTy ctx.prog.tags ty ≤ 808) =>
      state_readVal_disj (m1 := m2) hc2.ibw_inv hmut_mode off ty hhi (Or.inr hlo)
    have hrd_u32 : Sem.readVal ctx.prog.tags m3 ctx.ibw.stBid 8 (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 MODE_BAD)) := by
      simpa [Sem.readVal, CTy.unqual] using hrd_mode
    exact ⟨(by decide : MODE_BAD < 2 ^ 32), b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
      hrd_u32,
      (hdisj 12 _ (by decide) (by rw [sizeofTy_int]; decide)).trans r2,
      (hdisj 76 _ (by decide) (by rw [sizeofTy_int]; decide)).trans r3,
      IbRdK.congr (hdisj 108 _ (by decide) (by rw [sizeofTy_int]; decide)) r4,
      IbRdK.congr (hdisj 112 _ (by decide) (by rw [sizeofTy_int]; decide)) r5,
      IbRdK.congr (hdisj 116 _ (by decide) (by rw [sizeofTy_int]; decide)) r6,
      IbRdK.congr (hdisj 120 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r7,
      IbRdK.congr (hdisj 128 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r8,
      IbRdK.congr (hdisj 136 _ (by decide) (by rw [sizeofTy_int]; decide)) r9,
      IbRdK.congr (hdisj 140 _ (by decide) (by rw [sizeofTy_int]; decide)) r10,
      IbRdK.congr (hdisj 144 _ (by decide) (by rw [sizeofTy_int]; decide)) r11,
      IbRdK.congr (hdisj 148 _ (by decide) (by rw [sizeofTy_int]; decide)) r12,
      IbRdK.congr (hdisj 152 _ (by decide) (by rw [sizeofTy_int]; decide)) r13,
      IbRdK.congr (hdisj 156 _ (by decide) (by rw [sizeofTy_int]; decide)) r14,
      IbRdK.congr (hdisj 160 _ (by decide) (by rw [sizeofTy_ptr]; decide)) r15⟩
  obtain ⟨_, _, hwin_ne_st⟩ := ctx.blocks_disj
  have hc3 := hc2.step_st_mut hmut_mode (Or.inl (by decide)) hsf3
    (hc2.win_ok.congr_win (hmut_mode.2.1 _ hwin_ne_st))
  exact hk_brk _ hc3 rfl rfl rfl

def infbackFnStmts : List CStmt :=
  match infbackTU_fn_inflateBack.body with
  | .block ss => ss
  | _ => []

theorem infbackBody_eq : infbackTU_fn_inflateBack.body = .block infbackFnStmts := rfl

def infbackLeaveRaw : List CStmt := infbackFnStmts.drop 26

def infbackLeaveNoLblRaw : List CStmt := infbackFnStmts.drop 27

theorem infbackLeaveRaw_eq :
    infbackLeaveRaw = .labelStmt "inf_leave" .nop :: infbackLeaveNoLblRaw := rfl

def infbackAnnCfg0 : AnnConfig :=
  { stkVars := ["last", "here", "next"], loops := fun _ => none, joins := fun _ => none }

def infbackLeaveAnn : List AnnStmt :=
  (annotateInfbackListAux infbackAnnCfg0 0 0 infbackLeaveNoLblRaw).1

theorem erase_infbackLeaveAnn : AnnStmt.eraseList infbackLeaveAnn = infbackLeaveNoLblRaw :=
  erase_annotateInfbackList infbackAnnCfg0 0 0 infbackLeaveNoLblRaw

theorem infbackLeaveAnn_drop1_eq :
    infbackLeaveAnn.drop 1 =
      [ .expr (.assign .eq (.arrow (.var "strm") "next_in") (.var "next")),
        .expr (.assign .eq (.arrow (.var "strm") "avail_in") (.var "have")),
        .returnStmt (some (.var "ret")) ] := rfl

theorem infbackLeaveAnn_cons_eq :
    infbackLeaveAnn =
      (annotateInfbackAux infbackAnnCfg0 0 0 (infbackLeaveNoLblRaw[0]!)).1 ::
        infbackLeaveAnn.drop 1 := rfl

theorem vcBinary_lt_u32_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 bv2 : BitVec IntKind.u32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .lt (.int .u32 bv1) (.int .u32) (.int .u32 bv2) (.int .u32) K =
      (True ∧ K (.int .i32 (if Sem.cmpOrd .lt (bv1.toNat : Int) (bv2.toNat : Int) then 1 else 0)) (.int .i32)) := by
  have hb1 : (BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat = bv1.toNat := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hb2 : (BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int)).toNat = bv2.toNat := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (True ∧ K (.int .i32 (if Sem.cmpOrd .lt ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat : Int)
    ((BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int)).toNat : Int) then 1 else 0)) (.int .i32)) = _
  rw [hb1, hb2]

theorem vcBinary_eq_i32_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 bv2 : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .eq (.int .i32 bv1) (.int .i32) (.int .i32 bv2) (.int .i32) K =
      (True ∧ K (.int .i32 (if Sem.cmpOrd .eq bv1.toInt bv2.toInt then 1 else 0)) (.int .i32)) := by
  have hb1 : (BitVec.ofInt IntKind.i32.bits bv1.toInt).toInt = bv1.toInt := by
    rw [BitVec.ofInt_toInt]
  have hb2 : (BitVec.ofInt IntKind.i32.bits bv2.toInt).toInt = bv2.toInt := by
    rw [BitVec.ofInt_toInt]
  change (True ∧ K (.int .i32 (if Sem.cmpOrd .eq (BitVec.ofInt IntKind.i32.bits bv1.toInt).toInt
    (BitVec.ofInt IntKind.i32.bits bv2.toInt).toInt then 1 else 0)) (.int .i32)) = _
  rw [hb1, hb2]

theorem vcBinary_sub_u32_u32_early {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 bv2 : BitVec IntKind.u32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub (.int .u32 bv1) (.int .u32) (.int .u32 bv2) (.int .u32) K =
      ((false = true → IntKind.u32.inRange
        ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat -
         (BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int)).toNat) = true) ∧
       K (.int .u32 (bv1 - bv2)) (.int .u32)) := by
  have hb1 : BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hb2 : BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int) = bv2 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change ((false = true → IntKind.u32.inRange
      ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat -
       (BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int)).toNat) = true) ∧
    K (.int .u32 (BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) -
      BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int))) (.int .u32)) = _
  rw [hb1, hb2]

theorem inf_leave_vc {ctx : IbCtx} {strict : Bool}
    {s : SymState} {k : ContPost} {args : List Val}
    (hgoto : GotoLeavePost ctx strict s)
    (hargs : ∃ a1 a2 a3 a4, args = [.ptr ctx.sb 0, a1, a2, a3, a4])
    (hk_ret : ∀ r m_ret os_ret,
      (∃ owned' v',
        inflateBack_contract.post ctx.prog.tags ctx.owned ctx.v ctx.mInit args (.int .i32 r) m_ret v' ∧
        ZlibInv ctx.prog ctx.gEnv ctx.m0 ctx.os0 v' owned' m_ret os_ret ∧
        OwnedFresh ctx.mInit ctx.owned owned' ∧
        OSStepPreserved ctx.mInit ctx.osInit os_ret ∧
        FramePreserved ctx.mInit m_ret (fun b =>
          ctx.owned b ∨ owned' b ∨
          inflateBack_contract.modSet ctx.prog.tags ctx.owned ctx.v ctx.mInit args b ∨
          (ctx.userWrite b ∨ ctx.userIn b) ∨ b = ctx.osInit.errnoBlk ∨
          ctx.osInit.strerrorBlk = some b ∨ os_ret.strerrorBlk = some b) ∧
        NoHeapLeak ctx.mInit m_ret owned' ∧
        (v'.isEmpty → ∀ b, ¬ owned' b)) →
      k.onReturn (.int .i32 r) m_ret os_ret) :
    vcStmtListGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.outSpecs)
      ctx.baseEnv (.int .i32) k s infbackLeaveAnn := by
  rcases s with ⟨regs, stk, m, os⟩
  rcases hgoto with ⟨rv, sf, sv, r0, hrv_ret, hc⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have htail : ∀ (rv1 : IbRegs) (m1 : Mem) (os1 : OSState) (r1 : BitVec 32),
      rv1.ret = .int .i32 r1 →
      IbCore ctx strict rv1 sf sv { regs := mkIbRegs ctx rv1, stack := ctx.stkEnv, mem := m1, os := os1 } →
      vcStmtListGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.outSpecs)
        ctx.baseEnv (.int .i32) k
        { regs := mkIbRegs ctx rv1, stack := ctx.stkEnv, mem := m1, os := os1 }
        [ .expr (.assign .eq (.arrow (.var "strm") "next_in") (.var "next")),
          .expr (.assign .eq (.arrow (.var "strm") "avail_in") (.var "have")),
          .returnStmt (some (.var "ret")) ] := by
    intro rv1 m1 os1 r1 hr1 hc1
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    unfold vcExprDiscard vcExprL vcExprR
    have hlu_strm : (mkIbRegs ctx rv1).lookup "strm" = some (.ptr ctx.sb 0, strmParamTy) := rfl
    have hlu_nx_r : (mkIbRegs ctx rv1).lookup "next" = none := rfl
    have hlu_nx_s : ctx.stkEnv.lookup "next" = some (ctx.nextBid, u8ConstPtrTy) := rfl
    rw [hlu_strm]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    have hfl_ni : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "next_in" =
        some (0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) :=
      (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
        (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
        (by zlib_schema_field_tac : zStreamSchema.field? "next_in" = some _)
    dsimp only [CTy.decay, CTy.unqual]
    rw [hfl_ni]
    simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
    rw [vcExprR_var_mk, hlu_nx_r, vcVarCont_none]
    rw [hlu_nx_s]
    obtain ⟨⟨nblk, hnb, _⟩, hrn, _, _⟩ := hc1.stk_at
    unfold vcReadHeapPlace
    dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
    rw [hrn]
    refine ⟨rfl, ⟨nblk, hnb⟩, (fun _ hp => by cases hp), ?_⟩
    unfold vcAssignPlaceFinish
    have h0 : Int64.ofInt ((0 : Int64).toInt + (0 : Nat)) = 0 := rfl
    rw [h0]
    rcases hc1.sb_tc with ⟨_, _, sblk1, hinj1, hsb1, hsp1, hsin1, hsal1⟩; cases hinj1
    have hsz_z : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 :=
      (zStreamLayoutOK_of_init ctx.h).sizeEq
    have hal_z : alignofTy ctx.prog.tags (.structTy "z_stream_s") = 8 :=
      (zStreamLayoutOK_of_init ctx.h).alignEq
    let niTy : CTy := .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))
    have hsz_p : sizeofTy ctx.prog.tags niTy = 8 := sizeofTy_ptr _ _
    have hal_p : alignofTy ctx.prog.tags niTy = 8 := by unfold alignofTy alignofAux; rfl
    have htn0 : (0 : Int64).toInt.toNat = 0 := rfl
    have hin0 : Mem.inBounds sblk1 0 (sizeofTy ctx.prog.tags niTy) = true := by
      have hb := inBounds_iff.mp hsin1; rw [hsz_z, htn0] at hb
      rw [inBounds_iff, htn0, hsz_p]; exact ⟨by decide, by omega⟩
    have hal0 : Mem.isAligned sblk1 0 (alignofTy ctx.prog.tags niTy) = true := by
      rw [hal_p]; simpa [hal_z] using hsal1
    have hvt_nx : ValScalarTyped niTy sv.next := by
      simpa [ValScalarTyped, CTy.unqual] using hc1.in_buf.1
    have hcast_nx : vcPureCast? niTy sv.next = some sv.next := by
      rcases hc1.in_buf.1 with hnx | ⟨_, _, hnx⟩ <;> rw [hnx] <;> rfl
    obtain ⟨m2, hwr_ni, _, hmut_ni⟩ :=
      writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags) (m := m1) (off := 0) (ty := niTy)
        hsb1 hsp1 hin0 hal0 rfl hvt_nx
    rw [htn0, hsz_p] at hmut_ni
    have hc2 := hc1.step_sb_mut hmut_ni (Or.inl (by decide))
    dsimp only [Sem.assignOpToBin?, vcCast]
    rw [hcast_nx]
    refine ⟨⟨sblk1, hsb1⟩, (fun _ hp => by cases hp), hvt_nx, ?_⟩
    rw [hwr_ni]
    dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    unfold vcExprDiscard vcExprL vcExprR
    rw [hlu_strm]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    have hfl_ai : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "avail_in" =
        some (8, .typedef "uInt" (.int .u32)) :=
      (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
        (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
        (by zlib_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
    dsimp only [CTy.decay, CTy.unqual]
    rw [hfl_ai]
    simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
    have hlu_hv : (mkIbRegs ctx rv1).lookup "have" =
        some (.int .u32 (BitVec.ofNat 32 rv1.have_), .int .u32) := rfl
    rw [vcExprR_var_mk, hlu_hv, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    unfold vcAssignPlaceFinish
    have h8 : Int64.ofInt ((0 : Int64).toInt + (8 : Nat)) = 8 := rfl
    rw [h8]
    rcases hc2.sb_tc with ⟨_, _, sblk2, hinj2, hsb2, hsp2, hsin2, hsal2⟩; cases hinj2
    let aiTy : CTy := .typedef "uInt" (.int .u32)
    have hsz_u32 : sizeofTy ctx.prog.tags aiTy = 4 := by
      rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
    have hal_u32 : alignofTy ctx.prog.tags aiTy = 4 := by
      rw [← alignofTy_unqual]; exact alignofTy_int _ _
    have htn8 : (8 : Int64).toInt.toNat = 8 := rfl
    have hin8 : Mem.inBounds sblk2 8 (sizeofTy ctx.prog.tags aiTy) = true := by
      have hb := inBounds_iff.mp hsin2; rw [hsz_z, htn0] at hb
      rw [inBounds_iff, htn8, hsz_u32]; exact ⟨by decide, by omega⟩
    have hal8 : Mem.isAligned sblk2 8 (alignofTy ctx.prog.tags aiTy) = true := by
      rw [hal_z] at hsal2; rw [hal_u32]
      unfold Mem.isAligned at hsal2 ⊢
      have h0i : (0 : Int64).toInt = 0 := rfl
      have h8i : (8 : Int64).toInt = 8 := rfl
      rw [h0i] at hsal2; rw [h8i]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsal2 ⊢
      exact ⟨⟨by decide, by decide⟩, by omega⟩
    obtain ⟨m3, hwr_ai, _, hmut_ai⟩ :=
      writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags) (m := m2) (off := 8) (ty := aiTy)
        (v := .int .u32 (BitVec.ofNat 32 rv1.have_)) hsb2 hsp2 hin8 hal8 rfl ⟨_, rfl⟩
    rw [htn8, hsz_u32] at hmut_ai
    have hc3 := hc2.step_sb_mut hmut_ai (Or.inl (by decide))
    simp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.ofIntCast, CTy.unqual, CTy.isVoid,
      CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum, BitVec.ofInt_natCast]
    dsimp only [IntKind.bits]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine ⟨⟨sblk2, hsb2⟩, (fun _ hp => by cases hp), ⟨_, rfl⟩, ?_⟩
    rw [hwr_ai]
    dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_var_mk]
    have hlu_ret : (mkIbRegs ctx rv1).lookup "ret" = some (.int .i32 r1, .int .i32) := by
      simp [mkIbRegs, hr1]
    rw [hlu_ret, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    simp only [vcCast, vcPureCast?, Sem.ofIntCast, CTy.unqual, CTy.isVoid, CTy.intKind?,
      IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum]
    dsimp only [IntKind.bits]
    rw [BitVec.ofInt_toInt]
    have hsb_not : ctx.sb ∉ ctx.stkBlks := by
      obtain ⟨h1, h2, h3⟩ := IbFrame.sb_ne_stk ctx; simp [IbCtx.stkBlks, h1, h2, h3]
    have hst_not : ctx.ibw.stBid ∉ ctx.stkBlks := by
      obtain ⟨h1, h2, h3⟩ := IbFrame.st_ne_stk ctx; simp [IbCtx.stkBlks, h1, h2, h3]
    have hwin_not : ctx.ibw.winBid ∉ ctx.stkBlks := by
      obtain ⟨h1, h2, h3⟩ := IbFrame.win_ne_stk ctx; simp [IbCtx.stkBlks, h1, h2, h3]
    have hsb_fr := freeStack_blocks_not_mem m3 ctx.stkBlks hsb_not
    have hst_fr := freeStack_blocks_not_mem m3 ctx.stkBlks hst_not
    have hwin_fr := freeStack_blocks_not_mem m3 ctx.stkBlks hwin_not
    have hibw_exit : InflateBackInv ctx.prog.tags (m3.freeStack ctx.stkBlks) (.ptr ctx.sb 0) ctx.ibw :=
      InflateBackInv.congr_blocks (m1 := m3) hst_fr (Writable.congr_block hwin_fr hc3.ibw_inv.2.2.2.2.2.1)
        ⟨readField?_congr_block _ hsb_fr, readField?_congr_block _ hsb_fr,
         readField?_congr_block _ hsb_fr, readField?_congr_block _ hsb_fr⟩ hc3.ibw_inv
    change k.onReturn (.int .i32 r1) (m3.freeStack ctx.stkBlks) os1
    exact hk_ret r1 _ os1 (hc3.frame.exit_to_contractPost hargs hibw_exit (fun _ => rfl))
  rw [infbackLeaveAnn_cons_eq, infbackLeaveAnn_drop1_eq, vcStmtListGen_cons_mk]
  obtain ⟨raw1, raw5, hs0_eq⟩ : ∃ r1 r5,
      (annotateInfbackAux infbackAnnCfg0 0 0 (infbackLeaveNoLblRaw[0]!)).1 =
      .ifStmt (.binary .lt (.var "left") (.arrow (.var "state") "wsize"))
        (.block [.ifStmt (.logAnd
          (.call (.var "out") [.var "out_desc", .arrow (.var "state") "window",
            .binary .sub (.arrow (.var "state") "wsize") (.var "left")])
          (.binary .eq (.var "ret") (.lit 1 .i32 .none .dec r1)))
          (.expr (.assign .eq (.var "ret")
            (.paren (.unary .neg (.lit 5 .i32 .none .dec r5))))) none]) none := ⟨_, _, rfl⟩
  rw [hs0_eq, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  have hlu_left : (mkIbRegs ctx rv).lookup "left" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.left), .int .u32) := rfl
  have hlu_st : (mkIbRegs ctx rv).lookup "state" =
      some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_left, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  unfold vcExprR
  rw [vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_ws : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wsize" =
      some (72, .int .u32) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "wsize" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_ws]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  obtain ⟨stblk, hstb, _⟩ := hc.ibw_inv.1
  have hrd_ws : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 72 (.int .u32) =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ ctx.ibw.wbits))) := by
    have hws_nf := hc.ibw_inv.2.2.2.2.2.2.2.2.2.2.2.2.1
    unfold readNatField? at hws_nf
    rw [readField?_inflate_state_eq] at hws_nf
    dsimp only at hws_nf
    have h72o : Int64.ofNat 72 = (72 : Int64) := rfl
    rw [h72o] at hws_nf
    cases hr : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 72 (.int .u32) with
    | none => simp [hr] at hws_nf
    | some v =>
      rcases v with _ | _ | ⟨ik, bv⟩ | _ | _ | _
      all_goals try (simp [hr] at hws_nf; done)
      have hik : ik = .u32 := by
        unfold Sem.readVal at hr
        rw [hstb] at hr
        dsimp only [CTy.unqual, CTy.intKind?, bind, Option.bind] at hr
        cases hal : Mem.isAligned stblk 72 IntKind.u32.align
        · simp [hal, guard] at hr
        · cases hrb : m.readBytes ctx.ibw.stBid 72 IntKind.u32.bytes with
          | none => simp [hal, hrb, guard] at hr
          | some bs =>
            cases hdec : Mem.decodeInt .u32 bs with
            | none => simp [hal, hrb, hdec, guard] at hr
            | some _ =>
              simp only [hal, hrb, hdec, guard, pure, ↓reduceIte, Option.some.injEq] at hr
              injection hr with hik _
              exact hik.symm
      subst hik
      simp only [hr, bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq] at hws_nf
      congr 2
      apply BitVec.eq_of_toNat_eq
      have hwb15 := hc.ibw_inv.2.2.2.2.1
      have hws_lt : 2 ^ ctx.ibw.wbits < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [hws_nf]
      dsimp only [IntKind.bits]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hws_lt]
  have h72 : Int64.ofInt ((0 : Int64).toInt + (72 : Nat)) = 72 := rfl
  rw [h72, hrd_ws]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [CTy.decay]
  rw [vcBinary_lt_u32_u32]
  refine ⟨trivial, ?_⟩
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun _ => ?_, fun _ => htail rv m os r0 hrv_ret hc⟩
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk,
    vcExprR_logAnd_mk]
  have hlu_out : (mkIbRegs ctx rv).lookup "out" = some (.fnPtr ctx.outSym, outFuncParamTy) := rfl
  have hlu_od : (mkIbRegs ctx rv).lookup "out_desc" = some (ctx.outDesc, .ptr .void) := rfl
  unfold vcExprR
  rw [vcExprR_var_mk, hlu_out, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  obtain ⟨c_out, hc_out_lu, hc_sym, hc_ret, hc_ptys, hc_var, hc_pre, hc_post⟩ :=
    contractsFor_lookup (strict := strict) ctx.outSpecs_outSym
  dsimp only [CTy.decay, CTy.unqual]
  rw [hc_out_lu]
  have hsym_eq : c_out.sym = ctx.outSym := hc_sym
  have hret_eq : (.int .i32 : CTy) = c_out.retTy := hc_ret.symm
  have hptys_eq : ([.ptr .void, .ptr (.int .u8), .int .u32] : List CTy).map CTy.unqual =
      c_out.paramTys.map CTy.unqual := by rw [hc_ptys]; rfl
  have hvar_eq : false = c_out.variadic := hc_var.symm
  refine ⟨hsym_eq, hret_eq, hptys_eq, hvar_eq, ?_⟩
  have hod_ne_undef : ctx.outDesc ≠ .undef := by
    rcases ctx.houtDesc_ty with h | ⟨_, _, h⟩ <;> rw [h] <;> exact Val.noConfusion
  unfold vcCallArgs; rw [vcExprR_var_mk, hlu_od, vcVarCont_some]
  refine ⟨by decide, by decide, hod_ne_undef, ?_⟩
  unfold vcCallArgs; unfold vcExprR; rw [vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl_win : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "window" =
      some (88, .ptr (.int .u8)) :=
    (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .structTy "inflate_state") rfl
      (by zlib_schema_field_tac : inflateStateSchema.field? "window" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_win]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have hrd_win : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 88 (.ptr (.int .u8)) =
      some (.ptr ctx.ibw.winBid ctx.ibw.winOff) := by
    have hw_f := hc.ibw_inv.2.2.2.2.2.2.2.2.2.2.1
    rw [readField?_inflate_state_eq] at hw_f
    exact hw_f
  have h88 : Int64.ofInt ((0 : Int64).toInt + (88 : Nat)) = 88 := rfl
  rw [h88, hrd_win]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  unfold vcCallArgs; dsimp only
  rw [vcExprR_binary_mk]; unfold vcExprR; rw [vcExprR_var_mk, hlu_st, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl_ws]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [h72, hrd_ws]
  refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only
  rw [vcExprR_var_mk, hlu_left, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay]
  rw [vcBinary_sub_u32_u32_early]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  unfold vcCallArgs
  dsimp only [List.nil_append, List.cons_append]
  rw [hc_ptys, hc_var]
  dsimp only [ibOutCbSpec2]
  let lenBv : BitVec IntKind.u32.bits :=
    BitVec.ofNat IntKind.u32.bits (2 ^ ctx.ibw.wbits) - BitVec.ofNat IntKind.u32.bits rv.left
  have hlb : Sem.ofIntCast .u32 (lenBv.toNat : Int) = .int .u32 lenBv := by
    dsimp only [Sem.ofIntCast]
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hco_all : Sem.coerceCallArgs m [.ptr .void, .ptr (.int .u8), .int .u32] false
      [(ctx.outDesc, .ptr .void), (.ptr ctx.ibw.winBid ctx.ibw.winOff, .ptr (.int .u8)),
       (.int .u32 lenBv, .int .u32)] =
      some [ctx.outDesc, .ptr ctx.ibw.winBid ctx.ibw.winOff, .int .u32 lenBv] := by
    rcases ctx.houtDesc_ty with hod | ⟨_, _, hod⟩ <;>
      simp [hod, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?,
        IntKind.signed, hlb, bind, Option.bind]
  rw [hco_all]
  refine ⟨hc_pre m os _ hc.bud_ok (hc.out_pre ⟨ctx.outDesc, _, lenBv, rfl⟩), fun outRv m_cb os_cb hpo_cb => ?_⟩
  rw [hc_post] at hpo_cb
  rcases hpo_cb with ⟨_, _, _, _, _, rfl, herr_cb, hstr_cb, hbud_cb, hnext_cb, hnhl_cb, hhk_cb, hpres_cb, hnew_cb⟩
  have hs_cb := hc.step_callback_preserve herr_cb hstr_cb (fun hb => by rwa [hbud_cb]) hnext_cb hpres_cb hnew_cb hnhl_cb hhk_cb
  have hexit_blk : ∀ s2 : SymState, s2.regs.length = 15 → s2.stack.length = 3 →
      s2.exitBlock (mkIbRegs ctx rv).length ctx.stkEnv.length = s2 :=
    fun _ hr2 hs2 => exitBlock_same_len hr2 hs2
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · have hlu_ret0 : (mkIbRegs ctx rv).lookup "ret" = some (.int .i32 r0, .int .i32) := by
      simp [mkIbRegs, hrv_ret]
    rw [vcExprR_binary_mk, vcExprR_var_mk, hlu_ret0, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, Sem.ofIntCast]
    rw [vcBinary_eq_i32_i32]
    refine ⟨trivial, ?_⟩
    dsimp only
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · refine ⟨fun _ => ?_, fun hbad => False.elim (hbad (by decide))⟩
      rw [vcStmtGen_expr_mk]
      unfold vcExprDiscard vcExprR
      dsimp only
      rw [hlu_ret0]
      dsimp only
      rw [vcExprR_unary_mk, vcExprR_lit_mk]
      dsimp only
      rw [hlu_ret0]
      unfold vcUnary vcIntUnOp
      have hp_i32 : IntKind.i32.promote = .i32 := rfl
      simp only [Sem.ofIntCast, hp_i32,
        IntKind.signed, IntKind.inRange, ↓reduceIte, valIntNum]
      refine ⟨fun _ => by decide, by decide, by decide, trivial, ?_⟩
      simp only [Sem.assignOpToBin?, vcCast, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?,
        IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum, ValScalarTyped]
      refine ⟨⟨_, rfl⟩, fun bv' hbv' => ?_⟩
      subst hbv'
      let rv_buf : IbRegs := { rv with ret := .int .i32 (BitVec.ofInt 32 (-5)) }
      have hgoal := htail rv_buf m_cb os_cb (BitVec.ofInt 32 (-5)) rfl
        (hs_cb.with_regs rv_buf (Or.inl ⟨_, rfl⟩) hs_cb.len_ty hs_cb.from_ty hs_cb.copy_ty
          hs_cb.bits_le hs_cb.hold_lt hs_cb.have_lt hs_cb.in_buf hs_cb.win_ok)
      rw [hexit_blk _ rfl rfl]
      exact hgoal
    · refine ⟨fun hbad => False.elim (hbad rfl), fun _ => ?_⟩
      rw [hexit_blk _ rfl rfl]
      exact htail rv m_cb os_cb r0 hrv_ret hs_cb
  · refine ⟨fun hbad => False.elim (hbad rfl), fun _ => ?_⟩
    rw [hexit_blk _ rfl rfl]
    exact htail rv m_cb os_cb r0 hrv_ret hs_cb

/-! ## 2. Pure Bit-Manipulation Macro VCs (`INITBITS`, `BYTEBITS`, `DROPBITS`, `BITS`) -/

@[simp] theorem ik_promote_u32 : IntKind.u32.promote = .u32 := rfl
@[simp] theorem ik_promote_u64 : IntKind.u64.promote = .u64 := rfl
@[simp] theorem ik_promote_i32 : IntKind.i32.promote = .i32 := rfl
@[simp] theorem ik_promote_u8 : IntKind.u8.promote = .i32 := rfl
@[simp] theorem ik_promote_u16 : IntKind.u16.promote = .i32 := rfl
@[simp] theorem ik_ua_u32_i32 : IntKind.u32.usualArith .i32 = .u32 := rfl
@[simp] theorem ik_ua_i32_u32 : IntKind.i32.usualArith .u32 = .u32 := rfl
@[simp] theorem ik_ua_u32_u32 : IntKind.u32.usualArith .u32 = .u32 := rfl
@[simp] theorem ik_ua_i32_i32 : IntKind.i32.usualArith .i32 = .i32 := rfl
@[simp] theorem ik_ua_u64_u32 : IntKind.u64.usualArith .u32 = .u64 := rfl
@[simp] theorem ik_ua_u64_i32 : IntKind.u64.usualArith .i32 = .u64 := rfl

theorem vcBinary_shr_u64 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 : BitVec IntKind.u64.bits) (ik : IntKind) (bv2 : BitVec ik.bits)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .shr (.int .u64 bv1) (.int .u64) (.int ik bv2) (.int ik) K =
      ((0 ≤ valIntNum ik bv2 ∧ valIntNum ik bv2 < 64) ∧
       K (.int .u64 (bv1 >>> (valIntNum ik bv2).toNat)) (.int .u64)) := by
  have hb : BitVec.ofInt IntKind.u64.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change ((0 ≤ valIntNum ik bv2 ∧ valIntNum ik bv2 < 64) ∧
    K (.int .u64 (BitVec.ofInt IntKind.u64.bits (bv1.toNat : Int) >>> (valIntNum ik bv2).toNat)) (.int .u64)) = _
  rw [hb]

theorem vcBinary_shl_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 : BitVec IntKind.u32.bits) (ik : IntKind) (bv2 : BitVec ik.bits)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .shl (.int .u32 bv1) (.int .u32) (.int ik bv2) (.int ik) K =
      ((0 ≤ valIntNum ik bv2 ∧ valIntNum ik bv2 < 32) ∧
       K (.int .u32 (bv1 <<< (valIntNum ik bv2).toNat)) (.int .u32)) := by
  have hb : BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change ((0 ≤ valIntNum ik bv2 ∧ valIntNum ik bv2 < 32) ∧
    K (.int .u32 (BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) <<< (valIntNum ik bv2).toNat)) (.int .u32)) = _
  rw [hb]

theorem vcBinary_bitAnd_u32_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 : BitVec IntKind.u32.bits) (bv2 : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .bitAnd (.int .u32 bv1) (.int .u32) (.int .i32 bv2) (.int .i32) K =
      (True ∧ K (.int .u32 (bv1 &&& BitVec.ofInt IntKind.u32.bits bv2.toInt)) (.int .u32)) := by
  have hb : BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (True ∧ K (.int .u32 (BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) &&&
    BitVec.ofInt IntKind.u32.bits bv2.toInt)) (.int .u32)) = _
  rw [hb]

theorem vcBinary_bitAnd_u32_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 bv2 : BitVec IntKind.u32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .bitAnd (.int .u32 bv1) (.int .u32) (.int .u32 bv2) (.int .u32) K =
      (True ∧ K (.int .u32 (bv1 &&& bv2)) (.int .u32)) := by
  have hb1 : BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hb2 : BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int) = bv2 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (True ∧ K (.int .u32 (BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) &&&
    BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int))) (.int .u32)) = _
  rw [hb1, hb2]

theorem vcBinary_sub_u32_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 : BitVec IntKind.u32.bits) (bv2 : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub (.int .u32 bv1) (.int .u32) (.int .i32 bv2) (.int .i32) K =
      ((false = true → IntKind.u32.inRange
        ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat -
         (BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat) = true) ∧
       K (.int .u32 (bv1 - BitVec.ofInt IntKind.u32.bits bv2.toInt)) (.int .u32)) := by
  have hb : BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change ((false = true → IntKind.u32.inRange
      ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat -
       (BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat) = true) ∧
    K (.int .u32 (BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) -
      BitVec.ofInt IntKind.u32.bits bv2.toInt)) (.int .u32)) = _
  rw [hb]

theorem vcBinary_sub_u32_u32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 bv2 : BitVec IntKind.u32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub (.int .u32 bv1) (.int .u32) (.int .u32 bv2) (.int .u32) K =
      ((false = true → IntKind.u32.inRange
        ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat -
         (BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int)).toNat) = true) ∧
       K (.int .u32 (bv1 - bv2)) (.int .u32)) := by
  have hb1 : BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hb2 : BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int) = bv2 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change ((false = true → IntKind.u32.inRange
      ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat -
       (BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int)).toNat) = true) ∧
    K (.int .u32 (BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) -
      BitVec.ofInt IntKind.u32.bits (bv2.toNat : Int))) (.int .u32)) = _
  rw [hb1, hb2]

theorem vcCast_u64_id {m : Mem} (bv : BitVec IntKind.u64.bits) {K : Val → CTy → Prop} :
    vcCast m (.int .u64) (.int .u64 bv) K = K (.int .u64 bv) (.int .u64) := by
  have hb : BitVec.ofInt IntKind.u64.bits (bv.toNat : Int) = bv := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change K (.int .u64 (BitVec.ofInt IntKind.u64.bits (bv.toNat : Int))) (.int .u64) = _
  rw [hb]

theorem vcCast_u32_id {m : Mem} (bv : BitVec IntKind.u32.bits) {K : Val → CTy → Prop} :
    vcCast m (.int .u32) (.int .u32 bv) K = K (.int .u32 bv) (.int .u32) := by
  have hb : BitVec.ofInt IntKind.u32.bits (bv.toNat : Int) = bv := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change K (.int .u32 (BitVec.ofInt IntKind.u32.bits (bv.toNat : Int))) (.int .u32) = _
  rw [hb]

theorem valIntNum_promote_of_nat (ik : IntKind) {nbv : BitVec ik.bits} {n : Nat}
    (hn : n < 64) (h : valIntNum ik nbv = (n : Int)) :
    valIntNum ik.promote (BitVec.ofInt ik.promote.bits (valIntNum ik nbv)) = (n : Int) := by
  rw [h]
  cases ik
  · change valIntNum .i32 (BitVec.ofInt 32 (n : Int)) = (n : Int)
    simp only [valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte]
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  · change valIntNum .i32 (BitVec.ofInt 32 (n : Int)) = (n : Int)
    simp only [valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte]
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  · change valIntNum .i32 (BitVec.ofInt 32 (n : Int)) = (n : Int)
    simp only [valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte]
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  · change valIntNum .i32 (BitVec.ofInt 32 (n : Int)) = (n : Int)
    simp only [valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte]
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  · change valIntNum .i32 (BitVec.ofInt 32 (n : Int)) = (n : Int)
    simp only [valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte]
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  · change valIntNum .u32 (BitVec.ofInt 32 (n : Int)) = (n : Int)
    simp only [valIntNum, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · change valIntNum .i64 (BitVec.ofInt 64 (n : Int)) = (n : Int)
    simp only [valIntNum, IntKind.signed, IntKind.bits, ↓reduceIte]
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  · change valIntNum .u64 (BitVec.ofInt 64 (n : Int)) = (n : Int)
    simp only [valIntNum, IntKind.signed, IntKind.bits, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- `INITBITS()` (`do { hold = 0; bits = 0; } while (0);`). -/
theorem vc_initbits {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {sfx0 sfx1 sfx2 : LitSuffix} {lb0 lb1 lb2 : LitRadix} {raw0 raw1 raw2 : Option String}
    (hc : IbCore ctx strict rv sf sv s)
    (hk : ∀ s',
      IbCore ctx strict { rv with hold := 0, bits := 0 } sf sv s' →
      s'.mem = s.mem → s'.os = s.os →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.doWhileLoop
        (.block [
          .expr (.assign .eq (.var "hold") (.lit 0 .i32 sfx1 lb1 raw1)),
          .expr (.assign .eq (.var "bits") (.lit 0 .i32 sfx2 lb2 raw2)) ])
        (.lit 0 .i32 sfx0 lb0 raw0)
        (fun s0 _ s1 => s1 = s0) (fun _ => 0)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_h : (mkIbRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat 64 rv.hold), .int .u64) := rfl
  rw [hlu_h]
  simp only [Sem.ofIntCast, Sem.assignOpToBin?, vcCast, vcPureCast?, CTy.unqual, CTy.isVoid,
    CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum, ValScalarTyped]
  refine ⟨by decide, by decide, rfl, ⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  have h0_u64 : BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := rfl
  have hset_h : (mkIbRegs ctx rv).set "hold" (.int .u64 0) (.int .u64) =
      mkIbRegs ctx { rv with hold := 0 } := rfl
  rw [h0_u64, hset_h]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_b : (mkIbRegs ctx { rv with hold := 0 }).lookup "bits" =
      some (.int .u32 (BitVec.ofNat 32 rv.bits), .int .u32) := rfl
  rw [hlu_b]
  simp only [Sem.ofIntCast, Sem.assignOpToBin?, vcCast, vcPureCast?, CTy.unqual, CTy.isVoid,
    CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum, ValScalarTyped]
  refine ⟨by decide, by decide, rfl, ⟨_, rfl⟩, fun bv2 hbv2 => ?_⟩
  subst hbv2
  let rv' := { rv with hold := 0, bits := 0 }
  have h0_u32 : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt = 0 := rfl
  have hset_b : (mkIbRegs ctx { rv with hold := 0 }).set "bits" (.int .u32 0) (.int .u32) =
      mkIbRegs ctx rv' := rfl
  rw [h0_u32, hset_b]
  exact ⟨rfl, trivial, hk _
    (hc.with_regs rv' hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty
      (by dsimp [rv']; decide) (by dsimp [rv']; decide)
      hc.have_lt hc.in_buf hc.win_ok) rfl rfl⟩

/-- `BYTEBITS()` (`do { hold >>= bits & 7; bits -= bits & 7; } while (0);`). -/
theorem vc_bytebits {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {sfx0 sfx1 sfx2 : LitSuffix} {lb0 lb1 lb2 : LitRadix} {raw0 raw1 raw2 : Option String}
    (hc : IbCore ctx strict rv sf sv s)
    (hk : ∀ s',
      IbCore ctx strict
        { rv with hold := rv.hold / 2 ^ (rv.bits % 8), bits := rv.bits - rv.bits % 8 } sf sv s' →
      s'.mem = s.mem → s'.os = s.os →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.doWhileLoop
        (.block [
          .expr (.assign .shrEq (.var "hold") (.binary .bitAnd (.var "bits") (.lit 7 .i32 sfx1 lb1 raw1))),
          .expr (.assign .subEq (.var "bits") (.binary .bitAnd (.var "bits") (.lit 7 .i32 sfx2 lb2 raw2))) ])
        (.lit 0 .i32 sfx0 lb0 raw0)
        (fun s0 _ s1 => s1 = s0) (fun _ => 0)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hbits_lt32 : rv.bits < 2 ^ 32 := by have := hc.bits_le; omega
  have hrem_le : rv.bits % 8 ≤ rv.bits := Nat.mod_le _ _
  have hrem_lt32 : rv.bits % 8 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by omega)) (by decide)
  obtain ⟨hshr_nat, hhold'_lt⟩ :=
    bv64_dropbits_toNat hc.hold_lt (by have := hc.bits_le; omega) hrem_le
  have hand7 : BitVec.ofNat IntKind.u32.bits rv.bits &&&
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 7).toInt =
      BitVec.ofNat IntKind.u32.bits (rv.bits % 8) := by
    apply BitVec.eq_of_toNat_eq
    have h7 : (BitVec.ofInt 32 (BitVec.ofInt 32 7).toInt).toNat = 2 ^ 3 - 1 := rfl
    change (BitVec.ofNat 32 rv.bits &&& BitVec.ofInt 32 (BitVec.ofInt 32 7).toInt).toNat =
      (BitVec.ofNat 32 (rv.bits % 8)).toNat
    rw [BitVec.toNat_and, h7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits_lt32,
      Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 3 = 8 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt32]
  have hrem_toNat : (BitVec.ofNat IntKind.u32.bits (rv.bits % 8)).toNat = rv.bits % 8 := by
    change (BitVec.ofNat 32 (rv.bits % 8)).toNat = rv.bits % 8
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt32]
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_h : (mkIbRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  have hlu_b : (mkIbRegs ctx rv).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_h]
  dsimp only
  rw [vcExprR_var_mk, hlu_b, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  rw [vcBinary_bitAnd_u32_i32]
  refine ⟨trivial, ?_⟩
  rw [hand7, hlu_h]
  dsimp only [Sem.assignOpToBin?]
  refine ⟨by decide, by decide, rfl, Val.noConfusion, ?_⟩
  rw [vcBinary_shr_u64]
  have hv_rem : valIntNum .u32 (BitVec.ofNat IntKind.u32.bits (rv.bits % 8)) = ((rv.bits % 8 : Nat) : Int) := by
    change ((BitVec.ofNat IntKind.u32.bits (rv.bits % 8)).toNat : Int) = _; rw [hrem_toNat]
  rw [hv_rem, Int.toNat_natCast]
  have hrem_lt8 : rv.bits % 8 < 8 := Nat.mod_lt _ (by omega)
  refine ⟨⟨by omega, by change ((rv.bits % 8 : Nat) : Int) < 64; omega⟩, ?_⟩
  have hshr_eq : (BitVec.ofNat IntKind.u64.bits rv.hold >>> (rv.bits % 8)) =
      BitVec.ofNat IntKind.u64.bits (rv.hold / 2 ^ (rv.bits % 8)) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 rv.hold >>> (rv.bits % 8)).toNat =
      (BitVec.ofNat 64 (rv.hold / 2 ^ (rv.bits % 8))).toNat
    rw [hshr_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le hhold'_lt (Nat.pow_le_pow_right (by omega) (by have := hc.bits_le; omega)))]
  rw [hshr_eq, vcCast_u64_id]
  refine ⟨⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  let rv1 := { rv with hold := rv.hold / 2 ^ (rv.bits % 8) }
  have hset_h : (mkIbRegs ctx rv).set "hold"
      (.int .u64 (BitVec.ofNat IntKind.u64.bits (rv.hold / 2 ^ (rv.bits % 8)))) (.int .u64) =
      mkIbRegs ctx rv1 := rfl
  rw [hset_h]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_b1 : (mkIbRegs ctx rv1).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_b1]
  dsimp only
  rw [vcExprR_var_mk, hlu_b1, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  rw [vcBinary_bitAnd_u32_i32]
  refine ⟨trivial, ?_⟩
  rw [hand7, hlu_b1]
  dsimp only [Sem.assignOpToBin?]
  refine ⟨by decide, by decide, rfl, Val.noConfusion, ?_⟩
  rw [vcBinary_sub_u32_u32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hsub_eq : BitVec.ofNat IntKind.u32.bits rv.bits - BitVec.ofNat IntKind.u32.bits (rv.bits % 8) =
      BitVec.ofNat IntKind.u32.bits (rv.bits - rv.bits % 8) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 32 rv.bits - BitVec.ofNat 32 (rv.bits % 8)).toNat =
      (BitVec.ofNat 32 (rv.bits - rv.bits % 8)).toNat
    have hb_tn : (BitVec.ofNat 32 rv.bits).toNat = rv.bits := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits_lt32]
    have hr_tn : (BitVec.ofNat 32 (rv.bits % 8)).toNat = rv.bits % 8 := hrem_toNat
    have hd_tn : (BitVec.ofNat 32 (rv.bits - rv.bits % 8)).toNat = rv.bits - rv.bits % 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hr_tn, hb_tn]; exact hrem_le), hb_tn, hr_tn, hd_tn]
  rw [hsub_eq, vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv2 hbv2 => ?_⟩
  subst hbv2
  let rv' := { rv with hold := rv.hold / 2 ^ (rv.bits % 8), bits := rv.bits - rv.bits % 8 }
  have hset_b : (mkIbRegs ctx rv1).set "bits"
      (.int .u32 (BitVec.ofNat IntKind.u32.bits (rv.bits - rv.bits % 8))) (.int .u32) =
      mkIbRegs ctx rv' := rfl
  rw [hset_b]
  exact ⟨rfl, rfl, hk _
    (hc.with_regs rv' hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty
      (by dsimp [rv']; have := hc.bits_le; omega) hhold'_lt hc.have_lt hc.in_buf hc.win_ok) rfl rfl⟩

/-- `DROPBITS(e)` (`do { hold >>= (e); bits -= (unsigned)(e); } while (0);`) for any side-effect-free
integer expression `e` evaluating to `n ≤ rv.bits`. -/
theorem vc_dropbits_expr {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {e : CExpr} {ik : IntKind} {nbv : BitVec ik.bits} {n : Nat}
    {sfx0 : LitSuffix} {lb0 : LitRadix} {raw0 : Option String}
    (hc : IbCore ctx strict rv sf sv s)
    (hn_le : n ≤ rv.bits)
    (hnbv : valIntNum ik nbv = (n : Int))
    (he : ∀ (s0 : SymState)
        (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop),
      s0.regs.lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) →
      s0.stack = ctx.stkEnv → s0.mem = s.mem → s0.os = s.os →
      K (.int ik nbv) (.int ik) s0 [] [] →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s0 [] [] e K)
    (hk : ∀ s',
      IbCore ctx strict { rv with hold := rv.hold / 2 ^ n, bits := rv.bits - n } sf sv s' →
      s'.mem = s.mem → s'.os = s.os →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.doWhileLoop
        (.block [
          .expr (.assign .shrEq (.var "hold") (.paren e)),
          .expr (.assign .subEq (.var "bits") (.cast (.int .u32) (.paren e))) ])
        (.lit 0 .i32 sfx0 lb0 raw0)
        (fun s0 _ s1 => s1 = s0) (fun _ => 0)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  have hbits_lt32 : rv.bits < 2 ^ 32 := by have := hc.bits_le; omega
  have hn_lt64 : n < 64 := by have := hc.bits_le; omega
  have hn_lt32 : n < 2 ^ 32 := by omega
  obtain ⟨hshr_nat, hhold'_lt⟩ := bv64_dropbits_toNat hc.hold_lt (by have := hc.bits_le; omega) hn_le
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_h : (mkIbRegs ctx rv).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  rw [hlu_h]
  dsimp only
  refine he _ _ rfl rfl rfl rfl ?_
  rw [hlu_h]
  dsimp only [Sem.assignOpToBin?]
  refine ⟨by decide, by decide, rfl, Val.noConfusion, ?_⟩
  rw [vcBinary_shr_u64, hnbv, Int.toNat_natCast]
  refine ⟨⟨by omega, by change (n : Int) < 64; omega⟩, ?_⟩
  have hshr_eq : (BitVec.ofNat IntKind.u64.bits rv.hold >>> n) =
      BitVec.ofNat IntKind.u64.bits (rv.hold / 2 ^ n) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 rv.hold >>> n).toNat = (BitVec.ofNat 64 (rv.hold / 2 ^ n)).toNat
    rw [hshr_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le hhold'_lt (Nat.pow_le_pow_right (by omega) (by have := hc.bits_le; omega)))]
  rw [hshr_eq, vcCast_u64_id]
  refine ⟨⟨_, rfl⟩, fun bv1 hbv1 => ?_⟩
  subst hbv1
  let rv1 := { rv with hold := rv.hold / 2 ^ n }
  have hset_h : (mkIbRegs ctx rv).set "hold"
      (.int .u64 (BitVec.ofNat IntKind.u64.bits (rv.hold / 2 ^ n))) (.int .u64) =
      mkIbRegs ctx rv1 := rfl
  rw [hset_h]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprR
  have hlu_b1 : (mkIbRegs ctx rv1).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_b1]
  dsimp only
  rw [vcExprR_paren_mk]
  refine he _ _ rfl rfl rfl rfl ?_
  rw [hlu_b1]
  have hcast_n : vcCast m (.int .u32) (.int ik nbv) =
      fun K => K (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) (.int .u32) := by
    funext K
    unfold vcCast vcPureCast?
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
    rw [hnbv, BitVec.ofInt_natCast]
  rw [hcast_n]
  dsimp only [Sem.assignOpToBin?]
  refine ⟨by decide, by decide, rfl, Val.noConfusion, ?_⟩
  rw [vcBinary_sub_u32_u32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hsub_eq : BitVec.ofNat IntKind.u32.bits rv.bits - BitVec.ofNat IntKind.u32.bits n =
      BitVec.ofNat IntKind.u32.bits (rv.bits - n) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 32 rv.bits - BitVec.ofNat 32 n).toNat =
      (BitVec.ofNat 32 (rv.bits - n)).toNat
    rw [BitVec.toNat_sub_of_le
      (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt32,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits_lt32]; exact hn_le),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits_lt32,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt32,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hsub_eq, vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv2 hbv2 => ?_⟩
  subst hbv2
  let rv' := { rv with hold := rv.hold / 2 ^ n, bits := rv.bits - n }
  have hset_b : (mkIbRegs ctx rv1).set "bits"
      (.int .u32 (BitVec.ofNat IntKind.u32.bits (rv.bits - n))) (.int .u32) =
      mkIbRegs ctx rv' := rfl
  rw [hset_b]
  exact ⟨rfl, rfl, hk _
    (hc.with_regs rv' hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty
      (by dsimp [rv']; have := hc.bits_le; omega) hhold'_lt hc.have_lt hc.in_buf hc.win_ok) rfl rfl⟩

/-- `BITS(e)` (`((unsigned)hold & ((1U << (e)) - 1))`) for any side-effect-free integer expression `e`
evaluating to `n < 32`. -/
theorem vc_bits_expr {ctx : IbCtx} {contracts : ContractEnv}
    {rv : IbRegs} {s : SymState} {mv : List String} {mh : List (BlockId × Int64 × Nat)}
    {e : CExpr} {ik : IntKind} {nbv : BitVec ik.bits} {n : Nat}
    {sfx1 sfx2 : LitSuffix} {lb1 lb2 : LitRadix} {raw1 raw2 : Option String}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hregs : s.regs = mkIbRegs ctx rv)
    (hh64 : rv.hold < 2 ^ 64)
    (hn_lt : n < 32)
    (hnbv : valIntNum ik nbv = (n : Int))
    (hmv_hold : "hold" ∉ mv)
    (he : ∀ K', K' (.int ik nbv) (.int ik) s mv mh →
      vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh e K')
    (hK : K (.int .u32 (BitVec.ofNat 32 (rv.hold % 2 ^ n))) (.int .u32) s mv mh) :
    vcExprR ctx.prog zlibPointerConfig contracts ctx.baseEnv s mv mh
      (.paren (.binary .bitAnd
        (.cast (.int .u32) (.var "hold"))
        (.paren (.binary .sub
          (.paren (.binary .shl (.lit 1 .u32 sfx1 lb1 raw1) (.paren e)))
          (.lit 1 .i32 sfx2 lb2 raw2))))) K := by
  have hlu_h : s.regs.lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := by
    rw [hregs]; rfl
  rcases s with ⟨regs, stk, m, os⟩
  dsimp only at hregs hlu_h
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_cast_mk, vcExprR_var_mk, hlu_h, vcVarCont_some]
  refine ⟨by decide, hmv_hold, Val.noConfusion, ?_⟩
  unfold vcCast vcPureCast?
  have hv_hold : valIntNum .u64 (BitVec.ofNat IntKind.u64.bits rv.hold) = (rv.hold : Int) := by
    change ((BitVec.ofNat 64 rv.hold).toNat : Int) = (rv.hold : Int)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh64]
  simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte]
  rw [hv_hold]
  dsimp only [Sem.ofIntCast]
  rw [BitVec.ofInt_natCast]
  rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_paren_mk, vcExprR_binary_mk,
    vcExprR_lit_mk, vcExprR_paren_mk]
  refine he _ ?_
  have h1_u32 : Sem.ofIntCast .u32 1 = .int .u32 (BitVec.ofNat IntKind.u32.bits 1) := rfl
  rw [h1_u32, vcBinary_shl_u32, hnbv, Int.toNat_natCast]
  refine ⟨⟨by omega, by change (n : Int) < 32; omega⟩, ?_⟩
  rw [vcExprR_lit_mk]
  have h1_i32 : Sem.ofIntCast .i32 1 = .int .i32 (BitVec.ofInt IntKind.i32.bits 1) := rfl
  rw [h1_i32, vcBinary_sub_u32_i32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  rw [vcBinary_bitAnd_u32_u32]
  refine ⟨trivial, ?_⟩
  have hpow32 : 2 ^ n < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hn_lt
  have h1_le : 1 ≤ 2 ^ n := Nat.two_pow_pos n
  have h1_cast : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
      BitVec.ofNat IntKind.u32.bits 1 := rfl
  rw [h1_cast]
  have hres_eq : (BitVec.ofNat IntKind.u32.bits rv.hold &&&
      ((BitVec.ofNat IntKind.u32.bits 1 <<< n) - BitVec.ofNat IntKind.u32.bits 1)) =
      BitVec.ofNat IntKind.u32.bits (rv.hold % 2 ^ n) := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [IntKind.bits]
    change (BitVec.ofNat 32 rv.hold &&& ((1#32 <<< n) - 1#32)).toNat = _
    rw [bv32_bits_mask_toNat rv.hold n hn_lt, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ h1_le) hpow32)]
  rw [hres_eq]
  exact hK

/-! ## 3. Callback & Buffer Macro VCs (`PULL`, `PULLBYTE`, `NEEDBITS`, `ROOM`) -/

theorem vcBinary_eq_u32_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 : BitVec IntKind.u32.bits) (bv2 : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .eq (.int .u32 bv1) (.int .u32) (.int .i32 bv2) (.int .i32) K =
      (True ∧ K (.int .i32 (if Sem.cmpOrd .eq (bv1.toNat : Int)
        ((BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat : Int) then 1 else 0)) (.int .i32)) := by
  have hb : BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (True ∧ K (.int .i32 (if Sem.cmpOrd .eq
    ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat : Int)
    ((BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat : Int) then 1 else 0)) (.int .i32)) = _
  rw [hb]

theorem vcBinary_add_u32_i32 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 : BitVec IntKind.u32.bits) (bv2 : BitVec IntKind.i32.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .u32 bv1) (.int .u32) (.int .i32 bv2) (.int .i32) K =
      ((false = true → IntKind.u32.inRange
        ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat +
         (BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat) = true) ∧
       K (.int .u32 (bv1 + BitVec.ofInt IntKind.u32.bits bv2.toInt)) (.int .u32)) := by
  have hb : BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change ((false = true → IntKind.u32.inRange
      ((BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int)).toNat +
       (BitVec.ofInt IntKind.u32.bits bv2.toInt).toNat) = true) ∧
    K (.int .u32 (BitVec.ofInt IntKind.u32.bits (bv1.toNat : Int) +
      BitVec.ofInt IntKind.u32.bits bv2.toInt)) (.int .u32)) = _
  rw [hb]

theorem vcBinary_shl_u64 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 : BitVec IntKind.u64.bits) (ik : IntKind) (bv2 : BitVec ik.bits)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .shl (.int .u64 bv1) (.int .u64) (.int ik bv2) (.int ik) K =
      ((0 ≤ valIntNum ik bv2 ∧ valIntNum ik bv2 < 64) ∧
       K (.int .u64 (bv1 <<< (valIntNum ik bv2).toNat)) (.int .u64)) := by
  have hb : BitVec.ofInt IntKind.u64.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change ((0 ≤ valIntNum ik bv2 ∧ valIntNum ik bv2 < 64) ∧
    K (.int .u64 (BitVec.ofInt IntKind.u64.bits (bv1.toNat : Int) <<< (valIntNum ik bv2).toNat)) (.int .u64)) = _
  rw [hb]

theorem vcBinary_add_u64_u64 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    (bv1 bv2 : BitVec IntKind.u64.bits) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.int .u64 bv1) (.int .u64) (.int .u64 bv2) (.int .u64) K =
      ((false = true → IntKind.u64.inRange
        ((BitVec.ofInt IntKind.u64.bits (bv1.toNat : Int)).toNat +
         (BitVec.ofInt IntKind.u64.bits (bv2.toNat : Int)).toNat) = true) ∧
       K (.int .u64 (bv1 + bv2)) (.int .u64)) := by
  have hb1 : BitVec.ofInt IntKind.u64.bits (bv1.toNat : Int) = bv1 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hb2 : BitVec.ofInt IntKind.u64.bits (bv2.toNat : Int) = bv2 := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change ((false = true → IntKind.u64.inRange
      ((BitVec.ofInt IntKind.u64.bits (bv1.toNat : Int)).toNat +
       (BitVec.ofInt IntKind.u64.bits (bv2.toNat : Int)).toNat) = true) ∧
    K (.int .u64 (BitVec.ofInt IntKind.u64.bits (bv1.toNat : Int) +
      BitVec.ofInt IntKind.u64.bits (bv2.toNat : Int))) (.int .u64)) = _
  rw [hb1, hb2]

def pullAnn (sfx0 sfx1 sfx2 sfx3 sfx4 : LitSuffix)
    (lb0 lb1 lb2 lb3 lb4 : LitRadix)
    (raw0 raw1 raw2 raw3 raw4 : Option String) : AnnStmt :=
  .doWhileLoop
    (.block [
      .ifStmt (.binary .eq (.var "have") (.lit 0 .i32 sfx1 lb1 raw1))
        (.block [
          .expr (.assign .eq (.var "have")
            (.call (.var "in") [.var "in_desc", .addrOf (.var "next")])),
          .ifStmt (.binary .eq (.var "have") (.lit 0 .i32 sfx2 lb2 raw2))
            (.block [
              .expr (.assign .eq (.var "next") (.lit 0 .i32 sfx3 lb3 raw3)),
              .expr (.assign .eq (.var "ret")
                (.paren (.unary .neg (.lit 5 .i32 sfx4 lb4 raw4)))),
              .gotoStmt "inf_leave" ])
            none ])
        none ])
    (.lit 0 .i32 sfx0 lb0 raw0)
    (fun s0 _ s1 => s1 = s0) (fun _ => 0)

/-- `PULL()` under `contractsFor strict ctx.inSpecs`. -/
theorem vc_pull {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {sfx0 sfx1 sfx2 sfx3 sfx4 : LitSuffix}
    {lb0 lb1 lb2 lb3 lb4 : LitRadix}
    {raw0 raw1 raw2 raw3 raw4 : Option String}
    (hc : IbCore ctx strict rv sf sv s)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g)
    (hk : ∀ hv' nx' s',
      0 < hv' →
      IbCore ctx strict { rv with have_ := hv' } sf { sv with next := nx' } s' →
      (∀ b, b ≠ ctx.nextBid → IbPK ctx b → (s.mem.blocks b).isSome = true → s'.mem.blocks b = s.mem.blocks b) →
      (strict = true → infbackProgMeas s'.os hv' rv.bits ≤ infbackProgMeas s.os rv.have_ rv.bits) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs)
      ctx.baseEnv (.int .i32) k s
      (pullAnn sfx0 sfx1 sfx2 sfx3 sfx4 lb0 lb1 lb2 lb3 lb4 raw0 raw1 raw2 raw3 raw4) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold pullAnn
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  have hlu_hv : (mkIbRegs ctx rv).lookup "have" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.have_), .int .u32) := rfl
  rw [hlu_hv, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  rw [vcBinary_eq_u32_i32]
  have h0_tn : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt).toNat = 0 := rfl
  have hhv_tn : (BitVec.ofNat IntKind.u32.bits rv.have_).toNat = rv.have_ := by
    change (BitVec.ofNat 32 rv.have_).toNat = rv.have_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.have_lt]
  rw [h0_tn, hhv_tn]
  refine ⟨trivial, ?_⟩
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun h_eq0 => ?_, fun h_ne0 => ?_⟩
  · have hhv0 : rv.have_ = 0 := by
      by_cases hz : rv.have_ = 0
      · exact hz
      · revert h_eq0; simp [Sem.cmpOrd, hz]
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk,
      vcExprDiscard_assign_var_mk, hlu_hv, vcDiscardAssignVarCont_some]
    rw [vcExprR_call_mk, vcExprR_var_mk]
    have hlu_in : (mkIbRegs ctx rv).lookup "in" = some (.fnPtr ctx.inSym, inFuncParamTy) := rfl
    have hlu_id : (mkIbRegs ctx rv).lookup "in_desc" = some (ctx.inDesc, .ptr .void) := rfl
    rw [hlu_in, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    obtain ⟨c_in, hc_in_lu, hc_sym, hc_ret, hc_ptys, hc_var, hc_pre, hc_post⟩ :=
      contractsFor_lookup (strict := strict) ctx.inSpecs_inSym
    dsimp only [CTy.decay, CTy.unqual]
    rw [hc_in_lu]
    have hptys_eq : ([.ptr .void, .ptr u8ConstPtrTy] : List CTy).map CTy.unqual =
        c_in.paramTys.map CTy.unqual := by rw [hc_ptys]; rfl
    refine ⟨hc_sym, hc_ret.symm, hptys_eq, hc_var.symm, ?_⟩
    have hid_ne_undef : ctx.inDesc ≠ .undef := by
      rcases ctx.hinDesc_ty with h | ⟨_, _, h⟩ <;> rw [h] <;> exact Val.noConfusion
    rw [vcCallArgs_cons_mk, vcExprR_var_mk, hlu_id, vcVarCont_some]
    refine ⟨by decide, by decide, hid_ne_undef, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_addrOf_mk, vcExprL_var_mk]
    have hlu_nx_r : (mkIbRegs ctx rv).lookup "next" = none := rfl
    have hlu_nx_s : ctx.stkEnv.lookup "next" = some (ctx.nextBid, u8ConstPtrTy) := rfl
    rw [hlu_nx_r]
    refine ⟨rfl, ?_⟩
    rw [hlu_nx_s]
    dsimp only
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, List.cons_append, CTy.decay]
    rw [hc_ptys, hc_var]
    dsimp only [ibInCbSpec2]
    have hco_in : Sem.coerceCallArgs m [.ptr .void, .ptr u8ConstPtrTy] false
        [(ctx.inDesc, .ptr .void), (.ptr ctx.nextBid 0, .ptr u8ConstPtrTy)] =
        some [ctx.inDesc, .ptr ctx.nextBid 0] := by
      rcases ctx.hinDesc_ty with hid | ⟨_, _, hid⟩ <;>
        simp [hid, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid, CTy.intKind?, bind, Option.bind]
    rw [hco_in]
    obtain ⟨⟨nblk, hnb, hnsz, hnal, hnperm, hnkind, hnba⟩, _, hhere0, hlast0⟩ := hc.stk_at
    rcases hc.sb_tc with ⟨_, _, sblk, hinj_s, hsb, _⟩; cases hinj_s
    obtain ⟨stblk, hstb, _⟩ := hc.ibw_inv.1
    have hwr_next : Writable m (.ptr ctx.nextBid 0) 8 :=
      ⟨ctx.nextBid, 0, nblk, rfl, hnb, hnperm, by rw [inBounds_iff, hnsz]; decide⟩
    have hpre_in : InfbackInPre ctx.prog.tags ctx.sb ctx.ibw m os [ctx.inDesc, .ptr ctx.nextBid 0] :=
      ⟨ctx.inDesc, ctx.nextBid, rfl, hwr_next, Option.isSome_iff_exists.mpr ⟨_, hsb⟩,
        hc.ibw_inv.2.2.2.2.2.2.1, Option.isSome_iff_exists.mpr ⟨_, hstb⟩,
        hc.ibw_inv.2.2.2.2.2.2.2.2.2.2.1⟩
    refine ⟨hc_pre m os _ hc.bud_ok hpre_in, fun inRv m_cb os_cb hpo_cb => ?_⟩
    rw [hc_post] at hpo_cb
    rcases hpo_cb with ⟨op_cb, nb_cb, avail, hargs_cb, rfl, herr_cb, hstr_cb,
      hnext_cb, hnhl_cb, hhk_cb, hpres_cb, hcell_cb, hnew_cb, hbuf_cb, hbud_cb⟩
    injection hargs_cb with _ htl_cb
    injection htl_cb with hpt_cb _
    injection hpt_cb with hnb_eq _
    subst hnb_eq
    refine ⟨by simp, rfl, ?_⟩
    rw [hlu_hv, vcDiscardAssignStepCont_some]
    dsimp only [Sem.assignOpToBin?]
    rw [vcCast_u32_id]
    refine ⟨rfl, ⟨_, rfl⟩, fun bv_av hbv_av => ?_⟩
    subst bv_av
    let rv1 := { rv with have_ := avail.toNat }
    have hav_eq : BitVec.ofNat IntKind.u32.bits avail.toNat = avail := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hset_hv : (mkIbRegs ctx rv).set "have" (.int .u32 avail) (.int .u32) = mkIbRegs ctx rv1 := by
      rw [← hav_eq]; rfl
    rw [hset_hv]
    rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
    have hlu_hv1 : (mkIbRegs ctx rv1).lookup "have" = some (.int .u32 avail, .int .u32) := by
      rw [← hav_eq]; rfl
    rw [hlu_hv1, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    rw [vcExprR_lit_mk]
    dsimp only [CTy.decay, Sem.ofIntCast]
    rw [vcBinary_eq_u32_i32, h0_tn]
    refine ⟨trivial, ?_⟩
    unfold vcBranch vcTruthy
    dsimp only
    have hbud_isSome : strict = true → os_cb.readBudget.isSome = true := by
      intro hs
      rcases Option.isSome_iff_exists.mp (hc.bud_ok hs) with ⟨k0, hk0⟩
      obtain ⟨k1, hk1, _⟩ := hbud_cb k0 hk0
      exact Option.isSome_iff_exists.mpr ⟨k1, hk1⟩
    have hf_cb := hc.frame.step_callback herr_cb hstr_cb
      (fun hb => by
        rcases Option.isSome_iff_exists.mp hb with ⟨k0, hk0⟩
        obtain ⟨k1, hk1, _⟩ := hbud_cb k0 hk0
        exact Option.isSome_iff_exists.mpr ⟨k1, hk1⟩)
      hnext_cb (fun b hs hne hk => hpres_cb b hs hne hk) hcell_cb hnew_cb hnhl_cb hhk_cb
    have hsb_cb := hpres_cb ctx.sb (Option.isSome_iff_exists.mpr ⟨_, hsb⟩) (IbFrame.sb_ne_stk ctx).1
      (Or.inl rfl)
    have hst_cb := hpres_cb ctx.ibw.stBid (Option.isSome_iff_exists.mpr ⟨_, hstb⟩) (IbFrame.st_ne_stk ctx).1
      (Or.inr (Or.inl rfl))
    rcases hc.ibw_inv.2.2.2.2.2.1 with ⟨_, _, wblk, hinj_w, hwb, _⟩; cases hinj_w
    have hwin_cb := hpres_cb ctx.ibw.winBid (Option.isSome_iff_exists.mpr ⟨_, hwb⟩) (IbFrame.win_ne_stk ctx).1
      (Or.inr (Or.inr (Or.inl rfl)))
    obtain ⟨nblk, hnb_cb', hmeta_cb⟩ := hcell_cb nblk hnb
    replace hnsz : nblk.size = 8 := hmeta_cb.1.trans hnsz
    replace hnal : nblk.align = 8 := hmeta_cb.2.1.trans hnal
    replace hnperm : nblk.perm = .rw := hmeta_cb.2.2.1.trans hnperm
    replace hnkind : nblk.kind = .stack := hmeta_cb.2.2.2.1.trans hnkind
    replace hnba : nblk.baseAddr.toNat % 8 = 0 := by rw [hmeta_cb.2.2.2.2]; exact hnba
    obtain ⟨⟨_, hhb, _⟩, _⟩ := id hhere0
    obtain ⟨⟨_, hlb, _⟩, _⟩ := id hlast0
    have hhb_cb := hpres_cb ctx.hereBid (Option.isSome_iff_exists.mpr ⟨_, hhb⟩) ctx.hstk_nd.1.symm
      (IbPK.toKeep hc.frame (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have hlb_cb := hpres_cb ctx.lastBid (Option.isSome_iff_exists.mpr ⟨_, hlb⟩) ctx.hstk_nd.2.1.symm
      (IbPK.toKeep hc.frame (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    have hibw_cb : InflateBackInv ctx.prog.tags m_cb (.ptr ctx.sb 0) ctx.ibw :=
      InflateBackInv.congr_blocks hst_cb (Writable.congr_block hwin_cb hc.ibw_inv.2.2.2.2.2.1)
        ⟨readField?_congr_block _ hsb_cb, readField?_congr_block _ hsb_cb,
         readField?_congr_block _ hsb_cb, readField?_congr_block _ hsb_cb⟩ hc.ibw_inv
    refine ⟨fun h_av0 => ?_, fun h_av_pos => ?_⟩
    · have hav0 : avail.toNat = 0 := by
        by_cases hz : avail.toNat = 0
        · exact hz
        · revert h_av0; simp [Sem.cmpOrd, hz]
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk,
        vcExprDiscard_assign_var_mk]
      have hlu_nx1 : (mkIbRegs ctx rv1).lookup "next" = none := rfl
      rw [hlu_nx1, vcDiscardAssignVarCont_none, vcExprL_var_mk, hlu_nx1]
      refine ⟨rfl, ?_⟩
      rw [hlu_nx_s]
      dsimp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
      rw [vcExprR_lit_mk]
      unfold vcAssignPlaceFinish
      have hsz_nx : sizeofTy ctx.prog.tags u8ConstPtrTy = 8 := sizeofTy_ptr _ _
      have hal_nx : alignofTy ctx.prog.tags u8ConstPtrTy = 8 := by unfold alignofTy alignofAux; rfl
      have hnb_some : m_cb.blocks ctx.nextBid = some nblk := hnb_cb'
      have hin_nx : Mem.inBounds nblk 0 (sizeofTy ctx.prog.tags u8ConstPtrTy) = true := by
        rw [inBounds_iff, hsz_nx, hnsz]; decide
      have hal_nx_ok : Mem.isAligned nblk 0 (alignofTy ctx.prog.tags u8ConstPtrTy) = true := by
        unfold Mem.isAligned
        rw [hal_nx]
        have h0i : (0 : Int64).toInt = 0 := rfl
        rw [h0i]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨by decide, by decide⟩, by omega⟩
      obtain ⟨m_nx, hwr_null, hrd_null, hmut_null⟩ :=
        writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags) (m := m_cb) (off := 0) (ty := u8ConstPtrTy)
          (v := .null) hnb_some hnperm hin_nx hal_nx_ok rfl (Or.inl rfl)
      have hcast0 : vcCast m_cb u8ConstPtrTy (Sem.ofIntCast .i32 0) =
          fun K => K .null u8ConstPtrTy := by
        funext K; rfl
      dsimp only [Sem.assignOpToBin?]
      rw [hcast0]
      refine ⟨⟨nblk, hnb_some⟩, (fun _ hp => by cases hp), Or.inl rfl, ?_⟩
      rw [hwr_null]
      dsimp only
      rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
      have hlu_ret1 : (mkIbRegs ctx rv1).lookup "ret" = some (rv.ret, .int .i32) := rfl
      rw [hlu_ret1, vcDiscardAssignVarCont_some, vcExprR_paren_mk, vcExprR_unary_mk, vcExprR_lit_mk]
      unfold vcUnary vcIntUnOp
      simp only [Sem.ofIntCast, ik_promote_i32, IntKind.signed, IntKind.inRange, ↓reduceIte, valIntNum]
      refine ⟨by decide, by decide, by decide, ?_⟩
      rw [hlu_ret1, vcDiscardAssignStepCont_some]
      simp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.ofIntCast, CTy.unqual, CTy.isVoid,
        CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum,
        BitVec.ofInt_toInt, ValScalarTyped]
      refine ⟨by trivial, ⟨_, rfl⟩, fun bv_r hbv_r => ?_⟩
      subst hbv_r
      let r_buf : BitVec IntKind.i32.bits := BitVec.ofInt IntKind.i32.bits (-5)
      let rv_g := { rv with have_ := 0, ret := .int .i32 r_buf }
      have hset_ret : (mkIbRegs ctx rv1).set "ret"
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 5).toInt))) (.int .i32) =
          mkIbRegs ctx rv_g := by
        have h5 : BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 5).toInt) = r_buf := rfl
        rw [h5]
        simp [mkIbRegs, rv1, rv_g, hav0]
      rw [hset_ret]
      rw [vcStmtListGen_singleton_mk, vcStmtGen_gotoStmt_mk]
      dsimp only
      have hex1 : ({ regs := mkIbRegs ctx rv_g, stack := ctx.stkEnv, mem := m_nx, os := os_cb } : SymState).exitBlock
          (mkIbRegs ctx rv1).length ctx.stkEnv.length =
          { regs := mkIbRegs ctx rv_g, stack := ctx.stkEnv, mem := m_nx, os := os_cb } :=
        exitBlock_same_len rfl rfl
      have hex2 : ({ regs := mkIbRegs ctx rv_g, stack := ctx.stkEnv, mem := m_nx, os := os_cb } : SymState).exitBlock
          (mkIbRegs ctx rv).length ctx.stkEnv.length =
          { regs := mkIbRegs ctx rv_g, stack := ctx.stkEnv, mem := m_nx, os := os_cb } :=
        exitBlock_same_len rfl rfl
      rw [hex1, hex2]
      obtain ⟨hn_ne_h, hn_ne_l, _⟩ := ctx.hstk_nd
      obtain ⟨hsb_ne_n, _, _⟩ := IbFrame.sb_ne_stk ctx
      obtain ⟨hst_ne_n, _, _⟩ := IbFrame.st_ne_stk ctx
      obtain ⟨hwin_ne_n, _, _⟩ := IbFrame.win_ne_stk ctx
      obtain ⟨nblk_nx, hnb_nx, hmeta_nx, _⟩ := hmut_null.2.2 nblk hnb_some
      have hstk_nx : IbStkAt ctx m_nx { sv with next := .null } :=
        ⟨⟨nblk_nx, hnb_nx, hmeta_nx.1.trans hnsz, hmeta_nx.2.1.trans hnal,
          hmeta_nx.2.2.1.trans hnperm, hmeta_nx.2.2.2.1.trans hnkind,
          by rw [hmeta_nx.2.2.2.2]; exact hnba⟩,
         hrd_null,
         hhere0.congr_block ((hmut_null.2.1 _ hn_ne_h.symm).trans hhb_cb),
         hlast0.congr_block ((hmut_null.2.1 _ hn_ne_l.symm).trans hlb_cb)⟩
      have hsb_nx := (hmut_null.2.1 _ hsb_ne_n).trans hsb_cb
      have hst_nx := (hmut_null.2.1 _ hst_ne_n).trans hst_cb
      have hwin_nx := (hmut_null.2.1 _ hwin_ne_n).trans hwin_cb
      have hc_g : IbCore ctx strict rv_g sf { sv with next := .null }
          { regs := mkIbRegs ctx rv_g, stack := ctx.stkEnv, mem := m_nx, os := os_cb } :=
        ⟨rfl, rfl, hbud_isSome,
         hf_cb.step_memMutRange hmut_null (Or.inr (Or.inr (Or.inr (by simp [IbCtx.stkBlks])))),
         TypedCell.congr_block hsb_nx hc.sb_tc,
         InflateBackInv.congr_blocks hst_nx (Writable.congr_block hwin_nx hc.ibw_inv.2.2.2.2.2.1)
           ⟨readField?_congr_block _ hsb_nx, readField?_congr_block _ hsb_nx,
            readField?_congr_block _ hsb_nx, readField?_congr_block _ hsb_nx⟩ hc.ibw_inv,
         Or.inl ⟨_, rfl⟩, hc.len_ty, hc.from_ty, hc.copy_ty, hc.bits_le, hc.hold_lt,
         Nat.two_pow_pos 32, hc.state_at.congr_st hst_nx, hstk_nx,
         ⟨Or.inl rfl, Or.inl rfl⟩, hc.win_ok.congr_win hwin_nx⟩
      exact ⟨rfl, rfl, hg _ ⟨rv_g, sf, { sv with next := .null }, r_buf, rfl, hc_g⟩⟩
    · have hav_pos : 0 < avail.toNat := by
        by_cases hz : avail.toNat = 0
        · revert h_av_pos; rw [hz]; simp [Sem.cmpOrd, IntKind.bits]
        · omega
      rcases hbuf_cb with hbad0 | ⟨bs_nx, pb, po, hrd_bs, hdec_ptr, hrd_pb, hne_win, hne_sb, hne_st, hnstk, hnw⟩
      · omega
      have hex_cb : ({ regs := mkIbRegs ctx rv1, stack := ctx.stkEnv, mem := m_cb, os := os_cb } : SymState).exitBlock
          (mkIbRegs ctx rv).length ctx.stkEnv.length =
          { regs := mkIbRegs ctx rv1, stack := ctx.stkEnv, mem := m_cb, os := os_cb } :=
        exitBlock_same_len rfl rfl
      rw [hex_cb]
      have hnb_some : m_cb.blocks ctx.nextBid = some nblk := hnb_cb'
      have hal8_nb : Mem.isAligned nblk 0 8 = true := by
        unfold Mem.isAligned
        have h0i : (0 : Int64).toInt = 0 := rfl
        rw [h0i]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨by decide, by decide⟩, by omega⟩
      have hrd_nx_cb : Sem.readVal ctx.prog.tags m_cb ctx.nextBid 0 u8ConstPtrTy = some (.ptr pb po) := by
        simp only [Sem.readVal, CTy.unqual, hnb_some, hal8_nb, hrd_bs, hdec_ptr,
          guard, pure, ↓reduceIte, bind, Option.bind]
      have hpb_not_stk : pb ∉ ctx.stkBlks := by
        intro hm_stk
        obtain ⟨sblk_p, hsblk_p, hsk_p⟩ := hf_cb.stk_kind pb hm_stk
        exact hnstk sblk_p hsblk_p hsk_p
      have hstk_cb : IbStkAt ctx m_cb { sv with next := .ptr pb po } :=
        ⟨⟨nblk, hnb_some, hnsz, hnal, hnperm, hnkind, hnba⟩,
         hrd_nx_cb, hhere0.congr_block hhb_cb, hlast0.congr_block hlb_cb⟩
      have hin_cb : IbInBuf ctx m_cb avail.toNat (.ptr pb po) :=
        ⟨Or.inr ⟨pb, po, rfl⟩,
         Or.inr ⟨hav_pos, pb, po, rfl, hrd_pb, hne_win, hne_sb, hne_st, hpb_not_stk, hnw⟩⟩
      have hc_ok : IbCore ctx strict rv1 sf { sv with next := .ptr pb po }
          { regs := mkIbRegs ctx rv1, stack := ctx.stkEnv, mem := m_cb, os := os_cb } :=
        ⟨rfl, rfl, hbud_isSome, hf_cb,
         TypedCell.congr_block hsb_cb hc.sb_tc, hibw_cb,
         hc.ret_ty, hc.len_ty, hc.from_ty, hc.copy_ty, hc.bits_le, hc.hold_lt,
         avail.isLt, hc.state_at.congr_st hst_cb, hstk_cb, hin_cb, hc.win_ok.congr_win hwin_cb⟩
      have hmeas_le : strict = true →
          infbackProgMeas os_cb avail.toNat rv.bits ≤ infbackProgMeas os rv.have_ rv.bits := by
        intro hs
        rcases Option.isSome_iff_exists.mp (hc.bud_ok hs) with ⟨k0, hk0⟩
        obtain ⟨k1, hk1, hk_lt⟩ := hbud_cb k0 hk0
        have hlt := hk_lt hav_pos
        have hav_lt : avail.toNat < 2 ^ 32 := avail.isLt
        have hbi_le := hc.bits_le
        unfold infbackProgMeas
        rw [hk0, hk1, Option.getD_some, Option.getD_some]
        have hroom : 8 * avail.toNat + rv.bits < 2 ^ 38 := by omega
        have hk_step : (k1 + 1) * 2 ^ 38 ≤ k0 * 2 ^ 38 := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at hk_step
        omega
      exact ⟨rfl, rfl, hk avail.toNat (.ptr pb po) _ hav_pos hc_ok
        (fun b hne hpk hs => hpres_cb b hs hne (hpk.toKeep hc.frame)) hmeas_le⟩
  · have hhv_pos : 0 < rv.have_ := by
      by_cases hz : rv.have_ = 0
      · revert h_ne0; simp [Sem.cmpOrd, hz, IntKind.bits]
      · omega
    exact ⟨rfl, rfl, hk rv.have_ sv.next _ hhv_pos hc (fun _ _ _ _ => rfl) (fun _ => Nat.le_refl _)⟩

def pullbyteAnn (sfx0 sfx1 sfx2 sfx3 sfx4 sfx5 sfx6 : LitSuffix)
    (lb0 lb1 lb2 lb3 lb4 lb5 lb6 : LitRadix)
    (raw0 raw1 raw2 raw3 raw4 raw5 raw6 : Option String) : AnnStmt :=
  .doWhileLoop
    (.block [
      pullAnn sfx0 sfx1 sfx2 sfx3 sfx4 lb0 lb1 lb2 lb3 lb4 raw0 raw1 raw2 raw3 raw4,
      .expr (.incDec .postDec (.var "have")),
      .expr (.assign .addEq (.var "hold")
        (.binary .shl
          (.cast (.int .u64) (.paren (.deref (.incDec .postInc (.var "next")))))
          (.var "bits"))),
      .expr (.assign .addEq (.var "bits") (.lit 8 .i32 sfx5 lb5 raw5)) ])
    (.lit 0 .i32 sfx6 lb6 raw6)
    (fun s0 _ s1 => s1 = s0) (fun _ => 0)

/-- `PULLBYTE()` under `contractsFor strict ctx.inSpecs` when `rv.bits ≤ 48`. -/
theorem vc_pullbyte {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {sfx0 sfx1 sfx2 sfx3 sfx4 sfx5 sfx6 : LitSuffix}
    {lb0 lb1 lb2 lb3 lb4 lb5 lb6 : LitRadix}
    {raw0 raw1 raw2 raw3 raw4 raw5 raw6 : Option String}
    (hc : IbCore ctx strict rv sf sv s)
    (hbits48 : rv.bits ≤ 48)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g)
    (hk : ∀ hv1 byte nx' s',
      byte < 256 →
      IbCore ctx strict
        { rv with have_ := hv1, hold := rv.hold + byte * 2 ^ rv.bits, bits := rv.bits + 8 }
        sf { sv with next := nx' } s' →
      (∀ b, b ≠ ctx.nextBid → IbPK ctx b → (s.mem.blocks b).isSome = true → s'.mem.blocks b = s.mem.blocks b) →
      (strict = true → infbackProgMeas s'.os hv1 (rv.bits + 8) ≤ infbackProgMeas s.os rv.have_ rv.bits) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs)
      ctx.baseEnv (.int .i32) k s
      (pullbyteAnn sfx0 sfx1 sfx2 sfx3 sfx4 sfx5 sfx6
        lb0 lb1 lb2 lb3 lb4 lb5 lb6 raw0 raw1 raw2 raw3 raw4 raw5 raw6) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold pullbyteAnn
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_cons_mk]
  refine vc_pull hc
    (fun s_g hg_post => by
      obtain ⟨_, _, _, _, _, hcg⟩ := id hg_post
      have hgr := hcg.regs_eq
      have hgs := hcg.stack_eq
      dsimp only
      simp only [hgr, hgs, mkIbRegs_length, ibStkEnv_length, true_and]
      show _ = false ∧ k.onGoto "inf_leave" s_g
      exact ⟨rfl, hg s_g hg_post⟩)
    (fun hv1 nx1 s1 hhv1_pos hc1 hpres1 hmeas1 => ?_)
  rcases s1 with ⟨regs1, stk1, m1, os1⟩
  have hr1 : regs1 = mkIbRegs ctx { rv with have_ := hv1 } := hc1.regs_eq
  have hs1 : stk1 = ctx.stkEnv := hc1.stack_eq
  subst hr1 hs1
  dsimp only
  -- `have--;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_incDec_mk, vcExprR_incDec_var_mk]
  let rv1 := { rv with have_ := hv1 }
  have hlu_hv1 : (mkIbRegs ctx rv1).lookup "have" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits hv1), .int .u32) := rfl
  rw [hlu_hv1, vcIncDecVarCont_some]
  refine ⟨by decide, Val.noConfusion, rfl, ?_⟩
  rw [vcBinary_add_u32_i32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hhv1_lt : hv1 < 2 ^ 32 := hc1.have_lt
  have hdec_hv : BitVec.ofNat IntKind.u32.bits hv1 +
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (-1)).toInt =
      BitVec.ofNat IntKind.u32.bits (hv1 - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hm1 : (BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt).toNat = 2 ^ 32 - 1 := rfl
    change (BitVec.ofNat 32 hv1 + BitVec.ofInt 32 (BitVec.ofInt 32 (-1)).toInt).toNat =
      (BitVec.ofNat 32 (hv1 - 1)).toNat
    rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhv1_lt]
    have hsum : hv1 + (2 ^ 32 - 1) = (hv1 - 1) + 2 ^ 32 := by omega
    rw [hsum, Nat.add_mod_right]
  rw [hdec_hv, vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv_h hbv_h => ?_⟩
  subst hbv_h
  let rv2 := { rv with have_ := hv1 - 1 }
  have hset_hv2 : (mkIbRegs ctx rv1).set "have"
      (.int .u32 (BitVec.ofNat IntKind.u32.bits (hv1 - 1))) (.int .u32) = mkIbRegs ctx rv2 := rfl
  rw [hset_hv2]
  dsimp only
  -- `hold += (unsigned long)(*next++) << bits;`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_hold2 : (mkIbRegs ctx rv2).lookup "hold" =
      some (.int .u64 (BitVec.ofNat IntKind.u64.bits rv.hold), .int .u64) := rfl
  have hlu_nx2 : (mkIbRegs ctx rv2).lookup "next" = none := rfl
  have hlu_nx_s : ctx.stkEnv.lookup "next" = some (ctx.nextBid, u8ConstPtrTy) := rfl
  rw [hlu_hold2, vcDiscardAssignVarCont_some, vcExprR_binary_mk, vcExprR_cast_mk,
    vcExprR_paren_mk, vcExprR_deref_mk, vcExprR_incDec_var_mk, hlu_nx2, vcIncDecVarCont_none,
    vcExprL_var_mk, hlu_nx2]
  refine ⟨rfl, ?_⟩
  rw [hlu_nx_s]
  rcases hc1.in_buf.2 with hbad0 | ⟨_, ib, io, hnx_eq,
    ⟨_, _, iblk, hinj_i, hiblk, hin_i, hcon_i⟩, hne_win, hne_sb, hne_st, hnot_stk, hnot_uw⟩
  · have hbad0' : hv1 = 0 := hbad0
    omega
  cases hinj_i
  obtain ⟨⟨nblk1, hnb1, hnsz1, hnal1, hnperm1, hnkind1, hnba1⟩, hrd_nx1, hhere1, hlast1⟩ := hc1.stk_at
  dsimp only at hrd_nx1 hnx_eq
  rw [hnx_eq] at hrd_nx1
  unfold vcIncDecPlaceFinish
  dsimp only
  rw [hrd_nx1]
  refine ⟨⟨nblk1, hnb1⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only
  have hbs_i : BufSlice m1 ib io hv1 := ⟨iblk, hiblk, hin_i, hcon_i⟩
  have hadv_bin := BufSlice.applyBinary_add_nat (cfg := zlibPointerConfig) (tags := ctx.prog.tags)
    (k := 1) hbs_i hhv1_pos (pty := u8ConstPtrTy) (el := .const_ (.int .u8)) rfl rfl (by decide)
  rw [Int.natCast_one] at hadv_bin
  rw [vcBinary_ptr_add_int, hadv_bin]
  let nx' : Val := .ptr ib (Int64.ofInt (io.toInt + (1 : Nat)))
  have hsz_nx : sizeofTy ctx.prog.tags u8ConstPtrTy = 8 := sizeofTy_ptr _ _
  have hal_nx : alignofTy ctx.prog.tags u8ConstPtrTy = 8 := by unfold alignofTy alignofAux; rfl
  have hin_nb : Mem.inBounds nblk1 0 (sizeofTy ctx.prog.tags u8ConstPtrTy) = true := by
    rw [inBounds_iff, hsz_nx, hnsz1]; decide
  have hal_nb : Mem.isAligned nblk1 0 (alignofTy ctx.prog.tags u8ConstPtrTy) = true := by
    unfold Mem.isAligned; rw [hal_nx]
    have h0i : (0 : Int64).toInt = 0 := rfl; rw [h0i]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨by decide, by decide⟩, by omega⟩
  obtain ⟨m2, hwr_nx2, hrd_nx2, hmut_nx2⟩ :=
    writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags) (m := m1) (off := 0) (ty := u8ConstPtrTy)
      (v := nx') hnb1 hnperm1 hin_nb hal_nb rfl (Or.inr ⟨_, _, rfl⟩)
  have hwr_nx2' : Sem.writeVal m1 ctx.nextBid 0 u8ConstPtrTy
      (.ptr ib (Int64.ofInt (io.toInt + 1))) = some m2 := hwr_nx2
  dsimp only
  rw [hwr_nx2']
  dsimp only [CTy.unqual]
  have hib_ne_nx : ctx.nextBid ≠ ib := fun h => hnot_stk (h ▸ by simp [IbCtx.stkBlks])
  have hiblk2 : m2.blocks ib = some iblk := (hmut_nx2.2.1 ib hib_ne_nx.symm).trans hiblk
  obtain ⟨blk0, hblk0, hrd_b0_m1⟩ := BufSlice.read_byte_0 (tags := ctx.prog.tags) hbs_i hhv1_pos
    (el := .const_ (.int .u8)) rfl
  rw [hiblk] at hblk0; cases hblk0
  let byteBv : BitVec 8 := blockByteAt iblk io 0
  have hrd_b0_m2 : Sem.readVal ctx.prog.tags m2 ib io (.const_ (.int .u8)) =
      some (.int .u8 byteBv) :=
    (readVal_eq_of_blocks_eq ctx.prog.tags (hmut_nx2.2.1 ib hib_ne_nx.symm) io _).trans hrd_b0_m1
  unfold vcReadDerefPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [hrd_b0_m2]
  refine ⟨rfl, ⟨iblk, hiblk2⟩, (fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp; exact Or.inl hib_ne_nx), ?_⟩
  have hcast_b : vcCast m2 (.int .u64) (.int .u8 byteBv) =
      fun K => K (.int .u64 (BitVec.ofNat IntKind.u64.bits byteBv.toNat)) (.int .u64) := by
    funext K
    unfold vcCast vcPureCast?
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte,
      Sem.ofIntCast, valIntNum, IntKind.signed, BitVec.ofInt_natCast]
    rfl
  dsimp only
  rw [hcast_b]
  dsimp only
  rw [vcExprR_var_mk]
  have hlu_bits2 : (mkIbRegs ctx rv2).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_bits2, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay]
  rw [vcBinary_shl_u64]
  have hv_bits : valIntNum .u32 (BitVec.ofNat IntKind.u32.bits rv.bits) = (rv.bits : Int) := by
    change ((BitVec.ofNat 32 rv.bits).toNat : Int) = (rv.bits : Int)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hv_bits, Int.toNat_natCast]
  refine ⟨⟨by omega, by change (rv.bits : Int) < 64; omega⟩, by decide, by decide, ?_⟩
  rw [hlu_hold2, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  rw [vcBinary_add_u64_u64]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hadd_hold : BitVec.ofNat IntKind.u64.bits rv.hold +
      (BitVec.ofNat IntKind.u64.bits byteBv.toNat <<< rv.bits) =
      BitVec.ofNat IntKind.u64.bits (rv.hold + byteBv.toNat * 2 ^ rv.bits) := by
    apply BitVec.eq_of_toNat_eq
    have hsum_lt64 : rv.hold + byteBv.toNat * 2 ^ rv.bits < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (pullbyte_hold_lt hc1.hold_lt byteBv.isLt)
        (Nat.pow_le_pow_right (by omega) (by omega))
    change (BitVec.ofNat 64 rv.hold + (BitVec.ofNat 64 byteBv.toNat <<< rv.bits)).toNat =
      (BitVec.ofNat 64 (rv.hold + byteBv.toNat * 2 ^ rv.bits)).toNat
    rw [bv64_pullbyte_toNat byteBv hc1.hold_lt (by dsimp only; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_lt64]
  rw [hadd_hold, vcCast_u64_id]
  refine ⟨⟨_, rfl⟩, fun bv_hd hbv_hd => ?_⟩
  subst hbv_hd
  let rv3 := { rv with have_ := hv1 - 1, hold := rv.hold + byteBv.toNat * 2 ^ rv.bits }
  have hset_hold3 : (mkIbRegs ctx rv2).set "hold"
      (.int .u64 (BitVec.ofNat IntKind.u64.bits (rv.hold + byteBv.toNat * 2 ^ rv.bits))) (.int .u64) =
      mkIbRegs ctx rv3 := rfl
  rw [hset_hold3]
  -- `bits += 8;`
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_bits3 : (mkIbRegs ctx rv3).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu_bits3, vcDiscardAssignVarCont_some, vcExprR_lit_mk]
  refine ⟨by decide, by decide, ?_⟩
  rw [hlu_bits3, vcDiscardAssignStepCont_some]
  dsimp only [Sem.assignOpToBin?, Sem.ofIntCast]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  rw [vcBinary_add_u32_i32]
  refine ⟨(fun h => Bool.noConfusion h), ?_⟩
  have hadd_bits : BitVec.ofNat IntKind.u32.bits rv.bits +
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 8).toInt =
      BitVec.ofNat IntKind.u32.bits (rv.bits + 8) := by
    apply BitVec.eq_of_toNat_eq
    have h8_tn : (BitVec.ofInt 32 (BitVec.ofInt 32 8).toInt).toNat = 8 := rfl
    change (BitVec.ofNat 32 rv.bits + BitVec.ofInt 32 (BitVec.ofInt 32 8).toInt).toNat =
      (BitVec.ofNat 32 (rv.bits + 8)).toNat
    rw [BitVec.toNat_add, h8_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hadd_bits, vcCast_u32_id]
  refine ⟨⟨_, rfl⟩, fun bv_bi hbv_bi => ?_⟩
  subst bv_bi
  let rv4 := { rv with have_ := hv1 - 1, hold := rv.hold + byteBv.toNat * 2 ^ rv.bits, bits := rv.bits + 8 }
  have hset_bits4 : (mkIbRegs ctx rv3).set "bits"
      (.int .u32 (BitVec.ofNat IntKind.u32.bits (rv.bits + 8))) (.int .u32) = mkIbRegs ctx rv4 := rfl
  rw [hset_bits4]
  obtain ⟨hn_ne_h, hn_ne_l, _⟩ := ctx.hstk_nd
  obtain ⟨nblk2, hnb2, hmeta2, _⟩ := hmut_nx2.2.2 nblk1 hnb1
  have hsv2 : IbStkAt ctx m2 { sv with next := nx' } :=
    ⟨⟨nblk2, hnb2, hmeta2.1.trans hnsz1, hmeta2.2.1.trans hnal1,
      hmeta2.2.2.1.trans hnperm1, hmeta2.2.2.2.1.trans hnkind1,
      by rw [hmeta2.2.2.2.2]; exact hnba1⟩,
     hrd_nx2,
     hhere1.congr_block (hmut_nx2.2.1 _ hn_ne_h.symm),
     hlast1.congr_block (hmut_nx2.2.1 _ hn_ne_l.symm)⟩
  have hin2 : IbInBuf ctx m2 (hv1 - 1) nx' := by
    refine ⟨Or.inr ⟨_, _, rfl⟩, ?_⟩
    by_cases hz : hv1 - 1 = 0
    · exact Or.inl hz
    · refine Or.inr ⟨by omega, ib, Int64.ofInt (io.toInt + (1 : Nat)), rfl, ?_,
        hne_win, hne_sb, hne_st, hnot_stk, hnot_uw⟩
      have hb_adv := (BufSlice.advance (cfg := zlibPointerConfig) (tags := ctx.prog.tags)
        hbs_i hhv1_pos (el := .const_ (.int .u8)) rfl).2
      rcases hb_adv with ⟨_, hib1, hin_adv, hcon_adv⟩
      rw [hiblk] at hib1; cases hib1
      exact ⟨ib, Int64.ofInt (io.toInt + (1 : Nat)), iblk, rfl, hiblk2, hin_adv, hcon_adv⟩
  have hc4 : IbCore ctx strict rv4 sf { sv with next := nx' }
      { regs := mkIbRegs ctx rv4, stack := ctx.stkEnv, mem := m2, os := os1 } :=
    hc1.step_stk_mut rv4 (by simp [IbCtx.stkBlks]) hmut_nx2 hsv2 hin2
      hc1.ret_ty hc1.len_ty hc1.from_ty hc1.copy_ty
      (by dsimp [rv4]; omega)
      (pullbyte_hold_lt hc1.hold_lt byteBv.isLt)
      (by dsimp [rv4]; omega)
      hc1.win_ok
  have hpres2 : ∀ b, b ≠ ctx.nextBid → IbPK ctx b → (m.blocks b).isSome = true → m2.blocks b = m.blocks b := by
    intro b hne hpk hs
    exact (hmut_nx2.2.1 b hne).trans (hpres1 b hne hpk hs)
  have hmeas4 : strict = true →
      infbackProgMeas os1 (hv1 - 1) (rv.bits + 8) ≤ infbackProgMeas os rv.have_ rv.bits := by
    intro hs
    have heq_m : infbackProgMeas os1 (hv1 - 1) (rv.bits + 8) = infbackProgMeas os1 hv1 rv.bits := by
      unfold infbackProgMeas; omega
    rw [heq_m]
    exact hmeas1 hs
  exact ⟨rfl, rfl, hk (hv1 - 1) byteBv.toNat nx' _ byteBv.isLt hc4 hpres2 hmeas4⟩

def needbitsMeas (s : SymState) : Nat :=
  32 - match s.regs.lookup "bits" with
    | some (.int .u32 bv, _) => bv.toNat
    | _ => 0

def needbitsInv (ctx : IbCtx) (strict : Bool) (nValFn : SymState → Nat)
    (s0 : SymState) (m_iter : Nat) (s1 : SymState) : Prop :=
  ∃ rv0 rv1 sf sv0 sv1,
    let nVal := nValFn s0
    nVal ≤ 32 ∧
    IbCore ctx strict rv0 sf sv0 s0 ∧
    IbCore ctx strict rv1 sf sv1 s1 ∧
    (strict = true → m_iter = 32 - rv1.bits) ∧
    rv1.ret = rv0.ret ∧ rv1.len = rv0.len ∧ rv1.from_ = rv0.from_ ∧
    rv1.copy = rv0.copy ∧ rv1.left = rv0.left ∧ rv1.put = rv0.put ∧
    sv1.here = sv0.here ∧ sv1.last = sv0.last ∧
    rv1.bits ≤ max rv0.bits (nVal + 7) ∧
    (∀ b, b ≠ ctx.nextBid → IbPK ctx b → (s0.mem.blocks b).isSome = true → s1.mem.blocks b = s0.mem.blocks b) ∧
    (strict = true → infbackProgMeas s1.os rv1.have_ rv1.bits ≤ infbackProgMeas s0.os rv0.have_ rv0.bits)

def needbitsLoopAnn (ctx : IbCtx) (strict : Bool) (nValFn : SymState → Nat) : LoopAnn :=
  { inv := needbitsInv ctx strict nValFn, meas := needbitsMeas }

theorem needbitsMeas_eq {ctx : IbCtx} {rv : IbRegs} {stk : Env} {m : Mem} {os : OSState}
    (hbits : rv.bits ≤ 56) :
    needbitsMeas { regs := mkIbRegs ctx rv, stack := stk, mem := m, os := os } = 32 - rv.bits := by
  unfold needbitsMeas
  have hlu : (mkIbRegs ctx rv).lookup "bits" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.bits), .int .u32) := rfl
  rw [hlu]
  dsimp only
  change 32 - (BitVec.ofNat 32 rv.bits).toNat = 32 - rv.bits
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- `NEEDBITS(e)` (`do { while (bits < (unsigned)(e)) PULLBYTE(); } while (0);`) under `inSpecs`
for any side-effect-free integer expression `e` evaluating to `nVal = nValFn s ≤ 32`. -/
theorem vc_needbits {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {e : CExpr} {nValFn : SymState → Nat} {ik : IntKind} {nbv : BitVec ik.bits}
    {sfx0 sfx1 sfx2 sfx3 sfx4 sfx5 sfx6 sfx7 : LitSuffix}
    {lb0 lb1 lb2 lb3 lb4 lb5 lb6 lb7 : LitRadix}
    {raw0 raw1 raw2 raw3 raw4 raw5 raw6 raw7 : Option String}
    (hc : IbCore ctx strict rv sf sv s)
    (hn_le : nValFn s ≤ 32)
    (hnbv : valIntNum ik nbv = (nValFn s : Int))
    (he : ∀ (rv1 : IbRegs) (sv1 : IbStkVals) (s1 : SymState)
        (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop),
      IbCore ctx strict rv1 sf sv1 s1 →
      sv1.here = sv.here → sv1.last = sv.last →
      (∀ b, b ≠ ctx.nextBid → IbPK ctx b → (s.mem.blocks b).isSome = true → s1.mem.blocks b = s.mem.blocks b) →
      K (.int ik nbv) (.int ik) s1 [] [] →
      vcExprR ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs)
        ctx.baseEnv s1 [] [] e K)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g)
    (hk : ∀ rv' nx' s',
      IbCore ctx strict rv' sf { sv with next := nx' } s' →
      nValFn s ≤ rv'.bits →
      rv'.bits ≤ max rv.bits (nValFn s + 7) →
      rv'.ret = rv.ret ∧ rv'.len = rv.len ∧ rv'.from_ = rv.from_ ∧
        rv'.copy = rv.copy ∧ rv'.left = rv.left ∧ rv'.put = rv.put →
      (∀ b, b ≠ ctx.nextBid → IbPK ctx b → (s.mem.blocks b).isSome = true → s'.mem.blocks b = s.mem.blocks b) →
      (strict = true → infbackProgMeas s'.os rv'.have_ rv'.bits ≤ infbackProgMeas s.os rv.have_ rv.bits) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.inSpecs)
      ctx.baseEnv (.int .i32) k s
      (.doWhileLoop
        (.block [
          .whileLoop
            (.binary .lt (.var "bits") (.cast (.int .u32) (.paren e)))
            (pullbyteAnn sfx0 sfx1 sfx2 sfx3 sfx4 sfx5 sfx6
              lb0 lb1 lb2 lb3 lb4 lb5 lb6 raw0 raw1 raw2 raw3 raw4 raw5 raw6)
            (needbitsInv ctx strict nValFn) needbitsMeas ])
        (.lit 0 .i32 sfx7 lb7 raw7)
        (fun s0 _ s1 => s1 = s0) (fun _ => 0)) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  let s0 : SymState := { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os }
  let nVal := nValFn s0
  change nVal ≤ 32 at hn_le
  change valIntNum ik nbv = (nVal : Int) at hnbv
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_singleton_mk, vcStmtGen_whileLoop_mk]
  refine ⟨?_, fun m_iter s1 hinv => ?_⟩
  · have hmeas0 := needbitsMeas_eq (ctx := ctx) (stk := ctx.stkEnv) (m := m) (os := os) hc.bits_le
    cases strict
    · exact ⟨rv, rv, sf, sv, sv, hn_le, hc, hc, (fun h => Bool.noConfusion h),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_max_left _ _,
        (fun _ _ _ _ => rfl), (fun h => Bool.noConfusion h)⟩
    · simp only [↓reduceIte, hmeas0]
      exact ⟨rv, rv, sf, sv, sv, hn_le, hc, hc, (fun _ => rfl),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_max_left _ _,
        (fun _ _ _ _ => rfl), (fun _ => Nat.le_refl _)⟩
  · have hinv' : needbitsInv ctx strict nValFn s0 m_iter s1 := by
      cases strict
      · have h' : m_iter = 0 ∧ needbitsInv ctx false nValFn s0 0 s1 := hinv
        obtain ⟨h0, h⟩ := h'; subst h0; exact h
      · exact hinv
    rcases hinv' with ⟨rv0, rv1, sf1, sv0, sv1, _, hc0, hc1, hm_eq,
      hret1, hlen1, hfrom1, hcopy1, hleft1, hput1, hhere1, hlast1, hbits_max, hpres1, hmeas1⟩
    have hrv0_eq : rv = rv0 := by
      have h := hc0.regs_eq
      dsimp only [s0] at h
      unfold mkIbRegs at h
      simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h
      obtain ⟨hret0, hlen0, hfrom0, hcopy0, hbi0, hho0, hle0, hhv0, hpu0⟩ := h
      have hbi_eq : rv0.bits = rv.bits := by
        have htn := congrArg BitVec.toNat (eq_of_heq (Val.int.inj hbi0).2)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rv.bits < 2 ^ 32 by have := hc.bits_le; omega),
          Nat.mod_eq_of_lt (show rv0.bits < 2 ^ 32 by have := hc0.bits_le; omega)] at htn
        exact htn.symm
      have hho_eq : rv0.hold = rv.hold := by
        have htn := congrArg BitVec.toNat (eq_of_heq (Val.int.inj hho0).2)
        have hh_lt : rv.hold < 2 ^ 64 :=
          Nat.lt_of_lt_of_le hc.hold_lt (Nat.pow_le_pow_right (by omega) (by have := hc.bits_le; omega))
        have hh0_lt : rv0.hold < 2 ^ 64 :=
          Nat.lt_of_lt_of_le hc0.hold_lt (Nat.pow_le_pow_right (by omega) (by have := hc0.bits_le; omega))
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh_lt, Nat.mod_eq_of_lt hh0_lt] at htn
        exact htn.symm
      have hle_eq : rv0.left = rv.left := by
        have htn := congrArg BitVec.toNat (eq_of_heq (Val.int.inj hle0).2)
        have hw15 := hc.ibw_inv.2.2.2.2.1
        have hl_lt : rv.left < 2 ^ 32 :=
          Nat.lt_of_le_of_lt hc.win_ok.2.1 (Nat.pow_lt_pow_right (by omega) (by omega))
        have hl0_lt : rv0.left < 2 ^ 32 :=
          Nat.lt_of_le_of_lt hc0.win_ok.2.1 (Nat.pow_lt_pow_right (by omega) (by omega))
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl_lt, Nat.mod_eq_of_lt hl0_lt] at htn
        exact htn.symm
      have hhv_eq : rv0.have_ = rv.have_ := by
        have htn := congrArg BitVec.toNat (eq_of_heq (Val.int.inj hhv0).2)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc.have_lt, Nat.mod_eq_of_lt hc0.have_lt] at htn
        exact htn.symm
      cases rv0; cases rv
      dsimp only at hret0 hlen0 hfrom0 hcopy0 hbi_eq hho_eq hle_eq hhv_eq hpu0
      subst hret0 hlen0 hfrom0 hcopy0 hbi_eq hho_eq hle_eq hhv_eq hpu0; rfl
    subst hrv0_eq
    -- Prove `sf1 = sf` and `sv0.here = sv.here`, `sv0.last = sv.last`? Wait: even simpler!
    -- Notice we don't even need `sf1 = sf` if we show `IbStateAt` uniqueness OR wait:
    -- Let's check `sf1 = sf`: every field of `sf` is uniquely determined by `Sem.readVal` on `s0.mem`!
    -- Actually, we can just replace `hc1.state_at : IbStateAt ctx s1.mem sf1` with `IbStateAt ctx s1.mem sf`
    -- directly via `hc.state_at.congr_st (hpres1 ctx.ibw.stBid hst_ne_n hstb_some)`!
    obtain ⟨_, hstb_s0, _⟩ := hc.ibw_inv.1
    obtain ⟨hst_ne_n, _, _⟩ := IbFrame.st_ne_stk ctx
    have hst_eq1 := hpres1 ctx.ibw.stBid hst_ne_n (Or.inr (Or.inl rfl)) (Option.isSome_iff_exists.mpr ⟨_, hstb_s0⟩)
    have hwh_eq : sf1.whave = sf.whave := by
      have r1 := hc0.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have r2 := hc.state_at.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      dsimp only [s0] at r1
      rw [r2] at r1; injection r1 with hv; injection hv with _ hbv
      have htn := congrArg BitVec.toNat hbv
      have hw15 := hc.ibw_inv.2.2.2.2.1
      have h1_lt : sf1.whave < 2 ^ 32 :=
        Nat.lt_of_le_of_lt hc0.state_at.2.2.1 (Nat.pow_lt_pow_right (by omega) (by omega))
      have h2_lt : sf.whave < 2 ^ 32 :=
        Nat.lt_of_le_of_lt hc.state_at.2.2.1 (Nat.pow_lt_pow_right (by omega) (by omega))
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1_lt, Nat.mod_eq_of_lt h2_lt] at htn
      exact htn.symm
    have hhere_s0 := hc.stk_at.2.2.1
    have hlast_s0 := hc.stk_at.2.2.2
    obtain ⟨⟨_, hhb_s0, _⟩, _⟩ := id hhere_s0
    obtain ⟨⟨_, hlb_s0, _⟩, _⟩ := id hlast_s0
    obtain ⟨hn_ne_h, hn_ne_l, _⟩ := ctx.hstk_nd
    have hhb_eq1 := hpres1 ctx.hereBid hn_ne_h.symm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (Option.isSome_iff_exists.mpr ⟨_, hhb_s0⟩)
    have hlb_eq1 := hpres1 ctx.lastBid hn_ne_l.symm (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (Option.isSome_iff_exists.mpr ⟨_, hlb_s0⟩)
    let sv1' : IbStkVals := { sv with next := sv1.next }
    have hsv1' : IbStkAt ctx s1.mem sv1' :=
      ⟨hc1.stk_at.1, hc1.stk_at.2.1,
       hhere_s0.congr_block hhb_eq1, hlast_s0.congr_block hlb_eq1⟩
    have hc1_sf : IbCore ctx strict rv1 sf sv1' s1 :=
      ⟨hc1.regs_eq, hc1.stack_eq, hc1.bud_ok, hc1.frame, hc1.sb_tc, hc1.ibw_inv,
       hc1.ret_ty, hc1.len_ty, hc1.from_ty, hc1.copy_ty, hc1.bits_le, hc1.hold_lt, hc1.have_lt,
       hc.state_at.congr_st hst_eq1, hsv1', hc1.in_buf, hwh_eq ▸ hc1.win_ok⟩
    rcases s1 with ⟨regs1, stk1, m1, os1⟩
    have hr1 : regs1 = mkIbRegs ctx rv1 := hc1_sf.regs_eq
    have hs1 : stk1 = ctx.stkEnv := hc1_sf.stack_eq
    subst hr1 hs1
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    have hlu_b1 : (mkIbRegs ctx rv1).lookup "bits" =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv1.bits), .int .u32) := rfl
    rw [hlu_b1, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    rw [vcExprR_cast_mk, vcExprR_paren_mk]
    refine he rv1 sv1' _ _ hc1_sf rfl rfl hpres1 ?_
    have hcast_n : vcCast m1 (.int .u32) (.int ik nbv) =
        fun K => K (.int .u32 (BitVec.ofNat IntKind.u32.bits nVal)) (.int .u32) := by
      funext K
      unfold vcCast vcPureCast?
      simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, Bool.false_eq_true, ↓reduceIte, Sem.ofIntCast]
      rw [hnbv, BitVec.ofInt_natCast]
    dsimp only [CTy.decay]
    rw [hcast_n]
    dsimp only
    rw [vcBinary_lt_u32_u32]
    have hb1_tn : (BitVec.ofNat IntKind.u32.bits rv1.bits).toNat = rv1.bits := by
      change (BitVec.ofNat 32 rv1.bits).toNat = rv1.bits
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc1_sf.bits_le; omega)]
    have hn_tn : (BitVec.ofNat IntKind.u32.bits nVal).toNat = nVal := by
      change (BitVec.ofNat 32 nVal).toNat = nVal
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hb1_tn, hn_tn]
    refine ⟨trivial, ?_⟩
    unfold vcBranch vcTruthy
    dsimp only
    refine ⟨fun h_lt => ?_, fun h_ge => ?_⟩
    · have hbits_lt_n : rv1.bits < nVal := by
        by_cases hlt : rv1.bits < nVal
        · exact hlt
        · revert h_lt; simp [Sem.cmpOrd, hlt]
      refine vc_pullbyte hc1_sf (by omega)
        (fun s_g hg_post => by
          rcases hg_post with ⟨rv_g, sf_g, sv_g, r_g, hrg, hc_g⟩
          exact ⟨rfl, hc_g.regs_eq ▸ rfl, hc_g.stack_eq ▸ rfl, hg s_g ⟨rv_g, sf_g, sv_g, r_g, hrg, hc_g⟩⟩)
        (fun hv2 byte nx2 s2 _ hc2 hpres2 hmeas2 => ?_)
      rcases s2 with ⟨regs2, stk2, m2, os2⟩
      have hr2 : regs2 = mkIbRegs ctx
          { rv1 with have_ := hv2, hold := rv1.hold + byte * 2 ^ rv1.bits, bits := rv1.bits + 8 } := hc2.regs_eq
      have hs2 : stk2 = ctx.stkEnv := hc2.stack_eq
      subst hr2 hs2
      have hpres_tot : ∀ b, b ≠ ctx.nextBid → IbPK ctx b → (m.blocks b).isSome = true → m2.blocks b = m.blocks b := by
        intro b hne hpk hs0_b
        have hs1_b : (m1.blocks b).isSome = true := by rwa [hpres1 b hne hpk hs0_b]
        exact (hpres2 b hne hpk hs1_b).trans (hpres1 b hne hpk hs0_b)
      have hmeas_tot : strict = true →
          infbackProgMeas os2 hv2 (rv1.bits + 8) ≤ infbackProgMeas os rv.have_ rv.bits :=
        fun hs => Nat.le_trans (hmeas2 hs) (hmeas1 hs)
      have hmeas_s2 := needbitsMeas_eq (ctx := ctx) (stk := ctx.stkEnv) (m := m2) (os := os2) hc2.bits_le
      have hbits_step : rv1.bits + 8 ≤ max rv.bits (nVal + 7) :=
        Nat.le_trans (by omega : rv1.bits + 8 ≤ nVal + 7) (Nat.le_max_right _ _)
      cases strict
      · exact ⟨rv, _, sf, sv, { sv with next := nx2 }, hn_le, hc, hc2, (fun h => Bool.noConfusion h),
          hret1, hlen1, hfrom1, hcopy1, hleft1, hput1, rfl, rfl, hbits_step, hpres_tot,
          (fun h => Bool.noConfusion h)⟩
      · simp only [↓reduceIte, hmeas_s2, hm_eq rfl]
        exact ⟨by omega, rv, _, sf, sv, { sv with next := nx2 }, hn_le, hc, hc2, (fun _ => rfl),
          hret1, hlen1, hfrom1, hcopy1, hleft1, hput1, rfl, rfl, hbits_step, hpres_tot, hmeas_tot⟩
    · have hn_le_bits : nVal ≤ rv1.bits := by
        by_cases hlt : rv1.bits < nVal
        · revert h_ge; simp [Sem.cmpOrd, hlt, IntKind.bits]
        · omega
      exact ⟨rfl, rfl, hk rv1 sv1.next _ hc1_sf hn_le_bits hbits_max
        ⟨hret1, hlen1, hfrom1, hcopy1, hleft1, hput1⟩ hpres1 hmeas1⟩

def roomAnn (sfx0 sfx1 sfx2 : LitSuffix)
    (lb0 lb1 lb2 : LitRadix)
    (raw0 raw1 raw2 : Option String) : AnnStmt :=
  .doWhileLoop
    (.block [
      .ifStmt (.binary .eq (.var "left") (.lit 0 .i32 sfx1 lb1 raw1))
        (.block [
          .expr (.assign .eq (.var "put") (.arrow (.var "state") "window")),
          .expr (.assign .eq (.var "left") (.arrow (.var "state") "wsize")),
          .expr (.assign .eq (.arrow (.var "state") "whave") (.var "left")),
          .ifStmt (.call (.var "out") [.var "out_desc", .var "put", .var "left"])
            (.block [
              .expr (.assign .eq (.var "ret")
                (.paren (.unary .neg (.lit 5 .i32 sfx2 lb2 raw2)))),
              .gotoStmt "inf_leave" ])
            none ])
        none ])
    (.lit 0 .i32 sfx0 lb0 raw0)
    (fun s0 _ s1 => s1 = s0) (fun _ => 0)

/-- `ROOM()` under `contractsFor strict ctx.outSpecs`. Establishes `1 ≤ left' ≤ 2 ^ wbits`
while preserving `os.readBudget`, `have_`, `bits`, `hold`, `sv`, and `IbLenTables`. -/
theorem vc_room {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {sfx0 sfx1 sfx2 : LitSuffix} {lb0 lb1 lb2 : LitRadix} {raw0 raw1 raw2 : Option String}
    (hc : IbCore ctx strict rv sf sv s)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g)
    (hk : ∀ left' put' whave' s',
      1 ≤ left' → left' ≤ 2 ^ ctx.ibw.wbits →
      IbCore ctx strict { rv with left := left', put := put' } { sf with whave := whave' } sv s' →
      s'.os.readBudget = s.os.readBudget →
      (IbLenTables ctx s.mem sf → IbLenTables ctx s'.mem { sf with whave := whave' }) →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig (contractsFor strict ctx.outSpecs)
      ctx.baseEnv (.int .i32) k s
      (roomAnn sfx0 sfx1 sfx2 lb0 lb1 lb2 raw0 raw1 raw2) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  unfold roomAnn
  refine vcStmtGen_doWhileZero (fun _ => rfl) ?_
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  have hlu_left : (mkIbRegs ctx rv).lookup "left" =
      some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.left), .int .u32) := rfl
  have hlu_st : (mkIbRegs ctx rv).lookup "state" =
      some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
  rw [hlu_left, vcVarCont_some]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.decay, Sem.ofIntCast]
  rw [vcBinary_eq_u32_i32]
  have h0_tn : (BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 0).toInt).toNat = 0 := rfl
  have hwb8 := hc.ibw_inv.2.2.2.1
  have hwb15 := hc.ibw_inv.2.2.2.2.1
  have hws_lt32 : 2 ^ ctx.ibw.wbits < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hws_pos : 1 ≤ 2 ^ ctx.ibw.wbits := Nat.two_pow_pos _
  have hleft_lt32 : rv.left < 2 ^ 32 := Nat.lt_of_le_of_lt hc.win_ok.2.1 hws_lt32
  have hleft_tn : (BitVec.ofNat IntKind.u32.bits rv.left).toNat = rv.left := by
    change (BitVec.ofNat 32 rv.left).toNat = rv.left
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hleft_lt32]
  rw [h0_tn, hleft_tn]
  refine ⟨trivial, ?_⟩
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun h_eq0 => ?_, fun h_ne0 => ?_⟩
  · have hleft0 : rv.left = 0 := by
      by_cases hz : rv.left = 0
      · exact hz
      · revert h_eq0; simp [Sem.cmpOrd, hz]
    obtain ⟨stblk, hstb, _⟩ := hc.ibw_inv.1
    -- 1. `put = state->window;`
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk,
      vcExprDiscard_assign_var_mk]
    have hlu_put : (mkIbRegs ctx rv).lookup "put" = some (rv.put, .ptr (.int .u8)) := rfl
    rw [hlu_put, vcDiscardAssignVarCont_some, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    have hfl_win : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "window" =
        some (88, .ptr (.int .u8)) :=
      (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
        (sty := .structTy "inflate_state") rfl
        (by zlib_schema_field_tac : inflateStateSchema.field? "window" = some _)
    dsimp only [CTy.decay, CTy.unqual]
    rw [hfl_win]
    unfold vcReadHeapPlace
    dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
    have h88 : Int64.ofInt ((0 : Int64).toInt + (88 : Nat)) = 88 := rfl
    have hrd_win : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 88 (.ptr (.int .u8)) =
        some (.ptr ctx.ibw.winBid ctx.ibw.winOff) := by
      have hw_f := hc.ibw_inv.2.2.2.2.2.2.2.2.2.2.1
      rw [readField?_inflate_state_eq] at hw_f
      exact hw_f
    rw [h88, hrd_win]
    refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), by decide, by decide, ?_⟩
    rw [hlu_put, vcDiscardAssignStepCont_some]
    simp only [Sem.assignOpToBin?, vcCast_ptr, vcPureCast?, CTy.unqual, ValScalarTyped]
    refine ⟨trivial, Or.inr ⟨_, _, rfl⟩, fun off_p hoff_p => ?_⟩
    subst hoff_p
    let winPtr : Val := .ptr ctx.ibw.winBid ctx.ibw.winOff
    let rv1 := { rv with put := winPtr }
    have hset_put : (mkIbRegs ctx rv).set "put" (.ptr ctx.ibw.winBid ctx.ibw.winOff) (.ptr (.int .u8)) =
        mkIbRegs ctx rv1 := rfl
    rw [hset_put]
    -- 2. `left = state->wsize;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    have hlu_left1 : (mkIbRegs ctx rv1).lookup "left" =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits rv.left), .int .u32) := rfl
    have hlu_st1 : (mkIbRegs ctx rv1).lookup "state" =
        some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
    rw [hlu_left1, vcDiscardAssignVarCont_some, vcExprR_arrow_mk, vcExprR_var_mk, hlu_st1, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    have hfl_ws : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "wsize" =
        some (72, .int .u32) :=
      (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
        (sty := .structTy "inflate_state") rfl
        (by zlib_schema_field_tac : inflateStateSchema.field? "wsize" = some _)
    dsimp only [CTy.decay, CTy.unqual]
    rw [hfl_ws]
    unfold vcReadHeapPlace
    dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
    have h72 : Int64.ofInt ((0 : Int64).toInt + (72 : Nat)) = 72 := rfl
    have hrd_ws : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 72 (.int .u32) =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ ctx.ibw.wbits))) := by
      have hws_nf := hc.ibw_inv.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold readNatField? at hws_nf
      rw [readField?_inflate_state_eq] at hws_nf
      dsimp only at hws_nf
      have h72o : Int64.ofNat 72 = (72 : Int64) := rfl
      rw [h72o] at hws_nf
      cases hr : Sem.readVal ctx.prog.tags m ctx.ibw.stBid 72 (.int .u32) with
      | none => simp [hr] at hws_nf
      | some v =>
        rcases v with _ | _ | ⟨ik, bv⟩ | _ | _ | _
        all_goals try (simp [hr] at hws_nf; done)
        have hik : ik = .u32 := by
          unfold Sem.readVal at hr; rw [hstb] at hr
          dsimp only [CTy.unqual, CTy.intKind?, bind, Option.bind] at hr
          cases hal : Mem.isAligned stblk 72 IntKind.u32.align
          · simp [hal, guard] at hr
          · cases hrb : m.readBytes ctx.ibw.stBid 72 IntKind.u32.bytes with
            | none => simp [hal, hrb, guard] at hr
            | some bs =>
              cases hdec : Mem.decodeInt .u32 bs with
              | none => simp [hal, hrb, hdec, guard] at hr
              | some _ =>
                simp only [hal, hrb, hdec, guard, pure, ↓reduceIte, Option.some.injEq] at hr
                injection hr with hik _; exact hik.symm
        subst hik
        simp only [hr, bind, Option.bind, IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq] at hws_nf
        congr 2; apply BitVec.eq_of_toNat_eq
        rw [hws_nf]; dsimp only [IntKind.bits]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hws_lt32]
    rw [h72, hrd_ws]
    refine ⟨rfl, ⟨stblk, hstb⟩, (fun _ hp => by cases hp), by decide, by decide, ?_⟩
    rw [hlu_left1, vcDiscardAssignStepCont_some]
    dsimp only [Sem.assignOpToBin?]
    rw [vcCast_u32_id]
    refine ⟨rfl, ⟨_, rfl⟩, fun bv_ws hbv_ws => ?_⟩
    subst hbv_ws
    let wsize := 2 ^ ctx.ibw.wbits
    let rv2 := { rv with put := winPtr, left := wsize }
    have hset_left2 : (mkIbRegs ctx rv1).set "left"
        (.int .u32 (BitVec.ofNat IntKind.u32.bits wsize)) (.int .u32) = mkIbRegs ctx rv2 := rfl
    rw [hset_left2]
    -- 3. `state->whave = left;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_arrow_mk,
      vcExprL_arrow_mk, vcExprR_var_mk]
    have hlu_st2 : (mkIbRegs ctx rv2).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
    have hlu_left2 : (mkIbRegs ctx rv2).lookup "left" =
        some (.int .u32 (BitVec.ofNat IntKind.u32.bits wsize), .int .u32) := rfl
    rw [hlu_st2, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    have hfl_wh : fieldLayout? ctx.prog.tags (.structTy "inflate_state") "whave" =
        some (76, .int .u32) :=
      (inflateStateLayoutOK_of_init ctx.h).fieldLayout?_some
        (sty := .structTy "inflate_state") rfl
        (by zlib_schema_field_tac : inflateStateSchema.field? "whave" = some _)
    dsimp only [CTy.decay, CTy.unqual]
    rw [hfl_wh]
    dsimp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
    rw [vcExprR_var_mk, hlu_left2, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    unfold vcAssignPlaceFinish
    have h76 : Int64.ofInt ((0 : Int64).toInt + (76 : Nat)) = 76 := rfl
    rw [h76]
    dsimp only [Sem.assignOpToBin?, CTy.decay]
    rw [vcCast_u32_id]
    have hsz_u32 : sizeofTy ctx.prog.tags (.int .u32) = 4 := sizeofTy_int _ _
    have hal_u32 : alignofTy ctx.prog.tags (.int .u32) = 4 := alignofTy_int _ _
    obtain ⟨m1, hwr_wh, hrd_wh, hmut_wh⟩ :=
      writeVal_state_scalar (m := m) hc.ibw_inv 76 (.int .u32)
        (.int .u32 (BitVec.ofNat IntKind.u32.bits wsize)) (by rw [hsz_u32]; decide)
        ⟨2, by rw [hal_u32]⟩ (by rw [hal_u32]) rfl ⟨_, rfl⟩
    rw [hsz_u32] at hmut_wh
    refine ⟨⟨stblk, hstb⟩, (fun _ hp => by cases hp), ⟨_, rfl⟩, ?_⟩
    change Sem.writeVal m ctx.ibw.stBid 76 (.int .u32)
      (.int .u32 (BitVec.ofNat IntKind.u32.bits wsize)) = some m1 at hwr_wh
    rw [hwr_wh]
    dsimp only
    -- Establish `IbStateAt` and `IbWin` on `m1`
    let sf1 := { sf with whave := wsize }
    have hsf1 : IbStateAt ctx m1 sf1 := by
      rcases hc.state_at with ⟨b1, b2, _, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
        r1, r2, _, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
      have hdisj := fun off ty (hbound : off + sizeofTy ctx.prog.tags ty ≤ 808)
          (hd : off + sizeofTy ctx.prog.tags ty ≤ 76 ∨ 80 ≤ off) =>
        state_readVal_disj (m1 := m) hc.ibw_inv hmut_wh off ty hbound hd
      exact ⟨b1, b2, Nat.le_refl _, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
        (hdisj 8 _ (by rw [sizeofTy_int]; decide) (Or.inl (by rw [sizeofTy_int]; decide))).trans r1,
        (hdisj 12 _ (by rw [sizeofTy_int]; decide) (Or.inl (by rw [sizeofTy_int]; decide))).trans r2,
        hrd_wh,
        IbRdK.congr (hdisj 108 _ (by rw [sizeofTy_int]; decide) (Or.inr (by decide))) r4,
        IbRdK.congr (hdisj 112 _ (by rw [sizeofTy_int]; decide) (Or.inr (by decide))) r5,
        IbRdK.congr (hdisj 116 _ (by rw [sizeofTy_int]; decide) (Or.inr (by decide))) r6,
        IbRdK.congr (hdisj 120 _ (by rw [sizeofTy_ptr]; decide) (Or.inr (by decide))) r7,
        IbRdK.congr (hdisj 128 _ (by rw [sizeofTy_ptr]; decide) (Or.inr (by decide))) r8,
        IbRdK.congr (hdisj 136 _ (by rw [sizeofTy_int]; decide) (Or.inr (by decide))) r9,
        IbRdK.congr (hdisj 140 _ (by rw [sizeofTy_int]; decide) (Or.inr (by decide))) r10,
        IbRdK.congr (hdisj 144 _ (by rw [sizeofTy_int]; decide) (Or.inr (by decide))) r11,
        IbRdK.congr (hdisj 148 _ (by rw [sizeofTy_int]; decide) (Or.inr (by decide))) r12,
        IbRdK.congr (hdisj 152 _ (by rw [sizeofTy_int]; decide) (Or.inr (by decide))) r13,
        IbRdK.congr (hdisj 156 _ (by rw [sizeofTy_int]; decide) (Or.inr (by decide))) r14,
        IbRdK.congr (hdisj 160 _ (by rw [sizeofTy_ptr]; decide) (Or.inr (by decide))) r15⟩
    obtain ⟨_, _, hwin_ne_st⟩ := ctx.blocks_disj
    have hwin1 : IbWin ctx m1 wsize wsize winPtr := by
      rcases hc.win_ok with ⟨_, _, _, _, _, wblk, hinj_w, hwb, hin_w, hcon_w⟩
      cases hinj_w
      have hrd_full : Readable m (.ptr ctx.ibw.winBid ctx.ibw.winOff) wsize := by
        have hlen_eq : (if sf.whave = 0 then wsize - rv.left else wsize) = wsize := by
          rw [hleft0, Nat.sub_zero]; split <;> rfl
        rw [hlen_eq] at hin_w hcon_w
        exact ⟨ctx.ibw.winBid, ctx.ibw.winOff, wblk, rfl, hwb, hin_w, hcon_w⟩
      rcases hrd_full with ⟨_, _, wblk0, hinj0, hwb0, hin0, hcon0⟩; cases hinj0
      have hput_eq : winPtr = .ptr ctx.ibw.winBid (Int64.ofInt (ctx.ibw.winOff.toInt + (wsize - wsize : Nat))) := by
        dsimp only [winPtr]; rw [Nat.sub_self, Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
      have hne0 : wsize ≠ 0 := by dsimp [wsize]; omega
      exact ⟨Or.inr rfl, Nat.le_refl _, hput_eq,
        ⟨ctx.ibw.winBid, ctx.ibw.winOff, wblk0, rfl, (hmut_wh.2.1 _ hwin_ne_st).trans hwb0,
         by simpa [hne0] using hin0, by simpa [hne0] using hcon0⟩⟩
    have hc_m1 : IbCore ctx strict rv2 sf1 sv
        { regs := mkIbRegs ctx rv2, stack := ctx.stkEnv, mem := m1, os := os } := by
      have hc_st := hc.step_st_mut hmut_wh (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩))) hsf1
        (by
          rcases hc.win_ok with ⟨hwh0, _, hput0, _, _, wblk, hinj_w, hwb, hin_w, hcon_w⟩; cases hinj_w
          have hlen_eq : (if sf.whave = 0 then wsize - rv.left else wsize) = wsize := by
            rw [hleft0, Nat.sub_zero]; split <;> rfl
          rw [hlen_eq] at hin_w hcon_w
          have hlen1 : (if sf1.whave = 0 then wsize - rv.left else wsize) = wsize := by
            rw [hleft0, Nat.sub_zero]; split <;> rfl
          exact ⟨Or.inr rfl, hc.win_ok.2.1, hput0,
            ⟨ctx.ibw.winBid, ctx.ibw.winOff, wblk, rfl, (hmut_wh.2.1 _ hwin_ne_st).trans hwb,
             by rw [hlen1]; exact hin_w, by rw [hlen1]; exact hcon_w⟩⟩)
      exact hc_st.with_regs rv2 hc.ret_ty hc.len_ty hc.from_ty hc.copy_ty
        hc.bits_le hc.hold_lt hc.have_lt hc_st.in_buf hwin1
    -- 4. `if (out(out_desc, put, left)) { ret = Z_BUF_ERROR; goto inf_leave; }`
    rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk, vcExprR_var_mk]
    have hlu_out : (mkIbRegs ctx rv2).lookup "out" = some (.fnPtr ctx.outSym, outFuncParamTy) := rfl
    have hlu_od : (mkIbRegs ctx rv2).lookup "out_desc" = some (ctx.outDesc, .ptr .void) := rfl
    have hlu_put2 : (mkIbRegs ctx rv2).lookup "put" = some (winPtr, .ptr (.int .u8)) := rfl
    rw [hlu_out, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    obtain ⟨c_out, hc_out_lu, hc_sym, hc_ret, hc_ptys, hc_var, hc_pre, hc_post⟩ :=
      contractsFor_lookup (strict := strict) ctx.outSpecs_outSym
    dsimp only [CTy.decay, CTy.unqual]
    rw [hc_out_lu]
    have hptys_eq : ([.ptr .void, .ptr (.int .u8), .int .u32] : List CTy).map CTy.unqual =
        c_out.paramTys.map CTy.unqual := by rw [hc_ptys]; rfl
    refine ⟨hc_sym, hc_ret.symm, hptys_eq, hc_var.symm, ?_⟩
    have hod_ne_undef : ctx.outDesc ≠ .undef := by
      rcases ctx.houtDesc_ty with h | ⟨_, _, h⟩ <;> rw [h] <;> exact Val.noConfusion
    rw [vcCallArgs_cons_mk, vcExprR_var_mk, hlu_od, vcVarCont_some]
    refine ⟨by decide, by decide, hod_ne_undef, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk, hlu_put2, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk, hlu_left2, vcVarCont_some]
    refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, List.cons_append, CTy.decay]
    rw [hc_ptys, hc_var]
    dsimp only [ibOutCbSpec2]
    let wsBv : BitVec IntKind.u32.bits := BitVec.ofNat IntKind.u32.bits wsize
    have hws_co : Sem.ofIntCast .u32 (wsBv.toNat : Int) = .int .u32 wsBv := by
      dsimp only [Sem.ofIntCast]
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hco_out : Sem.coerceCallArgs m1 [.ptr .void, .ptr (.int .u8), .int .u32] false
        [(ctx.outDesc, .ptr .void), (winPtr, .ptr (.int .u8)), (.int .u32 wsBv, .int .u32)] =
        some [ctx.outDesc, winPtr, .int .u32 wsBv] := by
      rcases ctx.houtDesc_ty with hod | ⟨_, _, hod⟩ <;>
        simp [hod, winPtr, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.isVoid,
          CTy.intKind?, IntKind.signed, hws_co, bind, Option.bind]
    rw [hco_out]
    refine ⟨hc_pre m1 os _ hc.bud_ok (hc_m1.out_pre ⟨ctx.outDesc, winPtr, wsBv, rfl⟩), fun outRv m_cb os_cb hpo_cb => ?_⟩
    rw [hc_post] at hpo_cb
    rcases hpo_cb with ⟨_, _, _, r_out, _, rfl, herr_cb, hstr_cb, hbud_cb, hnext_cb, hnhl_cb, hhk_cb, hpres_cb, hnew_cb⟩
    have hc_cb := hc_m1.step_callback_preserve herr_cb hstr_cb (fun hb => by rwa [hbud_cb])
      hnext_cb hpres_cb hnew_cb hnhl_cb hhk_cb
    unfold vcBranch vcTruthy
    dsimp only
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · -- Nonzero return from `out`: `ret = Z_BUF_ERROR; goto inf_leave;`
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk,
        vcExprDiscard_assign_var_mk]
      have hlu_ret2 : (mkIbRegs ctx rv2).lookup "ret" = some (rv.ret, .int .i32) := rfl
      rw [hlu_ret2, vcDiscardAssignVarCont_some, vcExprR_paren_mk, vcExprR_unary_mk, vcExprR_lit_mk]
      unfold vcUnary vcIntUnOp
      simp only [Sem.ofIntCast, ik_promote_i32, IntKind.signed, IntKind.inRange, ↓reduceIte, valIntNum]
      refine ⟨by decide, by decide, by decide, ?_⟩
      rw [hlu_ret2, vcDiscardAssignStepCont_some]
      simp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.ofIntCast, CTy.unqual, CTy.isVoid,
        CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum,
        BitVec.ofInt_toInt, ValScalarTyped]
      refine ⟨by trivial, ⟨_, rfl⟩, fun bv_r hbv_r => ?_⟩
      subst hbv_r
      let r_buf : BitVec IntKind.i32.bits := BitVec.ofInt IntKind.i32.bits (-5)
      let rv_g := { rv2 with ret := .int .i32 r_buf }
      have hset_ret : (mkIbRegs ctx rv2).set "ret"
          (.int .i32 (BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 5).toInt))) (.int .i32) =
          mkIbRegs ctx rv_g := rfl
      rw [hset_ret, vcStmtListGen_singleton_mk, vcStmtGen_gotoStmt_mk]
      dsimp only
      have hex1 : ({ regs := mkIbRegs ctx rv_g, stack := ctx.stkEnv, mem := m_cb, os := os_cb } : SymState).exitBlock
          (mkIbRegs ctx rv2).length ctx.stkEnv.length =
          { regs := mkIbRegs ctx rv_g, stack := ctx.stkEnv, mem := m_cb, os := os_cb } :=
        exitBlock_same_len rfl rfl
      have hex2 : ({ regs := mkIbRegs ctx rv_g, stack := ctx.stkEnv, mem := m_cb, os := os_cb } : SymState).exitBlock
          (mkIbRegs ctx rv).length ctx.stkEnv.length =
          { regs := mkIbRegs ctx rv_g, stack := ctx.stkEnv, mem := m_cb, os := os_cb } :=
        exitBlock_same_len rfl rfl
      rw [hex1, hex2]
      exact ⟨rfl, rfl, hg _ ⟨rv_g, sf1, sv, r_buf, rfl,
        hc_cb.with_regs rv_g (Or.inl ⟨_, rfl⟩) hc_cb.len_ty hc_cb.from_ty hc_cb.copy_ty
          hc_cb.bits_le hc_cb.hold_lt hc_cb.have_lt hc_cb.in_buf hc_cb.win_ok⟩⟩
    · -- Zero return from `out`: normal continuation
      have hex_cb : ({ regs := mkIbRegs ctx rv2, stack := ctx.stkEnv, mem := m_cb, os := os_cb } : SymState).exitBlock
          (mkIbRegs ctx rv).length ctx.stkEnv.length =
          { regs := mkIbRegs ctx rv2, stack := ctx.stkEnv, mem := m_cb, os := os_cb } :=
        exitBlock_same_len rfl rfl
      rw [hex_cb]
      have hlt_pres : IbLenTables ctx m sf → IbLenTables ctx m_cb sf1 := by
        intro hlt0
        have hlt_sf1 : IbLenTables ctx m sf1 := by
          rcases hlt0 with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨h1, h2, h3, h4, h5, h6⟩
        have hlt_m1 := hlt_sf1.of_st_memMut_below_codes (by decide) hc.frame hc_m1.frame
          hc.ibw_inv hc_m1.ibw_inv hmut_wh
        obtain ⟨_, hstb1, _⟩ := hc_m1.ibw_inv.1
        exact hlt_m1.of_non_st_eq
          (fun b hm0b hne => (hc_cb.frame.libOk.2.2.roGlobals b hm0b hne).trans
            (hc_m1.frame.libOk.2.2.roGlobals b hm0b hne).symm)
          (hpres_cb ctx.ibw.stBid (Option.isSome_iff_exists.mpr ⟨_, hstb1⟩) (Or.inl (Or.inr (Or.inl rfl))))
          hc_cb.ibw_inv
      exact ⟨rfl, rfl, hk wsize winPtr wsize _ hws_pos (Nat.le_refl _) hc_cb hbud_cb hlt_pres⟩
  · have hleft_pos : 1 ≤ rv.left := by
      by_cases hz : rv.left = 0
      · revert h_ne0; simp [Sem.cmpOrd, hz, IntKind.bits]
      · omega
    exact ⟨rfl, rfl, hk rv.left rv.put sf.whave _ hleft_pos hc.win_ok.2.1 hc rfl id⟩

end Zlib.Proof.Infback
