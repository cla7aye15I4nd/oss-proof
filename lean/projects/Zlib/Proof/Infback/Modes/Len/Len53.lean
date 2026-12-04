import Zlib.Proof.Infback.Modes.Len.Len52

/-!
# `Zlib.Proof.InfbackModesLen53` — `ROOM()` with the case split exported (for the copy loop)
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `ROOM()` as `vc_room`, additionally exporting: if `left = 0` the window was flushed
(`left' = whave' = wsize`), otherwise `left`, `put`, `whave` are unchanged. -/
theorem vc_room' {ctx : IbCtx} {strict : Bool}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {sfx0 sfx1 sfx2 : LitSuffix} {lb0 lb1 lb2 : LitRadix} {raw0 raw1 raw2 : Option String}
    (hc : IbCore ctx strict rv sf sv s)
    (hg : ∀ s_g, GotoLeavePost ctx strict s_g → k.onGoto "inf_leave" s_g)
    (hk : ∀ left' put' whave' s',
      1 ≤ left' → left' ≤ 2 ^ ctx.ibw.wbits →
      ((rv.left = 0 ∧ left' = 2 ^ ctx.ibw.wbits ∧ whave' = 2 ^ ctx.ibw.wbits) ∨
        (rv.left ≠ 0 ∧ left' = rv.left ∧ put' = rv.put ∧ whave' = sf.whave)) →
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
    have hptys_eq : ([.ptr .void, .ptr (.int .u8), .int .u32] : List CTy).map Sem.dispatchParameter =
        c_out.paramTys.map Sem.dispatchParameter := by rw [hc_ptys]; rfl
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
      exact ⟨rfl, rfl, hk wsize winPtr wsize _ hws_pos (Nat.le_refl _) (Or.inl ⟨hleft0, rfl, rfl⟩) hc_cb hbud_cb hlt_pres⟩
  · have hleft_pos : 1 ≤ rv.left := by
      by_cases hz : rv.left = 0
      · revert h_ne0; simp [Sem.cmpOrd, hz, IntKind.bits]
      · omega
    exact ⟨rfl, rfl, hk rv.left rv.put sf.whave _ hleft_pos hc.win_ok.2.1
      (Or.inr ⟨by omega, rfl, rfl, rfl⟩) hc rfl id⟩

end Zlib.Proof.Infback
