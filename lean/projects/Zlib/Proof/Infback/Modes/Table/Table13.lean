import Zlib.Proof.Infback.Modes.Table.Table12

/-!
# `Zlib.Proof.InfbackModesTable13` — piece-4 helpers (mode write with footprint, table transport)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `state->mode = NAME;` exporting the byte footprint (copy of `vc_set_mode`). -/
theorem vc_set_mode_mut {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {s : SymState} {k : ContPost}
    {name : String} {mv : Nat}
    (hc : IbCore ctx strict rv sf sv s)
    (hlu_r : (mkIbRegs ctx rv).lookup name = none)
    (hlu_s : ctx.stkEnv.lookup name = none)
    (hlu_g : ctx.baseEnv.lookup name = none)
    (henum : Sem.enumConst? ctx.prog.tags name = some (mv : Int))
    (hmv : mv < 2 ^ 31)
    (hk : ∀ s',
      IbCore ctx strict rv { sf with mode := mv } sv s' →
      s'.os = s.os →
      MemMutRange s.mem s'.mem ctx.ibw.stBid 8 12 →
      k.normal s') :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k s
      (.expr (.assign .eq (.arrow (.var "state") "mode") (.var name))) := by
  rcases s with ⟨regs, stk, m, os⟩
  have hregs0 : regs = mkIbRegs ctx rv := hc.regs_eq
  have hstk0 : stk = ctx.stkEnv := hc.stack_eq
  subst hregs0 hstk0
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_st : (mkIbRegs ctx rv).lookup "state" = some (.ptr ctx.ibw.stBid 0, infStatePtrTy) := rfl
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
  rw [vcExprR_var_mk, hlu_r, vcVarCont_none]
  rw [hlu_s, hlu_g, henum]
  simp only [vcAssignPlaceFinish, Sem.assignOpToBin?, vcCast, vcPureCast?, CTy.unqual,
    CTy.isVoid, CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum,
    Sem.ofIntCast]
  have h8 : Int64.ofInt ((0 : Int64).toInt + (8 : Nat)) = 8 := rfl
  rw [h8]
  have hbv : BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits (mv : Int)).toInt =
      BitVec.ofNat 32 mv := by
    change BitVec.ofInt 32 (BitVec.ofInt 32 (mv : Int)).toInt = BitVec.ofNat 32 mv
    rw [BitVec.ofInt_toInt, BitVec.ofInt_natCast]
  rw [hbv]
  obtain ⟨stblk2, hstb2, _⟩ := hc.ibw_inv.1
  have hsz_m : sizeofTy ctx.prog.tags (.typedef "inflate_mode" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have hal_m : alignofTy ctx.prog.tags (.typedef "inflate_mode" (.int .u32)) = 4 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ _
  obtain ⟨m3, hwr_mode, hrd_mode, hmut_mode⟩ :=
    writeVal_state_scalar (m := m) hc.ibw_inv 8 (.typedef "inflate_mode" (.int .u32))
      (.int .u32 (BitVec.ofNat 32 mv)) (by rw [hsz_m]; decide)
      ⟨2, by rw [hal_m]⟩ (by rw [hal_m]) rfl ⟨_, rfl⟩
  rw [hsz_m] at hmut_mode
  refine ⟨⟨stblk2, hstb2⟩, (fun _ hp => by cases hp), ⟨_, rfl⟩, ?_⟩
  change Sem.writeVal m ctx.ibw.stBid 8 (.typedef "inflate_mode" (.int .u32))
    (.int .u32 (BitVec.ofNat 32 mv)) = some m3 at hwr_mode
  rw [hwr_mode]
  dsimp only
  have hsf3 : IbStateAt ctx m3 { sf with mode := mv } := by
    rcases hc.state_at with ⟨_, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
      _, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
    have hdisj := fun off ty (hlo : 12 ≤ off) (hhi : off + sizeofTy ctx.prog.tags ty ≤ 808) =>
      state_readVal_disj (m1 := m) hc.ibw_inv hmut_mode off ty hhi (Or.inr hlo)
    have hrd_u32 : Sem.readVal ctx.prog.tags m3 ctx.ibw.stBid 8 (.int .u32) =
        some (.int .u32 (BitVec.ofNat 32 mv)) := by
      simpa [Sem.readVal, CTy.unqual] using hrd_mode
    exact ⟨(by omega : mv < 2 ^ 32), b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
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
  have hc3 := hc.step_st_mut hmut_mode (Or.inl (by decide)) hsf3
    (hc.win_ok.congr_win (hmut_mode.2.1 _ hwin_ne_st))
  exact hk _ hc3 rfl hmut_mode


theorem ib_pow_bound {L c t : Nat} (h : 2 ^ L ≤ c) (hc : c < 2 ^ (t + 1)) : L ≤ t := by
  refine Classical.byContradiction fun hlt => ?_
  have : 2 ^ (t + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Transport a `PrefixCodeTable` in the state block across any memory change that leaves the
table's bytes readable unchanged. -/
theorem ib_pct_transport {ctx : IbCtx} {m1 m2 : Mem} {toff cnt root : Nat} {isD : Bool} {blk2 : Block}
    (hb2 : m2.blocks ctx.ibw.stBid = some blk2) (hsz2 : 8328 ≤ blk2.size) (hba2 : blk2.baseAddr.toNat % 8 = 0)
    (_htoff : 1384 ≤ toff) (htoffe : toff % 2 = 0) (hend : toff + 4 * cnt ≤ 8312)
    (hpres : ∀ (o : Nat) (ty : CTy), toff ≤ o → o + sizeofTy ctx.prog.tags ty ≤ toff + 4 * cnt →
      Sem.readVal ctx.prog.tags m2 ctx.ibw.stBid (Int64.ofNat o) ty =
        Sem.readVal ctx.prog.tags m1 ctx.ibw.stBid (Int64.ofNat o) ty)
    (h : PrefixCodeTable ctx.prog.tags m1 (.ptr ctx.ibw.stBid (Int64.ofNat toff)) root cnt isD) :
    PrefixCodeTable ctx.prog.tags m2 (.ptr ctx.ibw.stBid (Int64.ofNat toff)) root cnt isD := by
  have hto : (Int64.ofNat toff).toInt = (toff : Int) := int64_ofNat_toInt (by omega)
  refine PrefixCodeTable.of_slotUnchanged hb2 (ib_st_inBounds toff _ hsz2 (by omega))
    (ib_st_aligned toff 2 hba2 (by decide) ⟨4, rfl⟩ htoffe (by omega)) (fun idx hidx => ?_) h
  have e : ∀ d : Nat, d < 4 → Int64.ofInt ((Int64.ofNat toff).toInt + 4 * (idx : Int) + d) =
      Int64.ofNat (toff + 4 * idx + d) := fun d hd => by
    rw [hto, show (toff : Int) + 4 * (idx : Int) + d = ((toff + 4 * idx + d : Nat) : Int) by omega]
    exact ib_i64_ofInt_nat _ (by omega)
  have e0 : Int64.ofInt ((Int64.ofNat toff).toInt + 4 * (idx : Int)) = Int64.ofNat (toff + 4 * idx) := by
    have := e 0 (by decide); simpa using this
  have e1 : Int64.ofInt ((Int64.ofNat toff).toInt + 4 * (idx : Int) + 1) = Int64.ofNat (toff + 4 * idx + 1) := by
    rw [hto, show (toff : Int) + 4 * (idx : Int) + 1 = ((toff + 4 * idx + 1 : Nat) : Int) by omega]
    exact ib_i64_ofInt_nat _ (by omega)
  have e2 : Int64.ofInt ((Int64.ofNat toff).toInt + 4 * (idx : Int) + 2) = Int64.ofNat (toff + 4 * idx + 2) := by
    rw [hto, show (toff : Int) + 4 * (idx : Int) + 2 = ((toff + 4 * idx + 2 : Nat) : Int) by omega]
    exact ib_i64_ofInt_nat _ (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [e0]; exact hpres _ _ (by omega) (by rw [sizeofTy_int]; change _ + 1 ≤ _; omega)
  · rw [e1]; exact hpres _ _ (by omega) (by rw [sizeofTy_int]; change _ + 1 ≤ _; omega)
  · rw [e2]; exact hpres _ _ (by omega) (by rw [sizeofTy_int]; change _ + 2 ≤ _; omega)

/-- State-block reads at offsets `≥ hi` (inside the block) survive a `MemMutRange` below them. -/
theorem ib_st_readVal_pres_mut {ctx : IbCtx} {m m' : Mem} {lo hi : Nat} {stblk : Block}
    (hmut : MemMutRange m m' ctx.ibw.stBid lo hi) (hstb : m.blocks ctx.ibw.stBid = some stblk)
    (hsz : 8328 ≤ stblk.size) (o : Nat) (ty : CTy) (hlo : hi ≤ o) (hb : o + sizeofTy ctx.prog.tags ty ≤ 8328) :
    Sem.readVal ctx.prog.tags m' ctx.ibw.stBid (Int64.ofNat o) ty =
      Sem.readVal ctx.prog.tags m ctx.ibw.stBid (Int64.ofNat o) ty := by
  have ho : (Int64.ofNat o).toInt = (o : Int) := int64_ofNat_toInt (by omega)
  exact readVal_eq_of_memMutRange_disjoint_ib hmut hstb (by rw [ho]; omega)
    (by rw [ho, Int.toNat_natCast]; omega) (Or.inl (by rw [ho, Int.toNat_natCast]; exact hlo))

end Zlib.Proof.Infback
