import Zlib.Proof.Infback.Modes.Len.Len22

/-!
# `Zlib.Proof.InfbackModesLen23` — field stores of `RESTORE()` (`strm->avail_* = reg`,
`state->hold = hold`, `state->bits = bits`)
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem IbStateAt.congr_mid {ctx : IbCtx} {m m' : Mem} {sf : IbFields} {lo hi : Nat}
    (hibw : InflateBackInv ctx.prog.tags m (.ptr ctx.sb 0) ctx.ibw)
    (hsf : IbStateAt ctx m sf)
    (hmut : MemMutRange m m' ctx.ibw.stBid lo hi) (hlo : 80 ≤ lo) (hhi : hi ≤ 108) :
    IbStateAt ctx m' sf := by
  rcases hsf with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
  have hlo' := fun off ty (hb : off + sizeofTy ctx.prog.tags ty ≤ 808) (hd : off + sizeofTy ctx.prog.tags ty ≤ lo ∨ hi ≤ off) =>
    state_readVal_disj (m1 := m) hibw hmut off ty hb hd
  exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, t1, t2, t3,
    (hlo' 8 _ (by rw [sizeofTy_int]; decide) (Or.inl (by rw [sizeofTy_int]; change 12 ≤ lo; omega))).trans r1,
    (hlo' 12 _ (by rw [sizeofTy_int]; decide) (Or.inl (by rw [sizeofTy_int]; change 16 ≤ lo; omega))).trans r2,
    (hlo' 76 _ (by rw [sizeofTy_int]; decide) (Or.inl (by rw [sizeofTy_int]; change 80 ≤ lo; omega))).trans r3,
    IbRdK.congr (hlo' 108 _ (by rw [sizeofTy_int]; decide) (Or.inr hhi)) r4,
    IbRdK.congr (hlo' 112 _ (by rw [sizeofTy_int]; decide) (Or.inr (by omega))) r5,
    IbRdK.congr (hlo' 116 _ (by rw [sizeofTy_int]; decide) (Or.inr (by omega))) r6,
    IbRdK.congr (hlo' 120 _ (by rw [sizeofTy_ptr]; decide) (Or.inr (by omega))) r7,
    IbRdK.congr (hlo' 128 _ (by rw [sizeofTy_ptr]; decide) (Or.inr (by omega))) r8,
    IbRdK.congr (hlo' 136 _ (by rw [sizeofTy_int]; decide) (Or.inr (by omega))) r9,
    IbRdK.congr (hlo' 140 _ (by rw [sizeofTy_int]; decide) (Or.inr (by omega))) r10,
    IbRdK.congr (hlo' 144 _ (by rw [sizeofTy_int]; decide) (Or.inr (by omega))) r11,
    IbRdK.congr (hlo' 148 _ (by rw [sizeofTy_int]; decide) (Or.inr (by omega))) r12,
    IbRdK.congr (hlo' 152 _ (by rw [sizeofTy_int]; decide) (Or.inr (by omega))) r13,
    IbRdK.congr (hlo' 156 _ (by rw [sizeofTy_int]; decide) (Or.inr (by omega))) r14,
    IbRdK.congr (hlo' 160 _ (by rw [sizeofTy_ptr]; decide) (Or.inr (by omega))) r15⟩

/-- `strm->fld = x;` for a `uInt` stream field at `off < 56` and a `u32` register `x`. -/
theorem vc_strm_store_u32 {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {m : Mem} {os : OSState} {k : ContPost}
    {fld x : String} {off n : Nat}
    (hc : IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os })
    (hfl : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) fld =
      some (off, .typedef "uInt" (.int .u32)))
    (hoff : Int64.ofInt ((0 : Int64).toInt + (off : Nat)) = Int64.ofNat off)
    (hoffb : off + 4 ≤ 56) (hal : off % 4 = 0)
    (hlu : (mkIbRegs ctx rv).lookup x = some (.int .u32 (BitVec.ofNat 32 n), .int .u32))
    (hk : ∀ m', MemMutRange m m' ctx.sb off (off + 4) →
      Sem.readVal ctx.prog.tags m' ctx.sb (Int64.ofNat off) (.typedef "uInt" (.int .u32)) =
        some (.int .u32 (BitVec.ofNat 32 n)) →
      IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os } →
      k.normal { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os }
      (.expr (.assign .eq (.arrow (.var "strm") fld) (.var x))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_strm : (mkIbRegs ctx rv).lookup "strm" = some (.ptr ctx.sb 0, strmParamTy) := rfl
  rw [hlu_strm]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_var_mk, hlu, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  unfold vcAssignPlaceFinish
  rw [hoff]
  rcases hc.sb_tc with ⟨_, _, sblk, hinj, hsb, hsp, hsin, hsal⟩; cases hinj
  have hsz_z : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 :=
    (zStreamLayoutOK_of_init ctx.h).sizeEq
  have hal_z : alignofTy ctx.prog.tags (.structTy "z_stream_s") = 8 :=
    (zStreamLayoutOK_of_init ctx.h).alignEq
  have hsz_u32 : sizeofTy ctx.prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ _
  have hal_u32 : alignofTy ctx.prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← alignofTy_unqual]; exact alignofTy_int _ _
  have htn0 : (0 : Int64).toInt.toNat = 0 := rfl
  have hoi : (Int64.ofNat off).toInt = (off : Int) := int64_ofNat_toInt (by omega)
  have htn : (Int64.ofNat off).toInt.toNat = off := by rw [hoi]; rfl
  have hin : Mem.inBounds sblk (Int64.ofNat off) (sizeofTy ctx.prog.tags (.typedef "uInt" (.int .u32))) = true := by
    have hb := inBounds_iff.mp hsin; rw [hsz_z, htn0] at hb
    rw [inBounds_iff, htn, hsz_u32]; exact ⟨by rw [hoi]; omega, by omega⟩
  have hal' : Mem.isAligned sblk (Int64.ofNat off) (alignofTy ctx.prog.tags (.typedef "uInt" (.int .u32))) = true := by
    rw [hal_z] at hsal; rw [hal_u32]
    unfold Mem.isAligned at hsal ⊢
    have h0i : (0 : Int64).toInt = 0 := rfl
    rw [h0i] at hsal; rw [hoi]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsal ⊢
    refine ⟨⟨by omega, by decide⟩, ?_⟩
    have : ((off : Int)).toNat = off := Int.toNat_natCast off
    rw [this]; omega
  obtain ⟨m2, hwr, hrd, hmut⟩ :=
    writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags) (m := m) (off := Int64.ofNat off)
      (ty := .typedef "uInt" (.int .u32))
      (v := .int .u32 (BitVec.ofNat 32 n)) hsb hsp hin hal' rfl ⟨_, rfl⟩
  rw [htn, hsz_u32] at hmut
  have hc2 := hc.step_sb_mut hmut (Or.inl (by omega))
  simp only [Sem.assignOpToBin?, vcCast, vcPureCast?, Sem.ofIntCast, CTy.unqual, CTy.isVoid,
    CTy.intKind?, IntKind.signed, Bool.false_eq_true, ↓reduceIte, valIntNum, BitVec.ofInt_natCast]
  dsimp only [IntKind.bits]
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ⟨_, rfl⟩, ?_⟩
  rw [hwr]
  exact hk m2 hmut hrd hc2

end Zlib.Proof.Infback
