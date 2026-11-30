import Zlib.Proof.Infback.Modes.Len.Len23

/-!
# `Zlib.Proof.InfbackModesLen24` — `RESTORE()` pointer stores and state stores
-/

namespace Zlib.Proof.Infback

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

/-- `strm->next_out = put;` -/
theorem vc_strm_store_put {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {m : Mem} {os : OSState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os })
    (hk : ∀ m', MemMutRange m m' ctx.sb 24 32 →
      Sem.readVal ctx.prog.tags m' ctx.sb (Int64.ofNat 24)
        (.ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) = some rv.put →
      IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os } →
      k.normal { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os }
      (.expr (.assign .eq (.arrow (.var "strm") "next_out") (.var "put"))) := by
  obtain ⟨_, _, hput, _⟩ := hc.win_ok
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_strm : (mkIbRegs ctx rv).lookup "strm" = some (.ptr ctx.sb 0, strmParamTy) := rfl
  rw [hlu_strm]
  refine ⟨by decide, by decide, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "next_out" =
      some (24, .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "next_out" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  have hlu : (mkIbRegs ctx rv).lookup "put" = some (rv.put, .ptr (.int .u8)) := rfl
  rw [vcExprR_var_mk, hlu, vcVarCont_some, hput]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  unfold vcAssignPlaceFinish
  have h24 : Int64.ofInt ((0 : Int64).toInt + (24 : Nat)) = 24 := rfl
  rw [h24]
  rcases hc.sb_tc with ⟨_, _, sblk, hinj, hsb, hsp, hsin, hsal⟩; cases hinj
  have hsz_z : sizeofTy ctx.prog.tags (.structTy "z_stream_s") = 112 :=
    (zStreamLayoutOK_of_init ctx.h).sizeEq
  have hal_z : alignofTy ctx.prog.tags (.structTy "z_stream_s") = 8 :=
    (zStreamLayoutOK_of_init ctx.h).alignEq
  let noTy : CTy := .ptr (.typedef "Bytef" (.typedef "Byte" (.int .u8)))
  have hsz_p : sizeofTy ctx.prog.tags noTy = 8 := sizeofTy_ptr _ _
  have hal_p : alignofTy ctx.prog.tags noTy = 8 := by unfold alignofTy alignofAux; rfl
  have htn0 : (0 : Int64).toInt.toNat = 0 := rfl
  have htn24 : (24 : Int64).toInt.toNat = 24 := rfl
  have hin : Mem.inBounds sblk 24 (sizeofTy ctx.prog.tags noTy) = true := by
    have hb := inBounds_iff.mp hsin; rw [hsz_z, htn0] at hb
    rw [inBounds_iff, htn24, hsz_p]; exact ⟨by decide, by omega⟩
  have hal' : Mem.isAligned sblk 24 (alignofTy ctx.prog.tags noTy) = true := by
    rw [hal_z] at hsal; rw [hal_p]
    unfold Mem.isAligned at hsal ⊢
    have h0i : (0 : Int64).toInt = 0 := rfl
    have h24i : (24 : Int64).toInt = 24 := rfl
    rw [h0i] at hsal; rw [h24i]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsal ⊢
    exact ⟨⟨by decide, by decide⟩, by omega⟩
  have hvt : ValScalarTyped noTy (.ptr ctx.ibw.winBid
      (Int64.ofInt (ctx.ibw.winOff.toInt + (2 ^ ctx.ibw.wbits - rv.left : Nat)))) := Or.inr ⟨_, _, rfl⟩
  obtain ⟨m2, hwr, hrd, hmut⟩ :=
    writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags) (m := m) (off := 24) (ty := noTy)
      hsb hsp hin hal' rfl hvt
  rw [htn24, hsz_p] at hmut
  have hc2 := hc.step_sb_mut hmut (Or.inl (by decide))
  dsimp only [Sem.assignOpToBin?, vcCast]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), hvt, ?_⟩
  rw [hwr]
  exact hk m2 hmut (by rw [hput]; exact hrd) hc2

/-- `strm->next_in = next;` -/
theorem vc_strm_store_next {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {sf : IbFields} {sv : IbStkVals} {m : Mem} {os : OSState} {k : ContPost}
    (hc : IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os })
    (hk : ∀ m', MemMutRange m m' ctx.sb 0 8 →
      Sem.readVal ctx.prog.tags m' ctx.sb 0
        (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) = some sv.next →
      IbCore ctx strict rv sf sv { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os } →
      k.normal { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os }
      (.expr (.assign .eq (.arrow (.var "strm") "next_in") (.var "next"))) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard vcExprL vcExprR
  have hlu_strm : (mkIbRegs ctx rv).lookup "strm" = some (.ptr ctx.sb 0, strmParamTy) := rfl
  have hlu_nx_r : (mkIbRegs ctx rv).lookup "next" = none := rfl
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
  obtain ⟨⟨nblk, hnb, _⟩, hrn, _, _⟩ := hc.stk_at
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  rw [hrn]
  refine ⟨rfl, ⟨nblk, hnb⟩, (fun _ hp => by cases hp), ?_⟩
  unfold vcAssignPlaceFinish
  have h0 : Int64.ofInt ((0 : Int64).toInt + (0 : Nat)) = 0 := rfl
  rw [h0]
  rcases hc.sb_tc with ⟨_, _, sblk1, hinj1, hsb1, hsp1, hsin1, hsal1⟩; cases hinj1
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
    simpa [ValScalarTyped, CTy.unqual] using hc.in_buf.1
  have hcast_nx : vcPureCast? niTy sv.next = some sv.next := by
    rcases hc.in_buf.1 with hnx | ⟨_, _, hnx⟩ <;> rw [hnx] <;> rfl
  obtain ⟨m2, hwr_ni, hrd, hmut_ni⟩ :=
    writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags) (m := m) (off := 0) (ty := niTy)
      hsb1 hsp1 hin0 hal0 rfl hvt_nx
  rw [htn0, hsz_p] at hmut_ni
  have hc2 := hc.step_sb_mut hmut_ni (Or.inl (by decide))
  dsimp only [Sem.assignOpToBin?, vcCast]
  rw [hcast_nx]
  refine ⟨⟨sblk1, hsb1⟩, (fun _ hp => by cases hp), hvt_nx, ?_⟩
  rw [hwr_ni]
  exact hk m2 hmut_ni hrd hc2

end Zlib.Proof.Infback
