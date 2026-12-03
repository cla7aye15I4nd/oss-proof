import Zlib.Proof.Infback.Modes.Len.Len30

/-!
# `Zlib.Proof.InfbackModesLen31` — `next = (unsigned char *)strm->next_in;` and the whole `LOAD()`
-/

namespace Zlib.Proof.Infback

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Infback Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem vc_load_next {ctx : IbCtx} {strict : Bool} {contracts : ContractEnv}
    {rv : IbRegs} {m : Mem} {os : OSState} {k : ContPost} {sblk nblk : Block} {nx : Val}
    (hsb : m.blocks ctx.sb = some sblk)
    (hrd : Sem.readVal ctx.prog.tags m ctx.sb (ctx.sOff 0)
      (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) = some nx)
    (hnx : nx = .null ∨ ∃ b o, nx = .ptr b o)
    (hnb : m.blocks ctx.nextBid = some nblk) (hnsz : nblk.size = 8) (hnperm : nblk.perm = .rw)
    (hnba : nblk.baseAddr.toNat % 8 = 0)
    (hk : ∀ m', MemMutRange m m' ctx.nextBid 0 8 →
      Sem.readVal ctx.prog.tags m' ctx.nextBid 0 inNextPtrTy = some nx →
      k.normal { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m', os := os }) :
    vcStmtGen strict ctx.prog zlibPointerConfig contracts ctx.baseEnv (.int .i32) k
      { regs := mkIbRegs ctx rv, stack := ctx.stkEnv, mem := m, os := os }
      (.expr (.assign .eq (.var "next") (.cast inNextPtrTy (.arrow (.var "strm") "next_in")))) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  have hlu_nx : (mkIbRegs ctx rv).lookup "next" = none := rfl
  have hlu_nx_s : ctx.stkEnv.lookup "next" = some (ctx.nextBid, inNextPtrTy) := rfl
  rw [hlu_nx, vcDiscardAssignVarCont_none, vcExprL_var_mk, hlu_nx]
  refine ⟨rfl, ?_⟩
  rw [hlu_nx_s]
  dsimp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_cast_mk, vcExprR_arrow_mk, vcExprR_var_mk]
  have hlu_p : (mkIbRegs ctx rv).lookup "strm" = some (.ptr ctx.sb ctx.soff, strmParamTy) := rfl
  rw [hlu_p, vcVarCont_some]
  refine ⟨by decide, by simp, Val.noConfusion, ?_⟩
  have hfl : fieldLayout? ctx.prog.tags (.typedef "z_stream" (.structTy "z_stream_s")) "next_in" =
      some (0, .ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) :=
    (zStreamLayoutOK_of_init ctx.h).fieldLayout?_some
      (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl
      (by zlib_schema_field_tac : zStreamSchema.field? "next_in" = some _)
  dsimp only [CTy.decay, CTy.unqual]
  rw [hfl]
  unfold vcReadHeapPlace
  dsimp only [CTy.unqual, isNonAggRvalTy, CTy.decay]
  have hrd' : Sem.readVal ctx.prog.tags m ctx.sb (Int64.ofInt (ctx.soff.toInt + (0 : Nat)))
      (.ptr (.const_ (.typedef "Bytef" (.typedef "Byte" (.int .u8))))) = some nx := hrd
  rw [hrd']
  refine ⟨rfl, ⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  have hcast : vcPureCast? inNextPtrTy nx = some nx := by
    rcases hnx with h | ⟨b, o, h⟩ <;> subst h <;> rfl
  simp only [vcCast, hcast]
  unfold vcAssignPlaceFinish
  have hsz_nx : sizeofTy ctx.prog.tags inNextPtrTy = 8 := sizeofTy_ptr _ _
  have hal_nx : alignofTy ctx.prog.tags inNextPtrTy = 8 := by unfold alignofTy alignofAux; rfl
  have hin_nx : Mem.inBounds nblk 0 (sizeofTy ctx.prog.tags inNextPtrTy) = true := by
    rw [inBounds_iff, hsz_nx, hnsz]; decide
  have hal_nx_ok : Mem.isAligned nblk 0 (alignofTy ctx.prog.tags inNextPtrTy) = true := by
    unfold Mem.isAligned
    rw [hal_nx]
    have h0i : (0 : Int64).toInt = 0 := rfl
    rw [h0i]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨by decide, by decide⟩, by omega⟩
  have hvt : ValScalarTyped inNextPtrTy nx := by
    rcases hnx with h | ⟨b, o, h⟩ <;> subst h
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, rfl⟩
  obtain ⟨m', hwr, hrd', hmut⟩ :=
    writeVal_scalar_some_readVal_memMut (tags := ctx.prog.tags) (m := m) (off := 0) (ty := inNextPtrTy)
      hnb hnperm hin_nx hal_nx_ok rfl hvt
  have htn0 : (0 : Int64).toInt.toNat = 0 := rfl
  rw [htn0, hsz_nx] at hmut
  dsimp only [Sem.assignOpToBin?, vcCast]
  rw [hcast]
  refine ⟨⟨nblk, hnb⟩, (fun _ hp => by cases hp), hvt, ?_⟩
  rw [hwr]
  exact hk m' hmut hrd'

end Zlib.Proof.Infback
