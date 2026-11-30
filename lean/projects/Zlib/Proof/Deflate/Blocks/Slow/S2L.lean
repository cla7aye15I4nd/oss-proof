import Zlib.Proof.Deflate.Blocks.FlushVC

/-!
# `FLUSH_BLOCK_ONLY` against the relaxed contracts (`Zlib.Proof.DeflateBlocksSlowS2L`)

Copies of `fbTfbCall_vc`, `fbFlushPendingCall_vc`, `fbOnlyList_vc` whose obligations are the relaxed (Lazy)
callee pres and whose continuations receive the relaxed posts, for the lazy-literal arm's flush (C9), where
the full invariant does not hold.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

theorem dbS2_fbTfbCall_vcL {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid winBid : BlockId} {bs : Int} {ss : Nat} {lastV : Int}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hreg : r.lookup "_tr_flush_block" = none)
    (hbs : readIntField? prog.tags m (.ptr stBid 0) "internal_state" "block_start" = some bs)
    (hbs0 : bs ≤ ss) (hlen32 : (ss : Int) - bs < 2 ^ 32)
    (hwin : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0))
    (hss : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hwb : ∃ wblk, m.blocks winBid = some wblk ∧ (0 ≤ bs → bs ≤ (wblk.size : Int)))
    (hk : ∀ (bufPtr : Val) (storedLen : BitVec IntKind.u64.bits),
      (bufPtr = .null ∨ (0 ≤ bs ∧ bufPtr = .ptr winBid (Int64.ofInt bs))) →
      (storedLen.toNat : Int) = (ss : Int) - bs →
      TrFlushBlockPreLazy prog gEnv m0 os0 m os
        [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 (BitVec.ofInt 32 lastV)] ∧
      ∀ m1 os1, TrFlushBlockPostLazy prog gEnv m0 os0 m os
        [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 (BitVec.ofInt 32 lastV)] .void m1 os1 →
        K { regs := r, stack := [], mem := m1, os := os1 } [] []) :
    vcExprDiscard prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv
      { regs := r, stack := [], mem := m, os := os } [] [] (fbTfbCall lastV) K := by
  have hok := internalStateLayoutOK_of_init h
  have hsym : ftfb.spec.sym = "_tr_flush_block" := ftfb.sym_eq
  have hctr : (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts "_tr_flush_block" =
      some ftfb.spec.toCallContract := by
    dsimp only [deflateBlocksSpecEnv]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ffp.sym_eq]; decide), ← hsym,
      Zlib.Proof.SpecEnv.insert_self]; rfl
  unfold fbTfbCall
  rw [vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hreg rfl (by decide) (by decide) h.prog_fnProtos__tr_flush_block ?_
  dsimp only [CTy.unqual]; rw [hctr]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym, ftfb.retTy_eq.symm, by rw [ftfb.paramTys_eq], ftfb.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hs_r, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_paren_mk, vcExprR_cond_mk, vcExprR_binary_mk]
  obtain ⟨hbs_rf, hbs1, hbs2⟩ := readField?_i64_of_readIntField?_fb hok rfl (by deflate_schema_field_tac) rfl hbs
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hbs_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.i64.usualArith .i64 = .i64 from rfl]
  have hbs_rt : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum IntKind.i64 (BitVec.ofInt 64 bs))) = bs :=
    i64_rt_fb hbs1 hbs2
  have hz_rt : valIntNum .i64 (BitVec.ofInt IntKind.i64.bits (valIntNum IntKind.i64 (BitVec.ofInt IntKind.i64.bits (Int.ofNat 0)))) = 0 := by
    decide
  refine ⟨trivial, ?_⟩
  rw [hbs_rt, hz_rt]
  have hrest : ∀ v : Val, (v = .null ∨ (0 ≤ bs ∧ v = .ptr winBid (Int64.ofNat bs.toNat))) →
      vcCallArgs prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv
        { regs := r, stack := [], mem := m, os := os } [] []
        [CExpr.cast (CTy.typedef "ulg" (CTy.int IntKind.u64))
          (CExpr.binary BinOp.sub (CExpr.cast (CTy.int IntKind.i64) ((CExpr.var "s").arrow "strstart"))
              ((CExpr.var "s").arrow "block_start")).paren,
          (CExpr.lit lastV).paren]
        ([] ++ [(Val.ptr stBid 0, huffSPtrTy.decay)] ++ [(v, charfPtrTy)]) fun sArgs argVals =>
        match Sem.coerceCallArgs sArgs.mem ftfb.spec.paramTys ftfb.spec.variadic argVals with
        | some coerced =>
          ftfb.spec.pre sArgs.mem sArgs.os coerced ∧
            ∀ (rv : Val) (m' : Mem) (os' : OSState),
              ftfb.spec.post sArgs.mem sArgs.os coerced rv m' os' →
                K { regs := sArgs.regs, stack := sArgs.stack, mem := m', os := os' } [] []
        | none => False := by
    intro v hv
    refine fbRestArgs_vc h hs_r hbs hbs0 hlen32 hss (fun sl hsl => ?_)
    dsimp only
    have hv' : v = .null ∨ ∃ b o, v = .ptr b o := by
      rcases hv with h1 | ⟨_, h1⟩
      · exact Or.inl h1
      · exact Or.inr ⟨_, _, h1⟩
    rw [ftfb.paramTys_eq, ftfb.variadic_eq, fbTfb_coerce m v hv' stBid sl lastV]
    dsimp only
    rw [ftfb.pre_eq]
    obtain ⟨hpre, hpost⟩ := hk v sl (by
      rcases hv with h1 | ⟨h0, h1⟩
      · exact Or.inl h1
      · refine Or.inr ⟨h0, ?_⟩; rw [h1]
        obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
        rw [Int.toNat_natCast]
        first | rfl | simp [Int64.ofInt, Int64.ofNat, BitVec.ofInt_natCast]) hsl
    refine ⟨hpre, fun rv m1 os1 hp => ?_⟩
    rw [ftfb.post_eq] at hp
    have hrv : rv = .void := hp.1.1.1
    subst hrv
    exact hpost m1 os1 hp
  obtain ⟨hss32, _⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hss
  have hbs32 : bs < 2 ^ 32 := by omega
  by_cases hge : 0 ≤ bs
  · rw [cmpOrd_ge_true hge]
    unfold vcBranch vcTruthy; simp only [↓reduceIte]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    rw [vcExprR_cast_mk, vcExprR_addrOf_mk, vcExprL_index_mk]
    refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hwin ?_
    rw [vcExprR_cast_mk]
    refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hbs_rf ?_
    refine vcCast_of_pure (rv := .int .u32 (BitVec.ofInt IntKind.u32.bits bs))
      (by show some (Sem.ofIntCast .u32 (valIntNum .i64 (BitVec.ofInt 64 bs))) = _; rw [i64_val_fb hbs1 hbs2]; rfl) ?_
    dsimp only [FieldDesc.ty, CTy.decay, CTy.unqual, Sem.valAsInt?]
    have hidx : (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits bs).toInt
        else ((BitVec.ofInt IntKind.u32.bits bs).toNat : Int)) = bs := by
      show ((BitVec.ofInt 32 bs).toNat : Int) = bs
      rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), Int.emod_eq_of_lt hge (by omega)]
    have hidx4 : (if IntKind.u32.signed = true then (BitVec.ofInt IntKind.u32.bits bs).toInt
        else Int.ofNat (BitVec.ofInt IntKind.u32.bits bs).toNat) = bs := hidx
    first | rw [hidx] | rw [hidx4]
    obtain ⟨wblk, hwb1, hwb2⟩ := hwb
    have hw2 := hwb2 hge
    rw [show (Val.ptr winBid 0) = Val.ptr winBid (Int64.ofNat 0) from rfl,
      hb_evalPtrAdd_u8 hwb1 rfl (Nat.zero_le _) (by omega) (by omega)]
    dsimp only
    refine vcCast_of_pure rfl ?_
    exact hrest _ (Or.inr ⟨hge, by congr 2; simp⟩)
  · rw [cmpOrd_ge_false hge]
    unfold vcBranch vcTruthy; simp only
    refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
    rw [vcExprR_cast_mk, vcExprR_lit_mk]
    refine vcCast_of_pure (rv := .null) rfl ?_
    exact hrest .null (Or.inl rfl)

theorem dbS2_fbFlushPendingCall_vcL {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid sb : BlockId} {soff : Int64}
    {K : SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hreg : r.lookup "flush_pending" = none)
    (hstrm : readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff))
    (hk : FlushPendingPreLazy prog gEnv m0 os0 m os [.ptr sb soff] ∧
      ∀ rv m1 os1, FlushPendingPostLazy prog gEnv m0 os0 m os [.ptr sb soff] rv m1 os1 →
        K { regs := r, stack := [], mem := m1, os := os1 } [] []) :
    vcExprDiscard prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv
      { regs := r, stack := [], mem := m, os := os } [] []
      ((CExpr.var "flush_pending").call [(CExpr.var "s").arrow "strm"]) K := by
  have hok := internalStateLayoutOK_of_init h
  have hsym : ffp.spec.sym = "flush_pending" := ffp.sym_eq
  have hctr : (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts "flush_pending" =
      some ffp.spec.toCallContract := by
    dsimp only [deflateBlocksSpecEnv]
    rw [SpecEnv.toContracts_apply, ← hsym, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hreg rfl (by decide) (by decide) h.prog_fnProtos_flush_pending ?_
  dsimp only [CTy.unqual]; rw [hctr]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym, ffp.retTy_eq.symm, by rw [ffp.paramTys_eq], ffp.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hstrm ?_
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append]
  have hco : ∀ ty, Sem.coerceCallArgs m ffp.spec.paramTys ffp.spec.variadic [(Val.ptr sb soff, ty)] =
      some [.ptr sb soff] := by
    intro ty; rw [ffp.paramTys_eq, ffp.variadic_eq]
    exact coerceCallArgs_singleton_scalar (by unfold ValScalarTyped; exact Or.inr ⟨_, _, rfl⟩)
  rw [hco]
  dsimp only
  rw [ffp.pre_eq]
  refine ⟨hk.1, fun rv m1 os1 hp => ?_⟩
  rw [ffp.post_eq] at hp
  exact hk.2 rv m1 os1 hp

theorem dbS2_fbOnlyList_vcL {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    {ffw : FillWindowSpec2 prog gEnv m0 os0 userExt} {ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt}
    {ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt} {flm : LongestMatchSpecB prog gEnv m0 os0 userExt} {K : ContPost}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid winBid : BlockId} {bs : Int} {ss : Nat} {lastV : Int}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hreg1 : r.lookup "_tr_flush_block" = none) (hreg2 : r.lookup "flush_pending" = none)
    (hbs : readIntField? prog.tags m (.ptr stBid 0) "internal_state" "block_start" = some bs)
    (hbs0 : bs ≤ ss) (hlen32 : (ss : Int) - bs < 2 ^ 32)
    (hwin : readField? prog.tags m (.ptr stBid 0) "internal_state" "window" = some (.ptr winBid 0))
    (hss : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some ss)
    (hwb : ∃ wblk, m.blocks winBid = some wblk ∧ (0 ≤ bs → bs ≤ (wblk.size : Int)))
    (hk : ∀ (bufPtr : Val) (storedLen : BitVec IntKind.u64.bits),
      (bufPtr = .null ∨ (0 ≤ bs ∧ bufPtr = .ptr winBid (Int64.ofInt bs))) →
      (storedLen.toNat : Int) = (ss : Int) - bs →
      TrFlushBlockPreLazy prog gEnv m0 os0 m os
        [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 (BitVec.ofInt 32 lastV)] ∧
      ∀ m1 os1, TrFlushBlockPostLazy prog gEnv m0 os0 m os
        [.ptr stBid 0, bufPtr, .int .u64 storedLen, .int .i32 (BitVec.ofInt 32 lastV)] .void m1 os1 →
        ∃ sblk1 sb soff, m1.blocks stBid = some sblk1 ∧ sblk1.perm = .rw ∧ 5968 ≤ sblk1.size ∧
          sblk1.baseAddr.toNat % 8 = 0 ∧
          readNatField? prog.tags m1 (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
          ∀ m2, BlkMut m1 m2 stBid (fun i => 152 ≤ i ∧ i < 152 + 8) →
            Sem.readVal prog.tags m2 stBid (Int64.ofNat 152) (.int .i64) =
              some (.int .i64 (BitVec.ofInt 64 ss)) →
            readField? prog.tags m2 (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
            FlushPendingPreLazy prog gEnv m0 os0 m2 os1 [.ptr sb soff] ∧
            ∀ rv m3 os3, FlushPendingPostLazy prog gEnv m0 os0 m2 os1 [.ptr sb soff] rv m3 os3 →
              K.normal { regs := r, stack := [], mem := m3, os := os3 }) :
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy K
      { regs := r, stack := [], mem := m, os := os } (fbOnlyList lastV) := by
  unfold fbOnlyList
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine dbS2_fbTfbCall_vcL h hs_r hreg1 hbs hbs0 hlen32 hwin hss hwb (fun bufPtr sl hb hsl => ?_)
  obtain ⟨hpre, hpost⟩ := hk bufPtr sl hb hsl
  refine ⟨hpre, fun m1 os1 hp => ?_⟩
  obtain ⟨sblk1, sb, soff, hsb1, hrw1, hsz1, hal1, hss1, hk2⟩ := hpost m1 os1 hp
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vc_assign_blockStart h hs_r hss1 hsb1 hrw1 hsz1 hal1 (fun m2 hbm hrd => ?_)
  dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  obtain ⟨hstrm2, hfpp, hpost2⟩ := hk2 m2 hbm hrd
  exact dbS2_fbFlushPendingCall_vcL h hs_r hreg2 hstrm2 ⟨hfpp, fun rv m3 os3 hp3 => hpost2 rv m3 os3 hp3⟩

end Zlib.Proof
