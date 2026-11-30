import Zlib.Proof.Deflate.Blocks.Fast.Match

/-!
# `deflate_fast`: the `s->match_length = longest_match(s, hash_head)` call (`Zlib.Proof.DeflateBlocksFastLmCall`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

private theorem dbP1_fastEBT_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    fastEBT prog gEnv m0 os0 insInv insMeas =
      .block [.expr (.assign .eq ((CExpr.var "s").arrow "match_length")
        ((CExpr.var "longest_match").call [CExpr.var "s", CExpr.var "hash_head"]))] := rfl

/-- The call block: `s->match_length = longest_match(s, hash_head)`. -/
theorem dbP1_lm_call_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    {K : ContPost} {r : RegEnv} {m3 : Mem} {os : OSState} {stBid : BlockId} {cm : BitVec 32}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hhh : r.lookup "hash_head" = some (.int .u32 cm, ipTy))
    (hreg_lm : r.lookup "longest_match" = none)
    (hpre : LongestMatchPre2 prog gEnv m0 os0 m3 os [.ptr stBid 0, .int .u32 cm])
    (hk : ∀ (v : BitVec 32) (m4 : Mem),
      FrozenLongestMatchPost prog gEnv m0 os0 m3 os [.ptr stBid 0, .int .u32 cm] (.int .u32 v) m4 os →
      ∀ m5, BlkMut m4 m5 stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
        Sem.readVal prog.tags m5 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 v) →
        K.normal { regs := r, stack := [], mem := m5, os := os }) :
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy K
      { regs := r, stack := [], mem := m3, os := os } (fastEBT prog gEnv m0 os0 insInv insMeas) := by
  rw [dbP1_fastEBT_shape, vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk,
    vcExprDiscard_assign_arrow_mk, vcExprL_arrow_mk, vcExprR_var_mk, hs_r, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [huffSPtrTy, CTy.decay, CTy.unqual]
  rw [fl_state_bl h (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl]
  dsimp only
  rw [i64_ofInt_zero_add_bl]
  simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  rw [vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hreg_lm rfl (by decide) (by decide) h.prog_fnProtos_longest_match ?_
  dsimp only [CTy.unqual]; rw [deflateBlocks_lm_lookup]; dsimp only [CallSpec.toCallContract]
  refine ⟨flm.sym_eq, flm.retTy_eq.symm, by rw [flm.paramTys_eq], flm.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hs_r, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk, hhh, vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  have hco : Sem.coerceCallArgs m3 flm.spec.paramTys flm.spec.variadic
      [(Val.ptr stBid 0, huffSPtrTy.decay), (Val.int IntKind.u32 cm, ipTy.decay)] =
      some [.ptr stBid 0, .int .u32 cm] := by
    rw [flm.paramTys_eq, flm.variadic_eq]
    simp [Sem.coerceCallArgs, Sem.castVal, deflateTU_fn_longest_match, CTy.unqual, CTy.intKind?, CTy.isVoid,
      Sem.ofIntCast, BitVec.ofInt_natCast]
  rw [hco]; dsimp only; rw [flm.pre_eq]
  refine ⟨hpre, ?_⟩
  intro rv m4 os4 hpo
  rw [flm.post_eq] at hpo
  have hpo' := hpo
  obtain ⟨⟨hos4, _, sPtr, curMatch, strmPtr, dw, wsize, strstart, lookahead, prevLen, matchStart', rr, hargs, hsp,
    hret, _, hminv, _⟩, _⟩ := hpo'
  subst os4
  subst hret hsp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  obtain ⟨sblk, hsb, _, hrw, hsz, _⟩ := hminv.1.2.1
  have hba : sblk.baseAddr.toNat % 8 = 0 :=
    baseAddr_mod8_of_typedCell_internalState h hsb (DeflateStateInvCore.to_structAt_empty h hminv.1).toTypedCell
  unfold vcAssignPlaceFinish
  have hsz4 : sizeofTy prog.tags (.typedef "uInt" (.int .u32)) = 4 := by
    rw [← sizeofTy_unqual]; exact sizeofTy_int _ .u32
  rw [hsz4]
  refine ⟨⟨sblk, hsb⟩, (fun _ hp => by cases hp), ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_of_pure (rv := .int .u32 rr) (fa_pure_uInt rr) ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨m5, hwr, hbm, hrd1⟩ :=
    writeVal_int_blkMut (tags := prog.tags) (off := 160) (ty := .typedef "uInt" (.int .u32))
      (k := .u32) rr rfl rfl hsb hrw
      (by dsimp [IntKind.align, IntKind.bytes, IntKind.bits]; omega)
      (by decide)
      (by dsimp only [IntKind.bytes, IntKind.bits]; omega) (by omega)
  change Sem.writeVal m4 dw.stBid (Int64.ofNat 160) _ _ = some m5 at hwr; rw [hwr]
  show K.normal (SymState.exitBlock { regs := r, stack := [], mem := m5, os := os } r.length ([] : Env).length)
  rw [SymState.exitBlock_self_bl _ rfl rfl]
  exact hk rr m4 hpo m5 hbm hrd1

/-- The `longest_match` call arguments at the post-insert state. -/
abbrev dbP1_lmArgs (stBid : BlockId) (oldHv : BitVec 16) : List Val :=
  [.ptr stBid 0, .int .u32 (BitVec.ofNat 32 oldHv.toNat)]

/-- Narrowed: `LongestMatchPre2` at the post-insert memory `m3` (needs `DeflateMatchInv` at `m3`, i.e. the
hash-chain clauses with the freshly inserted `head[h] = strstart`, `prev[strstart & w_mask] = oldHv`, and
`PrevReachable … strstart oldHv`, `prev_length ≤ 258`, `strstart + 259 ≤ high_water`). -/
def dbP1_LmPreObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r : RegEnv) (m : Mem) (os : OSState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (look ss : Nat) (oldHv : BitVec 16) (m3 : Mem) (ws : Nat),
    FastInsCtx prog gEnv m0 os0 s0 n r m os stBid flush look ss oldHv m3 → oldHv ≠ 0 →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some ws →
    fastDistGuard ss oldHv.toNat ws →
    LongestMatchPre2 prog gEnv m0 os0 m3 os (dbP1_lmArgs stBid oldHv)

/-- Narrowed: from the post-call memory, the facts the match arm needs (`FastAfterLm`). -/
def dbP1_LmToArm (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (n : Nat) (r : RegEnv) (m : Mem) (os : OSState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (look ss : Nat) (oldHv : BitVec 16) (m3 : Mem) (ws : Nat)
    (v : BitVec 32) (m4 m5 : Mem),
    FastInsCtx prog gEnv m0 os0 s0 n r m os stBid flush look ss oldHv m3 → oldHv ≠ 0 →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some ws →
    fastDistGuard ss oldHv.toNat ws →
    FrozenLongestMatchPost prog gEnv m0 os0 m3 os (dbP1_lmArgs stBid oldHv) (.int .u32 v) m4 os →
    BlkMut m4 m5 stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 v) → 3 ≤ v.toNat →
    ∃ (pbufBid : BlockId) (mlz sn se litBuf oldL oldD ms : Nat),
      FastAfterLm prog gEnv m0 os0 s0 n (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy)
        m5 os stBid pbufBid v.toNat ss ms look mlz sn se litBuf oldL oldD

/-- Narrowed: the literal arm from the post-call memory (`match_length = v < 3`). -/
def dbP1_FastLitAfterLmVCS (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) : Prop :=
  ∀ (K : ContPost) (s0 : SymState) (n : Nat) (r : RegEnv) (m : Mem) (os : OSState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (look ss : Nat) (oldHv : BitVec 16) (m3 : Mem) (ws : Nat)
    (v : BitVec 32) (m4 m5 : Mem),
    FastInsCtx prog gEnv m0 os0 s0 n r m os stBid flush look ss oldHv m3 → oldHv ≠ 0 →
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some ws →
    fastDistGuard ss oldHv.toNat ws →
    FrozenLongestMatchPost prog gEnv m0 os0 m3 os (dbP1_lmArgs stBid oldHv) (.int .u32 v) m4 os →
    BlkMut m4 m5 stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags m5 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 v) → v.toNat < 3 →
    (∀ s2, s2.regs.length = r.length → s2.stack.length = 0 →
      HuffEmittedS fastScratch prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy K
      (SymState.mk (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy) [] m5 os)
      (.block [huffTallyBlock, .expr (.incDec .postDec (.arrow (.var "s") "lookahead")),
        .expr (.incDec .postInc (.arrow (.var "s") "strstart"))])

theorem dbP1_fastLmPath_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hP : dbP1_LmPreObl prog gEnv m0 os0) (hA : dbP1_LmToArm prog gEnv m0 os0)
    (hM : FastMatchArmVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas)
    (hL : dbP1_FastLitAfterLmVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm) :
    FastLmPathVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K s0 r m os n stBid flush look ss oldHv m3 ws hctx hnz hws hg hN
  have hok := internalStateLayoutOK_of_init h
  have hctx' := hctx
  obtain ⟨hl1, _, hr0, _, hmid, hhh0, _⟩ := hctx'
  obtain ⟨_, _, hregs, _⟩ := hmid
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hs_r' : (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup "s" =
      some (.ptr stBid 0, huffSPtrTy) := (RegEnv.lookup_set_ne r _ _ (by decide)).trans hs_r
  have hhh' : (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup "hash_head" =
      some (.int .u32 (BitVec.ofNat 32 oldHv.toNat), ipTy) := RegEnv.lookup_set_eq _ hhh0
  have hlm' : (RegEnv.set r "hash_head" (.int .u32 (BitVec.ofNat 32 oldHv.toNat)) ipTy).lookup "longest_match" =
      none := (RegEnv.lookup_set_ne r _ _ (by decide)).trans ((hregs _ (by decide)).trans (by rw [hr0]; rfl))
  rw [vcStmtListGen_cons_mk]
  refine dbP1_lm_call_vc h ffw ftfb ffp flm hs_r' hhh' hlm' (hP s0 n r m os stBid flush look ss oldHv m3 ws hctx hnz hws hg)
    (fun v m4 hpo m5 hbm hrd => ?_)
  dsimp only
  have hv32 : v.toNat < 2 ^ 32 := v.isLt
  have hmlN := readNatField?_of_readVal_u32_bl hok (fld := "match_length")
    (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl
    (show Sem.readVal prog.tags m5 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 v.toNat)) by
      rw [hrd, BitVec.ofNat_toNat, BitVec.setWidth_eq]) hv32
  obtain ⟨_, hml_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hmlN
  rw [vcStmtListGen_singleton_mk, fastEC_shape, vcStmtGen_ifStmt_some_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r' (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hml_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl v.toNat hv32]
  refine vcBranch_ite_fb (fun hc => ?_) (fun hc => ?_)
  · have h3 : 3 ≤ v.toNat := by unfold Sem.cmpOrd at hc; simp at hc; omega
    obtain ⟨pbufBid, mlz, sn, se, litBuf, oldL, oldD, ms, hAL⟩ :=
      hA s0 n r m os stBid flush look ss oldHv m3 ws v m4 m5 hctx hnz hws hg hpo hbm hrd h3
    exact hM K s0 n _ m5 os stBid pbufBid v.toNat ss ms look mlz sn se litBuf oldL oldD hAL
      (fun s2 h1 h2 he => hN s2 (by rw [h1]; simp) h2 he)
  · have h3 : v.toNat < 3 := by unfold Sem.cmpOrd at hc; simp at hc; omega
    exact hL K s0 n r m os stBid flush look ss oldHv m3 ws v m4 m5 hctx hnz hws hg hpo hbm hrd h3 hN

end Zlib.Proof
