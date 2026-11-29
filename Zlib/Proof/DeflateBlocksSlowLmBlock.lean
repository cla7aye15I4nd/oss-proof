import Zlib.Proof.DeflateBlocksSlowLm
import Zlib.Proof.DeflateBlocksFastLmCall
import Zlib.Proof.DeflateBlocksSlowFix

/-!
# `deflate_slow`: the `longest_match` block (`Zlib.Proof.DeflateBlocksSlowLmBlock`)

Proves P6's `dbP6_SlowLmBlockVCS` (the guard `hash_head != NIL && prev_length < max_lazy_match &&
strstart - hash_head <= MAX_DIST(s)`, the `longest_match` call through the `flm` contract, and the
`match_length <= 5 && (strategy == Z_FILTERED || (match_length == MIN_MATCH && strstart - match_start >
TOO_FAR))` adjustment) from three narrowed memory-level obligations:
* `dbQ5_SlowLmFacts`: field reads at the block's entry memory (frame transport from the pre-insert memory)
  and the post-block facts when the call is skipped;
* `dbQ5_SlowLmPreObl`: `LongestMatchPre2` at the call;
* `dbQ5_SlowLmPostObl`: the post-block facts `dbP6_SlowPostLm` from `FrozenLongestMatchPost` and the
  (possible) adjustment write.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

def dbQ5_adjCond : CExpr :=
  (CExpr.binary .le ((CExpr.var "s").arrow "match_length") (.lit 5)).logAnd
    ((CExpr.binary .eq ((CExpr.var "s").arrow "strategy") (.lit 1)).logOr
      ((CExpr.binary .eq ((CExpr.var "s").arrow "match_length") (.lit 3)).logAnd
        (CExpr.binary .gt (CExpr.binary .sub ((CExpr.var "s").arrow "strstart") ((CExpr.var "s").arrow "match_start"))
          (.lit 4096))).paren).paren

def dbQ5_adjSet : AnnStmt :=
  .block [.expr (.assign .eq ((CExpr.var "s").arrow "match_length") (.binary .sub (.lit 3) (.lit 1)))]

def dbQ5_callStmt : AnnStmt :=
  .expr (.assign .eq ((CExpr.var "s").arrow "match_length")
    ((CExpr.var "longest_match").call [CExpr.var "s", CExpr.var "hash_head"]))

def dbQ5_guardL : CExpr :=
  (CExpr.binary .ne (.var "hash_head") (.lit 0)).logAnd
    (CExpr.binary .lt ((CExpr.var "s").arrow "prev_length") ((CExpr.var "s").arrow "max_lazy_match"))

theorem dbQ5_shape5 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat) :
    slowBodyAt 5 prog gEnv m0 os0 insInv insMeas =
      .ifStmt (dbQ5_guardL.logAnd (fastEBR prog gEnv m0 os0 insInv insMeas))
        (.block [dbQ5_callStmt, .ifStmt dbQ5_adjCond dbQ5_adjSet none]) none := rfl

/-- Narrowed: field reads at the block entry memory `m5` and the skip-case post-block facts. -/
def dbQ5_SlowLmFacts (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv : Nat),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    ∃ (ws mlz : Nat) (stg : BitVec IntKind.i32.bits),
      readField? prog.tags m5 (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)) ∧
      readField? prog.tags m5 (.ptr stBid 0) "internal_state" "w_size" = some (.int .u32 (BitVec.ofNat 32 ws)) ∧
      readField? prog.tags m5 (.ptr stBid 0) "internal_state" "max_lazy_match" =
        some (.int .u32 (BitVec.ofNat 32 mlz)) ∧
      readField? prog.tags m5 (.ptr stBid 0) "internal_state" "prev_length" = some (.int .u32 (BitVec.ofNat 32 ml)) ∧
      readField? prog.tags m5 (.ptr stBid 0) "internal_state" "strategy" = some (.int .i32 stg) ∧
      ss < 2 ^ 32 ∧ ws < 2 ^ 32 ∧ hv < 2 ^ 32 ∧
      (∃ ma6, dbP6_SlowPostLm prog m5 m5 stBid look ss ml 2 ma6)

/-- Narrowed: `LongestMatchPre2` at the call (guard facts available). -/
def dbQ5_SlowLmPreObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv ws : Nat),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv → hv ≠ 0 →
    readField? prog.tags m5 (.ptr stBid 0) "internal_state" "w_size" = some (.int .u32 (BitVec.ofNat 32 ws)) →
    fastDistGuard ss hv ws →
    LongestMatchPre2 prog gEnv m0 os0 m5 os [.ptr stBid 0, .int .u32 (BitVec.ofNat 32 hv)]

/-- Narrowed: the post-block facts from the callee post and the possible adjustment write. -/
def dbQ5_SlowLmPostObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv : Nat),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    ∀ (v : BitVec 32) (m4 m5' m6 : Mem) (ml6 : Nat),
    FrozenLongestMatchPost prog gEnv m0 os0 m5 os [.ptr stBid 0, .int .u32 (BitVec.ofNat 32 hv)] (.int .u32 v) m4 os →
    BlkMut m4 m5' stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags m5' stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 v) →
    ((m6 = m5' ∧ ml6 = v.toNat) ∨
      (BlkMut m5' m6 stBid (fun i => 160 ≤ i ∧ i < 160 + 4) ∧
        Sem.readVal prog.tags m6 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 (BitVec.ofNat 32 2)) ∧
        ml6 = 2)) →
    ∃ ma6, dbP6_SlowPostLm prog m5 m6 stBid look ss ml ml6 ma6

/-- The call statement `s->match_length = longest_match(s, hash_head)` followed by one statement. -/
theorem dbQ5_lm_call_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {Kb : ContPost} {r : RegEnv} {m3 : Mem} {os : OSState} {stBid : BlockId} {cm : BitVec 32} {x : AnnStmt}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hhh : r.lookup "hash_head" = some (.int .u32 cm, ipTy))
    (hreg_lm : r.lookup "longest_match" = none)
    (hpre : LongestMatchPre2 prog gEnv m0 os0 m3 os [.ptr stBid 0, .int .u32 cm])
    (hk : ∀ (v : BitVec 32) (m4 : Mem),
      FrozenLongestMatchPost prog gEnv m0 os0 m3 os [.ptr stBid 0, .int .u32 cm] (.int .u32 v) m4 os →
      ∀ (m5 : Mem) (sblk : C99.Block), m4.blocks stBid = some sblk → sblk.perm = .rw → 5968 ≤ sblk.size →
        sblk.baseAddr.toNat % 8 = 0 →
        BlkMut m4 m5 stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
        Sem.readVal prog.tags m5 stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 v) →
        vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv
          huffRetTy Kb { regs := r, stack := [], mem := m5, os := os } [x]) :
    vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy Kb
      { regs := r, stack := [], mem := m3, os := os } [dbQ5_callStmt, x] := by
  unfold dbQ5_callStmt
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk,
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
  exact hk rr m4 hpo m5 sblk hsb hrw hsz hba hbm hrd1

/-- The adjustment condition evaluates (to some boolean) without UB. -/
theorem dbQ5_adjCond_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid : BlockId} {mlv ss msv : Nat} {stg : BitVec IntKind.i32.bits}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (r_ml : readField? prog.tags m (.ptr stBid 0) "internal_state" "match_length" =
      some (.int .u32 (BitVec.ofNat 32 mlv)))
    (r_stg : readField? prog.tags m (.ptr stBid 0) "internal_state" "strategy" = some (.int .i32 stg))
    (r_ss : readField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)))
    (r_ms : readField? prog.tags m (.ptr stBid 0) "internal_state" "match_start" =
      some (.int .u32 (BitVec.ofNat 32 msv)))
    (hk : ∀ b : Bool, K (.int .i32 (if b = true then 1 else 0)) (.int .i32)
      { regs := r, stack := [], mem := m, os := os } [] []) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := r, stack := [], mem := m, os := os } [] [] dbQ5_adjCond K := by
  have hok := internalStateLayoutOK_of_init h
  have k1 : K (.int .i32 1) (.int .i32) { regs := r, stack := [], mem := m, os := os } [] [] := hk true
  have k0 : K (.int .i32 0) (.int .i32) { regs := r, stack := [], mem := m, os := os } [] [] := hk false
  unfold dbQ5_adjCond
  rw [vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ml ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty, Sem.ofIntCast]
  rw [show IntKind.u32.usualArith IntKind.i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  refine vcBranch_ite_fb (fun _ => ?_) (fun _ => k0)
  rw [vcExprR_paren_mk, vcExprR_logOr_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_stg ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty, Sem.ofIntCast]
  rw [show IntKind.i32.usualArith IntKind.i32 = .i32 from rfl]
  refine ⟨trivial, ?_⟩
  refine vcBranch_ite_fb (fun _ => vcBranch_one_fb k1) (fun _ => ?_)
  rw [vcExprR_paren_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ml ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty, Sem.ofIntCast]
  rw [show IntKind.u32.usualArith IntKind.i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  refine vcBranch_ite_fb (fun _ => ?_) (fun _ => vcBranch_zero_fb (vcBranch_zero_fb k0))
  rw [vcExprR_binary_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ss ?_
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_ms ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty, Sem.ofIntCast]
  rw [show IntKind.u32.usualArith IntKind.u32 = .u32 from rfl]
  refine ⟨fun hc => absurd hc (by decide), ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.u32.usualArith IntKind.i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  refine vcBranch_ite_fb (fun _ => vcBranch_one_fb (vcBranch_one_fb k1))
    (fun _ => vcBranch_zero_fb (vcBranch_zero_fb k0))

/-- Narrowed: the reads the adjustment condition needs right after the call (strategy, strstart and the
new match_start at the post-call memory). -/
def dbB4_SlowLmMidReads (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (K : ContPost) (L : Nat) (s0 : SymState) (r r' : RegEnv) (m m3 m5 : Mem) (os : OSState) (n : Nat)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (look ss ml ms hv : Nat),
    dbP6_ArmsCtx prog gEnv m0 os0 K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv →
    ∀ (v : BitVec 32) (m4 m5' : Mem),
    FrozenLongestMatchPost prog gEnv m0 os0 m5 os [.ptr stBid 0, .int .u32 (BitVec.ofNat 32 hv)] (.int .u32 v) m4 os →
    BlkMut m4 m5' stBid (fun i => 160 ≤ i ∧ i < 160 + 4) →
    Sem.readVal prog.tags m5' stBid (Int64.ofNat 160) (.int .u32) = some (.int .u32 v) →
    ∃ (msv : Nat) (stg : BitVec IntKind.i32.bits),
      readField? prog.tags m5' (.ptr stBid 0) "internal_state" "strategy" = some (.int .i32 stg) ∧
      readField? prog.tags m5' (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)) ∧
      readField? prog.tags m5' (.ptr stBid 0) "internal_state" "match_start" =
        some (.int .u32 (BitVec.ofNat 32 msv))

/-- The full guard `hash_head != NIL && prev_length < max_lazy_match && strstart - hash_head <= MAX_DIST(s)`. -/
theorem dbB4_guard_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {r : RegEnv} {m : Mem} {os : OSState} {stBid : BlockId} {ss ws hv pl mlz : Nat}
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy))
    (hhh : r.lookup "hash_head" = some (.int .u32 (BitVec.ofNat 32 hv), ipTy))
    (r_ss : readField? prog.tags m (.ptr stBid 0) "internal_state" "strstart" = some (.int .u32 (BitVec.ofNat 32 ss)))
    (r_ws : readField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some (.int .u32 (BitVec.ofNat 32 ws)))
    (r_pl : readField? prog.tags m (.ptr stBid 0) "internal_state" "prev_length" =
      some (.int .u32 (BitVec.ofNat 32 pl)))
    (r_mlz : readField? prog.tags m (.ptr stBid 0) "internal_state" "max_lazy_match" =
      some (.int .u32 (BitVec.ofNat 32 mlz)))
    (hss : ss < 2 ^ 32) (hws : ws < 2 ^ 32) (hhv : hv < 2 ^ 32)
    (hk : ∀ b : Bool, (b = true → hv ≠ 0 ∧ fastDistGuard ss hv ws) →
      K (.int .i32 (if b = true then 1 else 0)) (.int .i32) { regs := r, stack := [], mem := m, os := os } [] []) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := r, stack := [], mem := m, os := os } [] []
      (dbQ5_guardL.logAnd (fastEBR prog gEnv m0 os0 insInv insMeas)) K := by
  have hok := internalStateLayoutOK_of_init h
  have k0 : K (.int .i32 0) (.int .i32) { regs := r, stack := [], mem := m, os := os } [] [] :=
    hk false (fun hc => absurd hc (by decide))
  unfold dbQ5_guardL
  rw [vcExprR_logAnd_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcR_var hhh rfl Val.noConfusion ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, ipTy]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  refine vcBranch_ite_fb (fun hne => ?_) (fun _ => vcBranch_zero_fb k0)
  have hv0 : hv ≠ 0 := by
    rintro rfl
    revert hne
    first | decide | simp [Sem.cmpOrd]
  rw [vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_pl ?_
  refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) r_mlz ?_
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, FieldDesc.ty]
  rw [show IntKind.u32.usualArith IntKind.u32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  refine vcBranch_ite_fb (fun _ => vcBranch_one_fb ?_) (fun _ => vcBranch_zero_fb k0)
  refine fast_guard_vc h hs_r hhh r_ss r_ws hss hws hhv insInv insMeas (fun c hc => ?_)
  refine vcBranch_ite_fb (fun hct => ?_) (fun _ => k0)
  exact hk true (fun _ => ⟨hv0, hc.mp hct⟩)

/-- The whole `longest_match` block (`slowBodyAt 5`) from the narrowed memory-level obligations. -/
theorem dbQ5_slowLmBlock_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    {insInv : SymState → Nat → SymState → Prop} {insMeas : SymState → Nat}
    (hF : dbQ5_SlowLmFacts prog gEnv m0 os0) (hP : dbQ5_SlowLmPreObl prog gEnv m0 os0)
    (hQ : dbQ5_SlowLmPostObl prog gEnv m0 os0) (hR : dbB4_SlowLmMidReads prog gEnv m0 os0) :
    dbP6_SlowLmBlockVCS prog gEnv m0 os0 userExt ffw ftfb ffp flm insInv insMeas := by
  intro K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hctx hpost
  have hok := internalStateLayoutOK_of_init h
  obtain ⟨ws, mlz, stg, r_ss, r_ws, r_mlz, r_pl, r_stg, hss, hws, hhv, ma6, hskip⟩ :=
    hF K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hctx
  have hctx' := hctx
  obtain ⟨hl1, _, hr0, _, _, hmid, _, _, _, _, _, _, hhh, hr', _⟩ := hctx'
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hmid.2.2.1 "s" (by decide)).trans hl1
  have hs_r' : r'.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hr' "s" (by decide)).trans hs_r
  have hlm : r'.lookup "longest_match" = none :=
    (hr' _ (by decide)).trans ((hmid.2.2.1 _ (by decide)).trans (by rw [hr0]; rfl))
  rw [vcStmtListGen_cons_mk, dbQ5_shape5, vcStmtGen_ifStmt_none_mk]
  refine dbB4_guard_vc h hs_r' hhh r_ss r_ws r_pl r_mlz hss hws hhv (fun b hb => ?_)
  refine vcBranch_ite_fb (fun hbt => ?_) (fun _ => ?_)
  · obtain ⟨hv0, hg⟩ := hb hbt
    rw [vcStmtGen_block_cons_mk]
    refine dbQ5_lm_call_vc h ffw ftfb ffp flm hs_r' hhh hlm
      (hP K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv ws hctx hv0 r_ws hg)
      (fun v m4 hpo m5' sblk hsb hrw hsz hba hbm hrd => ?_)
    obtain ⟨msv, stg', r_stg', r_ss', r_ms'⟩ :=
      hR K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hctx v m4 m5' hpo hbm hrd
    have hmlN := readNatField?_of_readVal_u32_bl hok (fld := "match_length")
      (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl rfl
      (show Sem.readVal prog.tags m5' stBid (Int64.ofNat 160) (.int .u32) =
          some (.int .u32 (BitVec.ofNat 32 v.toNat)) by rw [hrd, BitVec.ofNat_toNat, BitVec.setWidth_eq]) v.isLt
    obtain ⟨_, r_ml'⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hmlN
    obtain ⟨s1, hs1, hmeta, _⟩ := hbm.blkRel sblk hsb
    rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
    refine dbQ5_adjCond_vc h hs_r' r_ml' r_stg' r_ss' r_ms' (fun b2 => ?_)
    refine vcBranch_ite_fb (fun _ => ?_) (fun _ => ?_)
    · unfold dbQ5_adjSet
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
      refine vc_stField_assign_gen (fld := "match_length") (tn := "uInt") (off := 160) (w := BitVec.ofNat 32 2)
        (v := .int .i32 (BitVec.ofInt IntKind.i32.bits 2)) hs_r'
        (fl_state_bl h (fd := ⟨"match_length", 160, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
        hs1 (hmeta.2.2.1.trans hrw) (by rw [hmeta.1]; exact hsz) (by rw [hmeta.2.2.2.2]; exact hba)
        (by first | rfl | decide)
        (fun Kr hKr => by
          rw [vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
          dsimp only [Sem.ofIntCast]
          exact vcBin_i32_arith (a := 3) (b := 1) (res := 2) (Or.inr (Or.inl ⟨rfl, by decide⟩)) rfl rfl rfl
            (by decide) (by decide) (by decide) (by decide) (by decide) (hKr _))
        (fun m6 hbm6 hrd6 => ?_)
      obtain ⟨ma6', hpl⟩ := hQ K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hctx v m4 m5' m6 2 hpo hbm hrd
        (Or.inr ⟨hbm6, hrd6, rfl⟩)
      try dsimp only
      rw [SymState.exitBlock_self_bl _ rfl (show List.length ([] : Env) = 0 from rfl)]
      try dsimp only
      rw [SymState.exitBlock_self_bl _ rfl (show List.length ([] : Env) = 0 from rfl)]
      exact hpost m6 2 ma6' hpl
    · obtain ⟨ma6', hpl⟩ := hQ K L s0 r r' m m3 m5 os n stBid flush look ss ml ms hv hctx v m4 m5' m5' v.toNat
        hpo hbm hrd (Or.inl ⟨rfl, rfl⟩)
      try dsimp only
      rw [SymState.exitBlock_self_bl _ rfl (show List.length ([] : Env) = 0 from rfl)]
      exact hpost m5' v.toNat ma6' hpl
  · exact hpost m5 2 ma6 hskip

/-- `deflate_slow` with the `longest_match` block reduced to memory-level obligations and the
full-buffer pending literal discharged (P5). -/
noncomputable def dbB4_deflateSlowSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (hHdrSmall : Zlib.Proof.TreesFlushBlock.HdrSmallObl)
    (insInv : SymState → Nat → SymState → Prop) (insMeas : SymState → Nat)
    (hH : SlowEntryHeadObl prog gEnv m0 os0) (hfw : FillWindowM11 prog gEnv m0 os0)
    (hF : dbQ5_SlowLmFacts prog gEnv m0 os0) (hP : dbQ5_SlowLmPreObl prog gEnv m0 os0)
    (hQ : dbQ5_SlowLmPostObl prog gEnv m0 os0) (hR : dbB4_SlowLmMidReads prog gEnv m0 os0)
    (hPrev : dbP6_SlowPrevArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hMa : dbP6_SlowMaArmVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt)
      insInv insMeas)
    (hShort : dbP6_SlowElseShortVCS prog gEnv m0 os0 userExt (fillWindowSpec2_closed h userExt)
      (trFlushBlockSpecF_closed h userExt hHdrSmall) (flushPendingSpec h userExt) (longestMatchSpec2 h userExt))
    (hM : SlowElseMemObl prog gEnv m0 os0)
    (hB : SlowBreakBflush prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_slow
      (DeflateSlowPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  dbP6_deflateSlowSpec_closedS8 h userExt hHdrSmall insInv insMeas hH hfw
    (dbQ5_slowLmBlock_of h userExt _ _ _ _ hF hP hQ hR) hPrev hMa hShort hM hB
    (dbP5_slowPendingFull_of h userExt _ _ _ _ hB)

end Zlib.Proof
