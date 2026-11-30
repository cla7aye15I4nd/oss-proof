import Zlib.Proof.Deflate.Blocks.LazyEnv
import Zlib.Proof.Deflate.Blocks.HuffClosed

/-!
# `deflate_huff` tail: `insert = 0; if (flush == Z_FINISH) { FLUSH_BLOCK(s, 1); return finish_done; }
if (s->sym_next) FLUSH_BLOCK(s, 0); return block_done;` (`Zlib.Proof.DeflateBlocksHuffTailVC`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore Zlib.Proof.TreesBuild

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

theorem huffTail_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    huffTail prog gEnv m0 os0 =
      [.expr (.assign .eq ((CExpr.var "s").arrow "insert") (.lit 0)),
       .ifStmt (.binary .eq (.var "flush") (.lit 4))
         (.block [flushBlockAnn 1, .returnStmt (some (.var "finish_done"))]) none,
       .ifStmt ((CExpr.var "s").arrow "sym_next") (flushBlockAnn 0) none,
       .returnStmt (some (.var "block_done"))] := rfl

/-- Narrowed semantic obligation of the tail: after `insert = 0`, the `FLUSH_BLOCK` obligations for
both sites (for any continuation accepting the corresponding block post), and the `block_done` post
when `sym_next == 0`. -/
def HuffTailGlue (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 : SymState) (r : RegEnv) (m : Mem) (os : OSState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits),
    s0.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) →
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) →
    s0.regs = huffRegs0 stBid flush → s0.stack = [] →
    HuffBreakState prog gEnv m0 os0 s0 { regs := r, stack := [], mem := m, os := os } →
    ∃ sblk, m.blocks stBid = some sblk ∧ sblk.perm = .rw ∧ 5968 ≤ sblk.size ∧ sblk.baseAddr.toNat % 8 = 0 ∧
    ∀ m', BlkMut m m' stBid (fun i => 5932 ≤ i ∧ i < 5932 + 4) →
      Sem.readVal prog.tags m' stBid (Int64.ofNat 5932) (.int .u32) = some (.int .u32 0) →
      (valIntNum .i32 flush = 4 → ∀ K' : ContPost,
        (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
          (.int .u32 3) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
        (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
          rv m3 os3 → K'.onReturn rv m3 os3) →
        FlushBlockObl prog gEnv m0 os0 K' r m' os stBid 1) ∧
      (valIntNum .i32 flush ≠ 4 → ∃ sn, readNatField? prog.tags m' (.ptr stBid 0) "internal_state" "sym_next" = some sn ∧
        (sn ≠ 0 → ∀ K' : ContPost,
          (∀ m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
            (.int .u32 1) m3 os3 → K'.normal { regs := r, stack := [], mem := m3, os := os3 }) →
          (∀ rv m3 os3, dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
            rv m3 os3 → K'.onReturn rv m3 os3) →
          FlushBlockObl prog gEnv m0 os0 K' r m' os stBid 0) ∧
        (sn = 0 → dbA1_FrozenBlockPostO prog gEnv m0 os0 s0.mem s0.os [.ptr stBid 0, .int .i32 flush]
          (.int .u32 1) m' os))

theorem huffTailVC_of_glue {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (hG : HuffTailGlue prog gEnv m0 os0) :
    HuffTailVC prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
  intro K s0 s2 stBid flush hl1 hl2 hr0 hs0 hbrk hR
  obtain ⟨r, stk, m, os⟩ := s2
  have hstk : stk = [] := hbrk.2.1.trans hs0
  subst hstk
  have hregs := hbrk.2.2.1
  have hs_r : r.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hf_r : r.lookup "flush" = some (.int .i32 flush, .int .i32) := (hregs "flush" (by decide)).trans hl2
  have hn_fd : r.lookup "finish_done" = none := by rw [hregs _ (by decide), hr0]; rfl
  have hn_bd : r.lookup "block_done" = none := by rw [hregs _ (by decide), hr0]; rfl
  obtain ⟨sblk, hsb, hrw, hsz, hal, hk⟩ := hG s0 r m os stBid flush hl1 hl2 hr0 hs0 hbrk
  rw [huffTail_shape, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vc_stField_assign0_u32 (fld := "insert") (off := 5932) hs_r
    (fl_state_fb h (fd := ⟨"insert", 5932, .typedef "uInt" (.int .u32), 4, 4⟩) rfl) (by decide) (by decide)
    hsb hrw hsz hal (fun m' hbm hrd => ?_)
  obtain ⟨hfin, hnfin⟩ := hk m' hbm hrd
  try dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk, hf_r, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [i32_rt_bl]
  by_cases hf4 : valIntNum .i32 flush = 4
  · rw [cmpOrd_eq_true (by rw [hf4]; decide)]
    refine vcBranch_one_fb ?_
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
    refine flushBlock_vc h (hfin hf4 _ (fun m3 os3 hp => ?_) (fun rv m3 os3 hp => hR rv m3 os3 hp))
    try dsimp only
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
    refine vcExprR_var_enum h.base hn_fd rfl (by decide)
      enumConst_finish_done ?_
    simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine vcCast_of_pure (rv := .int .u32 3) rfl ?_
    simp only [SymState.exitFn_of_stack_nil]
    exact hR _ _ _ hp
  · rw [cmpOrd_eq_false (by rw [show valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 4) = 4 from by decide]; exact hf4)]
    refine vcBranch_zero_fb ?_
    obtain ⟨sn, hsn, hsn1, hsn0⟩ := hnfin hf4
    have hok := internalStateLayoutOK_of_init h
    obtain ⟨hsn32, hsn_rf⟩ := readField?_u32_of_readNatField?_bl hok rfl (by deflate_schema_field_tac) rfl hsn
    try dsimp only
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    refine vcExprR_arrow_readField?_schema hok hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hsn_rf ?_
    by_cases hz : sn = 0
    · subst hz
      unfold vcBranch vcTruthy
      refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
      try dsimp only
      rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
      refine vcExprR_var_enum h.base hn_bd rfl (by decide)
        enumConst_block_done ?_
      simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
      refine vcCast_of_pure (rv := .int .u32 1) rfl ?_
      simp only [SymState.exitFn_of_stack_nil]
      exact hR _ _ _ (hsn0 rfl)
    · unfold vcBranch vcTruthy
      refine ⟨fun _ => ?_, fun hc => False.elim (hc ?_)⟩
      · refine flushBlock_vc h (hsn1 hz _ (fun m3 os3 hp => ?_) (fun rv m3 os3 hp => hR rv m3 os3 hp))
        try dsimp only
        rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
        refine vcExprR_var_enum h.base hn_bd rfl (by decide)
          enumConst_block_done ?_
        simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
        refine vcCast_of_pure (rv := .int .u32 1) rfl ?_
        simp only [SymState.exitFn_of_stack_nil]
        exact hR _ _ _ hp
      · intro hc0
        apply hz
        have := congrArg BitVec.toNat hc0
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsn32] at this
        omega

/-- `deflate_huff` as a `FrozenCallSpec` from `h`, `userExt`, the two unfinished callee specs and the
two narrowed `FLUSH_BLOCK` glue obligations. -/
noncomputable def deflateHuffSpec_closed3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (hG : HuffFlushGlue prog gEnv m0 os0) (hT : HuffTailGlue prog gEnv m0 os0) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_huff
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateHuffSpec_closed2 h userExt ffw ftfb hG
    (huffTailVC_of_glue h userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt) hT)

end Zlib.Proof
