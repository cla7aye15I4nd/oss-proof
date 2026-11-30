import Zlib.Proof.Deflate.Blocks.LazyEnv
import Zlib.Proof.Deflate.Blocks.Rle.Body

/-!
# `deflate_rle` prologue `if (s->lookahead <= MAX_MATCH) { fill_window(s); ... }`
(`Zlib.Proof.DeflateBlocksRleS1`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def rleS1Then (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) : AnnStmt :=
  match rleS1 prog gEnv m0 os0 scanInv scanMeas with
  | .ifStmt _ t _ => t
  | _ => .nop

theorem rleS1_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    rleS1 prog gEnv m0 os0 scanInv scanMeas =
      .ifStmt (.binary .le ((CExpr.var "s").arrow "lookahead") (.lit 258))
        (rleS1Then prog gEnv m0 os0 scanInv scanMeas) none := rfl

theorem u32_258_rl :
    valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 258))) = 258 := by
  decide

theorem rleS1VC_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat) :
    RleS1VC prog gEnv m0 os0 userExt ffw ftfb ffp flm scanInv scanMeas := by
  intro K s0 s1 n stBid flush hl1 hl2 hr0 hs0 hinv hN hB hR
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨hos, hstk, hregs, hbfx, stBid', flush', hl1', hl2', hpre, hcomp, hk⟩ := id hinv
  rw [hl1] at hl1'; rw [hl2] at hl2'
  simp only [Option.some.injEq, Prod.mk.injEq, Val.ptr.injEq, Val.int.injEq, heq_eq_eq, true_and,
    and_true] at hl1' hl2'
  obtain ⟨hl1'', -⟩ := hl1'
  subst stBid' flush'
  have hs_r : s1.regs.lookup "s" = some (.ptr stBid 0, huffSPtrTy) := (hregs "s" (by decide)).trans hl1
  have hf_r : s1.regs.lookup "flush" = some (.int .i32 flush, .int .i32) :=
    (hregs "flush" (by decide)).trans hl2
  -- the lookahead at the loop head
  have hpre' := hpre
  rcases hpre' with ⟨⟨⟨_, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      _, hinvS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  obtain ⟨look, hlk⟩ : ∃ look, readNatField? prog.tags s1.mem (.ptr dw.stBid 0) "internal_state" "lookahead" = some look := by
    rcases hinvS.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, lkS, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q7, _⟩
    exact ⟨lkS, q7⟩
  obtain ⟨hlk32, hlk_rf⟩ := readField?_u32_of_readNatField?_bl hok_d rfl (by deflate_schema_field_tac) rfl hlk
  obtain ⟨r, stk, m, os⟩ := s1
  rw [rleS1_shape, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok_d hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hlk_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl look hlk32, u32_258_rl]
  by_cases hz : look ≤ 258
  · rw [cmpOrd_le_true (by omega)]
    refine vcBranch_one_fb ?_
    have hthen : rleS1Then prog gEnv m0 os0 scanInv scanMeas =
        .block [.expr ((CExpr.var "fill_window").call [CExpr.var "s"]),
          .ifStmt (.logAnd (.binary .le ((CExpr.var "s").arrow "lookahead") (.lit 258))
              (.binary .eq (CExpr.var "flush") (.lit 0)))
            (.block [.returnStmt (some (CExpr.var "need_more"))]) none,
          .ifStmt (.binary .eq ((CExpr.var "s").arrow "lookahead") (.lit 0)) .breakStmt none] := rfl
    have hsym_fw : ffw.spec.sym = "fill_window" := ffw.sym_eq
    have hctr : (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts "fill_window" =
        some ffw.spec.toCallContract := by
      dsimp only [deflateBlocksSpecEnv]
      rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ffp.sym_eq]; decide),
        Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [ftfb.sym_eq]; decide), ← hsym_fw,
        Zlib.Proof.SpecEnv.insert_self]; rfl
    have hreg_fw : r.lookup "fill_window" = none := by
      have := hregs "fill_window" (by decide); simp only at this; rw [this, hr0]; rfl
    have hstk_fw : stk.lookup "fill_window" = none := by
      have : stk = s0.stack := hstk; rw [this, hs0]; rfl
    rw [hthen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk,
      vcExprR_call_mk]
    refine vcExprR_var_fnProto h.base hreg_fw hstk_fw (by decide) (by decide) h.prog_fnProtos_fill_window ?_
    dsimp only [CTy.unqual]; rw [hctr]; dsimp only [CallSpec.toCallContract]
    refine ⟨hsym_fw, ffw.retTy_eq.symm, by rw [ffw.paramTys_eq], ffw.variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk, hs_r, vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, CTy.decay]
    have hco : Sem.coerceCallArgs m ffw.spec.paramTys ffw.spec.variadic
        [(.ptr dw.stBid 0, huffSPtrTy.decay)] = some [.ptr dw.stBid 0] := by
      rw [ffw.paramTys_eq, ffw.variadic_eq]
      exact coerceCallArgs_singleton_scalar (Or.inr ⟨_, _, rfl⟩)
    rw [hco]; dsimp only; rw [ffw.pre_eq]
    refine ⟨fillWindowPre_of_pre2 hpre hlk (by omega), ?_⟩
    intro rv m1 os1 hpo
    rw [ffw.post_eq] at hpo
    have hrv : rv = .void := hpo.1.1.1
    have hos1 : os1 = os := hpo.1.1.2.1
    subst hrv; subst os1
    obtain ⟨hstep, hpre1⟩ := fill_step_and_pre2 hpre hpo
    have hos0 : os = s0.os := hos
    have hcomp1 := blockPostComposes_step hcomp (hos0 ▸ hpre) (hos0 ▸ hstep)
    have hpo' := hpo
    rcases hpo' with ⟨⟨⟨_, _, _, sPf, strmPf, sbf, sofff, dwf, nIf, nIf', aIf, aIf', lkf, lkf', hargsf, hspf,
      hstrmf, hwin, hwin', _, _, _, r_aif, _, r_aif', r_lkf, r_lkf', _, haI_sum, _, _, _, _, _, _, _, _,
      _, _⟩, _⟩, stB5, sb5, soff5, look5, aI5, hargs5, hstrm5, hlk5, hai5, hprog, _⟩
    subst hspf hstrmf
    have ef : dw.stBid = dwf.stBid := by
      have := (List.cons.inj hargsf).1; injection this
    have hstrm_m := hwin.1.2.2.2.2.2.2.2.1
    have hstrm_m1 := hwin'.1.2.2.2.2.2.2.2.1
    rw [← ef] at hstrm_m hstrm_m1 r_lkf r_lkf'
    have e5 : dw.stBid = stB5 := by
      have := (List.cons.inj hargs5).1; injection this
    subst stB5
    have es5 := hstrm5.symm.trans hstrm_m
    simp only [Option.some.injEq, Val.ptr.injEq] at es5
    obtain ⟨es51, es52⟩ := es5
    subst sb5 soff5
    have el5 : look5 = lkf' := Option.some.inj (hlk5.symm.trans r_lkf')
    have ea5 : aI5 = aIf' := Option.some.inj (hai5.symm.trans r_aif')
    have elk : lkf = look := Option.some.inj (r_lkf.symm.trans hlk)
    subst el5 ea5 elk
    have hmeas0 : blockLoopMeas prog.tags { regs := r, stack := stk, mem := m, os := os } = lkf + aIf :=
      blockLoopMeas_eq hs_r hlk hstrm_m r_aif
    have hmeas1 : blockLoopMeas prog.tags { regs := r, stack := stk, mem := m1, os := os } = n := by
      rw [blockLoopMeas_eq (s := { regs := r, stack := stk, mem := m1, os := os }) hs_r r_lkf' hstrm_m1 r_aif', hk, hmeas0]; omega
    obtain ⟨hlk1_32, hlk1_rf⟩ :=
      readField?_u32_of_readNatField?_bl hok_d rfl (by deflate_schema_field_tac) rfl r_lkf'
    have hstk0 : stk = [] := hstk.trans hs0
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
    refine vcExprR_arrow_readField?_schema hok_d hs_r (by decide) (by decide) rfl rfl rfl
      (by deflate_schema_field_tac) (by decide) hlk1_rf ?_
    rw [vcExprR_lit_mk]
    unfold vcBinary vcIntBinOp
    dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
    rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
    refine ⟨trivial, ?_⟩
    rw [u32_rt_bl _ hlk1_32, u32_258_rl]
    -- the `need_more` return
    have hret : flush.toInt = 0 → look5 ≤ 258 → ∀ K' : ContPost, K'.onReturn = K.onReturn →
        vcStmtGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
          K' { regs := r, stack := stk, mem := m1, os := os } (.block [.returnStmt (some (CExpr.var "need_more"))]) := by
      intro hf0 hle K' hK'
      have hreg_nm : r.lookup "need_more" = none := by
        have := hregs "need_more" (by decide); simp only at this; rw [this, hr0]; rfl
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
      refine vcExprR_var_enum h.base hreg_nm (by rw [hstk0]; rfl) (by decide) enumConst_need_more ?_
      simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
      refine vcCast_of_pure (rv := .int .u32 0) ?_ ?_
      · simp [huffRetTy, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
      simp only [hstk0, SymState.exitFn_of_stack_nil]
      rw [hos0, hK']
      exact hR _ _ _ (hcomp _ _ _ (hos0 ▸ block_fill_needMore_post hpre hpo hpre1 r_lkf' (by omega) hf0))
    -- the rest: `if (s->lookahead == 0) break;` and the fall-through
    have hrest : ¬ (flush.toInt = 0 ∧ look5 ≤ 258) →
        vcStmtListGen true prog zlibPointerConfig (deflateBlocksSpecEnv ffw ftfb ffp flm).toContracts gEnv huffRetTy
          { normal := fun s' => K.normal (s'.exitBlock r.length stk.length),
            onBreak := fun s' => K.onBreak (s'.exitBlock r.length stk.length),
            onContinue := fun s' => K.onContinue (s'.exitBlock r.length stk.length), onReturn := K.onReturn,
            onGoto := fun lbl s' => K.onGoto lbl (s'.exitBlock r.length stk.length) }
          { regs := r, stack := stk, mem := m1, os := os }
          [.ifStmt (.binary .eq ((CExpr.var "s").arrow "lookahead") (.lit 0)) .breakStmt none] := by
      intro hnot
      rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
      refine vcExprR_arrow_readField?_schema hok_d hs_r (by decide) (by decide) rfl rfl rfl
        (by deflate_schema_field_tac) (by decide) hlk1_rf ?_
      rw [vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
      rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
      refine ⟨trivial, ?_⟩
      rw [u32_rt_bl _ hlk1_32, u32_zero_bl]
      by_cases hz1 : look5 = 0
      · rw [cmpOrd_eq_true (by omega)]
        refine vcBranch_one_fb ?_
        rw [vcStmtGen_breakStmt_mk]
        show K.onBreak (SymState.exitBlock _ r.length stk.length)
        rw [SymState.exitBlock_self_bl _ rfl rfl]
        have hf0 : flush.toInt ≠ 0 := fun hf => hnot ⟨hf, by omega⟩
        exact hB _ rfl rfl ⟨hos, hstk, hregs, dw.stBid, flush, sbf, sofff, hl1, hl2, hos0 ▸ hpre1, hcomp1,
          by rw [r_lkf', hz1], hstrm_m1, by rw [r_aif', hprog.resolve_left (by omega)], hf0⟩
      · rw [cmpOrd_eq_false (by omega)]
        refine vcBranch_zero_fb ?_
        show K.normal (SymState.exitBlock _ r.length stk.length)
        rw [SymState.exitBlock_self_bl _ rfl rfl]
        exact hN _ rfl rfl ⟨hos, hstk, hregs, hbfx, dw.stBid, flush, hl1, hl2, hos0 ▸ hpre1, hcomp1,
          ⟨look5, r_lkf', by omega⟩, hmeas1⟩
    by_cases hle5 : look5 ≤ 258
    · rw [cmpOrd_le_true (by omega)]
      refine vcBranch_one_fb ?_
      rw [vcExprR_binary_mk, vcExprR_var_mk, hf_r, vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      rw [vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
      rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
      refine ⟨trivial, ?_⟩
      rw [i32_rt_bl, i32_zero_bl]
      by_cases hf0 : valIntNum .i32 flush = 0
      · rw [cmpOrd_eq_true hf0]
        exact vcBranch_one_fb (vcBranch_one_fb (hret hf0 hle5 _ rfl))
      · rw [cmpOrd_eq_false hf0]
        exact vcBranch_zero_fb (vcBranch_zero_fb (hrest (fun hc => hf0 hc.1)))
    · rw [cmpOrd_le_false (by omega)]
      exact vcBranch_zero_fb (vcBranch_zero_fb (hrest (fun hc => hle5 hc.2)))
  · rw [cmpOrd_le_false (by omega)]
    refine vcBranch_zero_fb ?_
    exact hN _ rfl rfl ⟨hos, hstk, hregs, hbfx, dw.stBid, flush, hl1, hl2, hpre, hcomp, ⟨look, hlk, by omega⟩, hk.symm⟩

/-- `deflate_rle` as a `FrozenCallSpec` from `h`, `userExt`, the two callee specs, the scan annotation
and the single narrowed obligation `RleRestVC` (scan, match/literal arms, in-loop `FLUSH_BLOCK`). -/
noncomputable def deflateRleSpec_closed4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (scanInv : SymState → Nat → SymState → Prop) (scanMeas : SymState → Nat)
    (h2 : RleRestVC prog gEnv m0 os0 userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflate_rle
      (DeflateFastPre2 prog gEnv m0 os0) (dbA1_FrozenBlockPostO prog gEnv m0 os0) :=
  deflateRleSpec_closed3 h userExt ffw ftfb scanInv scanMeas
    (rleS1VC_holds h userExt ffw ftfb (dbL_fp h userExt) (longestMatchSpec2 h userExt) scanInv scanMeas) h2

end Zlib.Proof
