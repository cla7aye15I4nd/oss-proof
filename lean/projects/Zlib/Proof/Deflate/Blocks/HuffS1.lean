import Zlib.Proof.Deflate.Blocks.HuffVC

/-!
# `deflate_huff` prologue `if (s->lookahead == 0) { fill_window(s); ... }` (`Zlib.Proof.DeflateBlocksHuffS1`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate
open Zlib.Proof.TreesCore (cmpOrd_eq_true cmpOrd_eq_false)

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

theorem readField?_u32_of_readNatField?_bl {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema)
    (hty : schema.ty = .structTy stTag)
    (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u32)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 32 ∧
      readField? tags m (.ptr b off) stTag fld = some (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) := by
  obtain ⟨hlt, hrv⟩ := readVal_u32_of_readNatField?_schema hok hty hf hfty hrn
  refine ⟨hlt, ?_⟩
  have hfl := hok.fieldLayoutSome fd (StructSchema.field?_mem hf).1
  rw [(StructSchema.field?_mem hf).2] at hfl
  unfold readField?
  rw [← hty, hfl]
  simpa [bind, Option.bind] using hrv

theorem u32_rt_bl (n : Nat) (hn : n < 2 ^ 32) :
    valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits n))) = n := by
  show ((BitVec.ofInt 32 ((BitVec.ofNat 32 n).toNat : Int)).toNat : Int) = n
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have : n < 4294967296 := hn
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt this]

theorem i32_rt_bl (x : BitVec IntKind.i32.bits) :
    valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 x)) = valIntNum .i32 x := by
  simp [valIntNum, IntKind.signed]
  exact BitVec.toInt_bmod_cancel x

theorem i32_zero_bl :
    valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0))) = 0 := by
  decide

theorem u32_zero_bl :
    valIntNum .u32 (BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0))) = 0 := by
  decide

/-- `FillWindowPre` from the corrected block precondition and `lookahead < 262`. -/
theorem fillWindowPre_of_pre2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {look : Nat}
    (hp : DeflateFastPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush])
    (hlk : readNatField? prog.tags m (.ptr stBid 0) "internal_state" "lookahead" = some look)
    (hlt : look < 262) :
    FillWindowPre prog gEnv m0 os0 m os [.ptr stBid 0] := by
  rcases hp with ⟨⟨⟨hlib, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrmp, _, _,
      htc, hinv, _, hti, _, _, _, _, hsb, _, _, _, r_ni, r_ai, _, _, _, _, _, hin_or⟩, _⟩, _⟩
  subst hsp hstrmp
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  exact ⟨hlib, .ptr dw.stBid 0, .ptr sb soff, sb, soff, dw, nI, aI, look, rfl, rfl, rfl, htc,
    hinv.toWindowInv, hti, hsb, hlk, hlt, r_ni, r_ai,
    hin_or.imp id (fun ⟨h1, h2, _⟩ => ⟨h1, fun b hb hc => h2 b hb (hc.elim Or.inr Or.inl)⟩)⟩

theorem blockLoopMeas_eq {tags : TypeEnv} {s : SymState} {b : BlockId} {ty : CTy} {sb : BlockId}
    {soff : Int64} {l a : Nat}
    (hs : s.regs.lookup "s" = some (.ptr b 0, ty))
    (hl : readNatField? tags s.mem (.ptr b 0) "internal_state" "lookahead" = some l)
    (hst : readField? tags s.mem (.ptr b 0) "internal_state" "strm" = some (.ptr sb soff))
    (ha : readNatField? tags s.mem (.ptr sb soff) "z_stream_s" "avail_in" = some a) :
    blockLoopMeas tags s = l + a := by
  unfold blockLoopMeas; rw [hs]; dsimp only; rw [hl, hst]; dsimp only; rw [ha]; rfl

def huffS1Inner (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match huffS1 prog gEnv m0 os0 with
  | .ifStmt _ (.block [_, i]) _ => i
  | _ => .nop

def huffS1Then (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match huffS1 prog gEnv m0 os0 with
  | .ifStmt _ t _ => t
  | _ => .nop

theorem huffS1_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    huffS1 prog gEnv m0 os0 =
      .ifStmt (.binary .eq ((CExpr.var "s").arrow "lookahead") (.lit 0)) (huffS1Then prog gEnv m0 os0) none :=
  rfl

theorem huffS1VC_holds {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (ffw : FillWindowSpec2 prog gEnv m0 os0 userExt) (ftfb : TrFlushBlockSpecF prog gEnv m0 os0 userExt)
    (ffp : FlushPendingSpec2 prog gEnv m0 os0 userExt) (flm : LongestMatchSpecB prog gEnv m0 os0 userExt) :
    HuffS1VC prog gEnv m0 os0 userExt ffw ftfb ffp flm := by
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
  rw [huffS1_shape, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_readField?_schema hok_d hs_r (by decide) (by decide) rfl rfl rfl
    (by deflate_schema_field_tac) (by decide) hlk_rf ?_
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast, FieldDesc.ty]
  rw [show IntKind.u32.usualArith .i32 = .u32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [u32_rt_bl look hlk32, u32_zero_bl]
  by_cases hz : look = 0
  · rw [cmpOrd_eq_true (by omega)]
    unfold vcBranch vcTruthy; simp only [↓reduceIte]
    refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
    have hthen : huffS1Then prog gEnv m0 os0 =
        .block [.expr ((CExpr.var "fill_window").call [CExpr.var "s"]), huffS1Inner prog gEnv m0 os0] := rfl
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
    have elk : lkf = 0 := by have := Option.some.inj (r_lkf.symm.trans hlk); omega
    subst el5 ea5 elk
    have hmeas0 : blockLoopMeas prog.tags { regs := r, stack := stk, mem := m, os := os } = aIf :=
      (blockLoopMeas_eq hs_r hlk hstrm_m r_aif).trans (by omega)
    have hmeas1 : blockLoopMeas prog.tags { regs := r, stack := stk, mem := m1, os := os } = n := by
      rw [blockLoopMeas_eq (s := { regs := r, stack := stk, mem := m1, os := os }) hs_r r_lkf' hstrm_m1 r_aif', hk, hmeas0]; omega
    obtain ⟨hlk1_32, hlk1_rf⟩ :=
      readField?_u32_of_readNatField?_bl hok_d rfl (by deflate_schema_field_tac) rfl r_lkf'
    have hinner : huffS1Inner prog gEnv m0 os0 =
        .ifStmt (.binary .eq ((CExpr.var "s").arrow "lookahead") (.lit 0))
          (.block [.ifStmt (.binary .eq (CExpr.var "flush") (.lit 0)) (.returnStmt (some (CExpr.var "need_more")))
            none, .breakStmt]) none := rfl
    rw [hinner, vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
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
      unfold vcBranch vcTruthy; simp only [↓reduceIte]
      refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
      rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk,
        vcExprR_var_mk, hf_r, vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      rw [vcExprR_lit_mk]
      unfold vcBinary vcIntBinOp
      dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
      rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
      refine ⟨trivial, ?_⟩
      rw [i32_rt_bl, i32_zero_bl]
      have hstk0 : stk = [] := hstk.trans hs0
      by_cases hf0 : valIntNum .i32 flush = 0
      · rw [cmpOrd_eq_true hf0]
        unfold vcBranch vcTruthy; simp only [↓reduceIte]
        refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
        have hreg_nm : r.lookup "need_more" = none := by
          have := hregs "need_more" (by decide); simp only at this; rw [this, hr0]; rfl
        rw [vcStmtGen_returnStmt_some_mk]
        refine vcExprR_var_enum h.base hreg_nm (by rw [hstk0]; rfl) (by decide) enumConst_need_more ?_
        simp only [show huffRetTy.isVoid = false from rfl, Bool.false_eq_true, ↓reduceIte]
        refine vcCast_of_pure (rv := .int .u32 0) ?_ ?_
        · simp [huffRetTy, vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]
        simp only [hstk0, SymState.exitFn_of_stack_nil]
        rw [hos0]
        exact hR _ _ _ (hcomp _ _ _ (hos0 ▸ block_fill_needMore_post hpre hpo hpre1 r_lkf' (by omega) hf0))
      · rw [cmpOrd_eq_false hf0]
        unfold vcBranch vcTruthy; simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
        rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
        show K.onBreak (SymState.exitBlock (SymState.exitBlock _ r.length stk.length) r.length stk.length)
        rw [SymState.exitBlock_self_bl _ rfl rfl, SymState.exitBlock_self_bl _ rfl rfl]
        exact hB _ rfl rfl ⟨hos, hstk, hregs, dw.stBid, flush, sbf, sofff, hl1, hl2, hos0 ▸ hpre1, hcomp1,
          by rw [r_lkf', hz1], hstrm_m1, by rw [r_aif', hprog.resolve_left (by omega)], hf0⟩
    · rw [cmpOrd_eq_false (by omega)]
      unfold vcBranch vcTruthy; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
      show K.normal (SymState.exitBlock _ r.length stk.length)
      rw [SymState.exitBlock_self_bl _ rfl rfl]
      exact hN _ rfl rfl ⟨hos, hstk, hregs, hbfx, dw.stBid, flush, hl1, hl2, hos0 ▸ hpre1, hcomp1,
        ⟨look5, r_lkf', by omega⟩, hmeas1⟩
  · rw [cmpOrd_eq_false (by omega)]
    unfold vcBranch vcTruthy; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    exact hN _ rfl rfl ⟨hos, hstk, hregs, hbfx, dw.stBid, flush, hl1, hl2, hpre, hcomp, ⟨look, hlk, by omega⟩, hk.symm⟩

end Zlib.Proof
