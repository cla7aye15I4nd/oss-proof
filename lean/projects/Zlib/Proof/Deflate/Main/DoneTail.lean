import Zlib.Proof.Deflate.Main.DoneCall
import Zlib.Proof.Deflate.Main.LeadThen
import Zlib.Proof.Deflate.Main.Init.TailVC

/-!
# `deflate()` — the `block_done` tail (`Zlib.Proof.DeflateMainDoneTail`)

`dm_done_tail_vc`: `flush_pending(strm); if (strm->avail_out == 0) { s->last_flush = -1; return Z_OK; }`
given `FlushPendingPre`; the return and fall-through continuations get the frozen `flush_pending` post (the
`flush_pending` call as in `dmLeadThen_of`, the `last_flush` store as in `dm_init_pend`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem dmDoneL_drop1 : dmDoneL.drop 1 =
    [.expr ((CExpr.var "flush_pending").call [CExpr.var "strm"]),
     .ifStmt (.binary .eq (.arrow (.var "strm") "avail_out") (.lit 0))
       (.block [.expr (.assign .eq (.arrow (.var "s") "last_flush") (.unary .neg (.lit 1))),
         .returnStmt (some (.lit 0))]) none] := by rfl

theorem dm_done_tail_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    {K : ContPost} {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int}
    {bs : BitVec IntKind.u32.bits} {m' : Mem} {os' : OSState}
    (hpre : FlushPendingPre prog gEnv m0 os0 m' os' [.ptr sb soff])
    (hsa : ∀ m4, FrozenFlushPendingPost prog gEnv m0 os0 m' os' [.ptr sb soff] .void m4 os' →
      StructAt prog.tags m4 st 0 internalStateSchema true FieldVals.empty)
    (hRet : ∀ m4, FrozenFlushPendingPost prog gEnv m0 os0 m' os' [.ptr sb soff] .void m4 os' →
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" = some 0 →
      ∀ m5, MemMutRange m4 m5 st 76 80 →
      readField? prog.tags m5 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
      K.onReturn (.int .i32 0) m5 os')
    (hFall : ∀ m4 a, FrozenFlushPendingPost prog gEnv m0 os0 m' os' [.ptr sb soff] .void m4 os' →
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" = some a → a ≠ 0 →
      K.normal { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m4, os := os' }) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m', os := os' }
      (dmDoneL.drop 1) := by
  let fp := flushPendingSpec h userExt
  rw [dmDoneL_drop1, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  simp only [dmRegsB, dmRegs3]
  vc_steps
  rw [h.base.gEnv_lookup_none "flush_pending" (by decide)]
  try rw [(show Sem.enumConst? prog.tags "flush_pending" = none by
    rw [h.prog_tags_eq]; exact enumConst_none_of_not_mem (by decide))]
  try rw [h.prog_fnProtos_flush_pending]
  try dsimp only
  try dsimp only [CTy.unqual]
  try change match (deflateMainSpecs h userExt B).toContracts "flush_pending" with
    | none => False | some spec => _
  rw [dm_ctr_fp h userExt B]; dsimp only [CallSpec.toCallContract]
  refine ⟨fp.sym_eq, fp.retTy_eq.symm, by rw [fp.paramTys_eq]; rfl, fp.variadic_eq.symm, ?_⟩
  vc_steps
  have hco : coerceCallArgs m' fp.spec.paramTys fp.spec.variadic
      [(.ptr sb soff, (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)] = some [.ptr sb soff] := by
    rw [fp.paramTys_eq, fp.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
  rw [hco]; dsimp only; rw [fp.pre_eq]
  refine ⟨hpre, ?_⟩
  intro rv m4 os4 hpo
  rw [fp.post_eq] at hpo
  have hpo0 := hpo
  obtain ⟨⟨hrv, hos4, _, sp2, sb2, soff2, dw2, _, _, _, aO2, _, _, _, _, hargs2, hpt2, _, _, _, _, _, _, _, _, hao2,
    _⟩, _⟩ := hpo
  subst hrv; subst os4
  injection hargs2 with e3 _; subst e3; injection hpt2 with e4 e5; subst e4 e5
  have hok_s := zStreamLayoutOK_of_init h
  have hok_d := internalStateLayoutOK_of_init h
  have hsa4 := hsa m4 hpo0
  obtain ⟨hlt2, _⟩ := readVal_u32_of_readNatField?_schema hok_s rfl (by deflate_schema_field_tac) rfl hao2
  have rAO4 : readField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" =
      some (.int .u32 (BitVec.ofNat 32 aO2)) := dm_rf_u32 hok_s rfl (by deflate_schema_field_tac) rfl hao2
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "avail_out") (b := sb)
    (off := soff) (pty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)
    (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := []) hok_s rfl
  · exact rAO4
  rw [vcExprR_lit_mk]
  refine dm_eq0 hlt2 ?_
  by_cases hz : aO2 = 0
  · subst hz
    simp only [↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      not_false_eq_true, true_implies]
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    vc_steps
    apply sh1_vcExprDiscard_assign_arrow hsa4
    focus reg_lookup_tac
    focus decide
    focus str_not_mem_tac
    focus rfl
    focus rfl
    focus deflate_schema_field_tac
    focus decide
    vc_steps
    have em1 : BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 1).toInt) = -1 := by decide
    rw [em1]
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    refine StructAt.vc_write_match_at (fd := ⟨"last_flush", 76, .int .i32, 4, 4⟩) (fld := "last_flush") hsa4
      (by deflate_schema_field_tac) rfl (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_of_pure (rv := .int .i32 (-1))
      (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
    refine ⟨⟨_, rfl⟩, fun m11 _ hs11 hmut11 => ?_⟩
    have hm11 : MemMutRange m4 m11 st 76 80 := by
      have h0 : (0 : Int64).toInt.toNat = 0 := by decide
      simpa only [h0, Nat.zero_add] using hmut11
    have hrd11 : readField? prog.tags m11 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) :=
      structAt_readField?_eq hs11 rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
    vc_steps
    first
      | exact hRet m4 hpo0 hao2 m11 hm11 hrd11
      | (simp only [SymState.exitBlock, freeStack_nil]; exact hRet m4 hpo0 hao2 m11 hm11 hrd11)
  · simp only [hz, ↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and,
      not_false_eq_true, true_implies]
    exact hFall m4 aO2 hpo0 hao2 hz


/-- Named hypothesis: the `block_done` branch with every statement's VC proved; left are semantic facts:
the callee preconditions (`TrAlignPre`, `TrStoredBlockPre`, `FlushPendingPre`), an out-relation `Out` after the
first `if` closed under the three paths, the return obligation (`avail_out == 0`, `last_flush = -1`) and the
fall-through (`DMTrlPre`). -/
def DMDBDoneParts3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (_h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → bs.toNat = 1 →
    ∃ Out : Mem → OSState → Prop,
      (flush.toInt = 1 → TrAlignPre prog gEnv m0 os0 m2 os1 [.ptr st 0] ∧
        ∀ m' os', FrozenTrAlignLocalPost prog gEnv m0 os0 m2 os1 [.ptr st 0] .void m' os' → Out m' os') ∧
      (flush.toInt ≠ 1 → flush.toInt ≠ 5 → TrStoredBlockPre prog gEnv m0 os0 m2 os1 (dmTsbArgs st)) ∧
      (∀ m' os', FrozenTrStoredBlockPost prog gEnv m0 os0 m2 os1 (dmTsbArgs st) .void m' os' →
        flush.toInt ≠ 1 → flush.toInt ≠ 5 →
        (flush.toInt = 3 → ∃ la, DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw ∧
          readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "lookahead" = some la) ∧
        (flush.toInt ≠ 3 → Out m' os') ∧
        (∀ m4, flush.toInt = 3 → DMCHOut prog.tags m' m4 os' dw → Out m4 os')) ∧
      (flush.toInt = 5 → Out m2 os1) ∧
      (∀ m' os', Out m' os' →
        FlushPendingPre prog gEnv m0 os0 m' os' [.ptr sb soff] ∧
        (∀ m4, FrozenFlushPendingPost prog gEnv m0 os0 m' os' [.ptr sb soff] .void m4 os' →
          StructAt prog.tags m4 st 0 internalStateSchema true FieldVals.empty) ∧
        (∀ m4, FrozenFlushPendingPost prog gEnv m0 os0 m' os' [.ptr sb soff] .void m4 os' →
          readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" = some 0 →
          ∀ m5, MemMutRange m4 m5 st 76 80 →
          readField? prog.tags m5 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) →
          (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn (.int .i32 0) m5 os') ∧
        (∀ m4 a, FrozenFlushPendingPost prog gEnv m0 os0 m' os' [.ptr sb soff] .void m4 os' →
          readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" = some a → a ≠ 0 →
          os' = os ∧ DMTrlPre prog gEnv m0 os0 m3 m4 os sb soff flush dw lf))

theorem dmDBDoneParts2_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hp : DMDBDoneParts3 h userExt B) :
    DMDBDoneParts2 h userExt B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 h1
  obtain ⟨Out, pTA, pTSpre, pTS, p5, pTail⟩ := hp m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 h1
  refine ⟨Out, pTA, pTSpre, pTS, p5, fun m' os' ho => ?_⟩
  obtain ⟨hpre, hsa, hret, hfall⟩ := pTail m' os' ho
  refine dm_done_tail_vc h userExt B hpre hsa hret (fun m4 a hpo ha hz => ?_)
  obtain ⟨rfl, htrl⟩ := hfall m4 a hpo ha hz
  first
    | exact ⟨m4, htrl, rfl⟩
    | exact ⟨m4, htrl, by simp [SymState.exitBlock, dmS, dmRegs3, dmRegsB]⟩

end Zlib.Proof
