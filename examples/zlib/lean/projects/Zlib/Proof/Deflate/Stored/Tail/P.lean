import Zlib.Proof.Deflate.Stored.Tail.O

/-!
# `deflate_stored` final block, sub-segment e2b: `flush_pending(s->strm);` (`Zlib.Proof.DeflateStoredTailP`)

The call statement is proved from the callee precondition at the state after `block_start += len`
(`DsTailFlushPreOk`); the block exit with the return facts is `DsTailEmitEndOk`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

theorem dsT13Fp_eq (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    dsT13Fp prog gEnv m0 os0 = dsS16 := rfl

/-- Facts needed by the `flush_pending` call after `block_start += len`. -/
def DsFlushReady (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (stBid : BlockId) (s : SymState) : Prop :=
  s.stack = [] ∧ s.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
  s.regs.lookup "flush_pending" = none ∧
  ∃ sb soff, readField? prog.tags s.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    FlushPendingPre2 prog gEnv m0 os0 s.mem s.os [.ptr sb soff]

/-- Obligation (e2b precondition): the `flush_pending` precondition after `block_start += len`. -/
def DsTailFlushPreOk (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (mb used : BitVec IntKind.u32.bits)
    (n : Nat),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailG2 prog gEnv m0 os0 s0 stBid flush n s → DsFlushReady prog gEnv m0 os0 stBid s

/-- State after `flush_pending(s->strm);`. -/
def DsTailG3 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (stBid : BlockId)
    (flush : BitVec IntKind.i32.bits) (n : Nat) (s : SymState) : Prop :=
  ∃ s2 : SymState, DsTailG2 prog gEnv m0 os0 s0 stBid flush n s2 ∧ s.regs = s2.regs ∧ s.stack = s2.stack ∧
    ∃ sb soff, readField? prog.tags s2.mem (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
      FlushPendingPre2 prog gEnv m0 os0 s2.mem s2.os [.ptr sb soff] ∧
      FrozenFlushPendingPost prog gEnv m0 os0 s2.mem s2.os [.ptr sb soff] .void s.mem s.os

/-- Obligation (e2c, a pure state implication): after `flush_pending` the block exit satisfies `DsTailE`
(`DsTailSt`, `DeflateRestSlack`, and `DsRetFacts` for `last ? finish_started : need_more`). -/
def DsTailEmitEndOk (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (s0 s : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (mb used : BitVec IntKind.u32.bits)
    (n : Nat),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    DsTailG3 prog gEnv m0 os0 s0 stBid flush n s → DsTailE prog gEnv m0 os0 s0 stBid flush (s.exitBlock n 0)

theorem dsTailEmit3VC_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hPre : DsTailFlushPreOk prog gEnv m0 os0) (hEnd : DsTailEmitEndOk prog gEnv m0 os0) :
    DsTailEmit3VC h userExt := by
  intro K s0 s stBid flush mb used n hr0 hs0 hent hg2 _
  obtain ⟨hstk, hsr, hreg, sb, soff, hstrm, hpre⟩ := hPre s0 s stBid flush mb used n hr0 hs0 hent hg2
  obtain ⟨r, stk, m, os⟩ := s
  simp only at hstk hsr hreg hstrm hpre
  subst hstk
  have hok := internalStateLayoutOK_of_init h
  let ffp := flushPendingSpec h userExt
  rw [vcStmtListGen_singleton_mk, dsT13Fp_eq]
  unfold dsS16
  rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base hreg rfl (by decide) (by decide) h.prog_fnProtos_flush_pending ?_
  dsimp only [CTy.unqual]; rw [dsSpecs_flushPending]; dsimp only [CallSpec.toCallContract]
  refine ⟨ffp.sym_eq, ffp.retTy_eq.symm, by rw [ffp.paramTys_eq], ffp.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_arrow_readField?_schema hok hsr (by decide) (by decide) rfl rfl rfl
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
  refine ⟨hpre, fun rv m1 os1 hp => ?_⟩
  rw [ffp.post_eq] at hp
  have hrv : rv = .void := hp.1.1
  subst hrv
  exact hEnd s0 _ stBid flush mb used n hr0 hs0 hent ⟨_, hg2, rfl, rfl, sb, soff, hstrm, hpre, hp⟩

end Zlib.Proof
