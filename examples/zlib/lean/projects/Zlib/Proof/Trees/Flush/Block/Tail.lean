import Zlib.Proof.Trees.Flush.Block.Stages

/-!
# `_tr_flush_block` stage (vi): `init_block(s); if (last) bi_windup(s);` (`Zlib.Proof.TreesFlushBlockTail`)

`tfb_tail_vc` discharges the VC of the tail statements from the state reached after the arm
choice, given `InitBlockPre`, and reduces it to semantic obligations on the `init_block` and
`bi_windup` postconditions (`last = 0`: post after `init_block`; `last ≠ 0`: `BiWindupPre`
after `init_block` and post after `bi_windup`).
-/

namespace Zlib.Proof.TreesFlushBlock

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Trees Zlib.Proof Zlib.Proof.TreesCore
  Zlib.Proof.TreesBuild

theorem tfbInit_eq : tfbInit = .expr (.call (.var "init_block") [.var "s"]) := rfl

theorem tfbIf7_eq : tfbIf7 =
    .ifStmt (.var "last") (.block [.expr (.call (.var "bi_windup") [.var "s"])]) none := rfl

theorem tfb_ctr_bi_windup {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (trFlushBlockSpecEnv h userExt).toContracts "bi_windup" =
      some (biWindupSpec h userExt).spec.toCallContract := by
  rw [SpecEnv.toContracts_apply]; dsimp only [trFlushBlockSpecEnv]
  rw [← show (biWindupSpec h userExt).spec.sym = "bi_windup" from (biWindupSpec h userExt).sym_eq,
    Zlib.Proof.SpecEnv.insert_self]; rfl

theorem tfb_ctr_init_block {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    (trFlushBlockSpecEnv h userExt).toContracts "init_block" =
      some (initBlockSpec h userExt).spec.toCallContract := by
  rw [SpecEnv.toContracts_apply]; dsimp only [trFlushBlockSpecEnv]
  rw [Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [(biWindupSpec h userExt).sym_eq]; decide),
    ← show (initBlockSpec h userExt).spec.sym = "init_block" from (initBlockSpec h userExt).sym_eq,
    Zlib.Proof.SpecEnv.insert_self]; rfl

theorem tfbK_normal_of {post : Val → Mem → OSState → Prop} {r : RegEnv} {m : Mem} {os : OSState}
    (hp : post .void m os) :
    (tfbK post).normal { regs := r, stack := [], mem := m, os := os } := by
  simpa [tfbK, SymState.exitBlock, SymState.exitFn, freeStack_nil] using hp

theorem tfb_tail_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    {post : Val → Mem → OSState → Prop} {stBid : BlockId} {bufPtr : Val} {storedLen : BV64}
    {last : BV32} {v1 v2 v3 : Val} {ms : Mem} {os : OSState}
    (hinit : InitBlockPre ms os [.ptr stBid 0])
    (hk : ∀ m4, InitBlockPost prog ms os [.ptr stBid 0] .void m4 os →
      (last = 0 → post .void m4 os) ∧
      (last ≠ 0 → BiWindupPre prog m4 os [.ptr stBid 0] ∧
        ∀ m5, BiWindupPost prog m4 os [.ptr stBid 0] .void m5 os → post .void m5 os)) :
    vcStmtListGen true prog zlibPointerConfig (trFlushBlockSpecEnv h userExt).toContracts gEnv .void
      (tfbK post)
      { regs := ("max_blindex", v3, .int .i32) :: ("static_lenb", v2, .typedef "ulg" (.int .u64)) ::
          ("opt_lenb", v1, .typedef "ulg" (.int .u64)) :: tfbParamRegs stBid bufPtr storedLen last,
        stack := [], mem := ms, os := os } tfbTail := by
  let fib := initBlockSpec h userExt
  let fbw := biWindupSpec h userExt
  rw [tfbTail_eq, tfbInit_eq, tfbIf7_eq, vcStmtListGen_cons_mk, vcStmtGen_expr_mk,
    vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_init_block ?_
  dsimp only [CTy.unqual]; rw [tfb_ctr_init_block h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fib.sym_eq.symm, fib.retTy_eq.symm, by rw [fib.paramTys_eq], fib.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [tfbParamRegs]
  simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  have hco : Sem.coerceCallArgs ms fib.spec.paramTys fib.spec.variadic
      [(.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))] = some [.ptr stBid 0] := by
    rw [fib.paramTys_eq, fib.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨stBid, 0, rfl⟩)
  rw [hco]; dsimp only; rw [fib.pre_eq]
  refine ⟨hinit, ?_⟩
  intro rv m4 os4 hpost4
  rw [fib.post_eq] at hpost4
  have hpost4' := hpost4
  rcases hpost4' with ⟨rfl, rfl, _⟩
  obtain ⟨hk0, hk1⟩ := hk m4 hpost4
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  dsimp only [vcBranch, vcTruthy]
  refine ⟨fun hne => ?_, fun hz => tfbK_normal_of (hk0 (Classical.byContradiction hz))⟩
  obtain ⟨hpre5, hk5⟩ := hk1 hne
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_expr_mk,
    vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_bi_windup ?_
  dsimp only [CTy.unqual]; rw [tfb_ctr_bi_windup h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fbw.sym_eq.symm, fbw.retTy_eq.symm, by rw [fbw.paramTys_eq], fbw.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_iff_eq, String.reduceEq, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  have hco5 : Sem.coerceCallArgs m4 fbw.spec.paramTys fbw.spec.variadic
      [(.ptr stBid 0, .ptr (.typedef "deflate_state" (.structTy "internal_state")))] = some [.ptr stBid 0] := by
    rw [fbw.paramTys_eq, fbw.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨stBid, 0, rfl⟩)
  rw [hco5]; dsimp only; rw [fbw.pre_eq]
  refine ⟨hpre5, ?_⟩
  intro rv5 m5 os5 hpost5
  rw [fbw.post_eq] at hpost5
  have hpost5' := hpost5
  rcases hpost5' with ⟨rfl, rfl, _⟩
  exact tfbK_normal_of (hk5 m5 hpost5)

end Zlib.Proof.TreesFlushBlock
