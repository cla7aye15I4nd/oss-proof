import Zlib.Proof.Gzwrite.Comp.Defl
import Zlib.Proof.Gzwrite.Init.Fail

/-! # `gz_comp`, segment 6b: the `Z_STREAM_ERROR` block (`Zlib.Proof.GzwriteCompErr`)

`gz_error(state, Z_STREAM_ERROR, "internal error: deflate stream corrupt"); return -1;`, reduced to the
`gz_error` core pre/post on the literal-extended memory. -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The deflate-corruption message. -/
abbrev gzwCorruptMsg : String := "internal error: deflate stream corrupt"

/-- The `"internal error: deflate stream corrupt"` literal block. -/
abbrev gzwCorruptMem (m : Mem) (sb : BlockId) (hle : m.nextBlock ≤ sb) (base : UInt64) : Mem :=
  allocAt m sb hle (gzwCorruptMsg.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((gzwCorruptMsg.toUTF8[i]?).getD 0)) (by decide) (by decide) (Nat.mod_one _)

theorem coerceCallArgs_gz_error_m2 {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (gzBid sb : BlockId) {stateTy : CTy} :
    Sem.coerceCallArgs m (gz_errorCoreSpec h userExt).spec.paramTys (gz_errorCoreSpec h userExt).spec.variadic
      [(.ptr gzBid 0, stateTy), (.int .i32 (BitVec.ofInt 32 (-2)), .int .i32), (.ptr sb 0, .ptr (.const_ (.int .i8)))] =
      some [.ptr gzBid 0, .int .i32 (BitVec.ofInt 32 (-2)), .ptr sb 0] := by
  rw [(gz_errorCoreSpec h userExt).paramTys_eq, (gz_errorCoreSpec h userExt).variadic_eq]
  dsimp only [Zlib.Gzlib.gzlibTU_fn_gz_error, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum,
    Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl

theorem gzComp_errBlock {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler} {cfg : AnnConfig} (hjoins : ∀ i, cfg.joins i = none)
    (hgl : ∀ i, cfg.gotoLoops i = none) {A : LoopAnn} (hl1 : cfg.loops 1 = some A)
    {contracts : ContractEnv}
    (hctr : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    {kk : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {flush : BitVec 32} {put hv writ ret : Val}
    (H : ∀ (sb : BlockId) (hle : m.nextBlock ≤ sb) (base : UInt64),
      GzErrorCorePre prog gEnv m0 os0 (gzwCorruptMem m sb hle base) os
        [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-2)), .ptr sb 0] ∧
      ∀ rv m2 os2, GzErrorCorePost prog gEnv m0 os0 (gzwCorruptMem m sb hle base) os
        [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-2)), .ptr sb 0] rv m2 os2 →
        kk.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m2 os2) :
    vcStmtGen true prog zlibPointerConfig contracts gEnv (.int .i32) kk
      { regs := gzCompRegsV gz flush put hv writ ret, stack := [], mem := m, os := os } (gzCompErrBlock cfg) := by
  unfold gzCompErrBlock gzCompIterList gzCompIterBody gzCompBodyList
  dsimp only [gzwriteTU_fn_gz_comp, annotateCStmt, annotateCStmtAux, annotateCStmtListAux]
  simp only [List.drop, hjoins, hgl, hl1]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  dsimp only [CTy.unqual, fnDefSig]
  rw [hctr]
  dsimp only [CallSpec.toCallContract]
  refine ⟨(gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq.symm,
    by rw [(gz_errorCoreSpec h userExt).paramTys_eq], (gz_errorCoreSpec h userExt).variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzCompRegsV]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk]
  refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
  rw [vcCallArgs_cons_mk, vcExprR_strLit_mk]
  unfold vcStrLit
  refine ⟨by decide, fun sb hle base => ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [coerceCallArgs_gz_error_m2 h userExt gz sb]
  dsimp only
  rw [(gz_errorCoreSpec h userExt).pre_eq]
  obtain ⟨Hpre, Hpost⟩ := H sb hle base
  refine ⟨Hpre, fun rv m2 os2 hpo => ?_⟩
  rw [(gz_errorCoreSpec h userExt).post_eq] at hpo
  try dsimp only
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  refine vcReturn_int rfl ?_
  dsimp only [SymState.exitFn, freeStack_nil]
  exact Hpost rv m2 os2 hpo

end Zlib.Proof
