import Zlib.Proof.GzwriteInitSpec
import Zlib.Proof.GzwriteInitVC3

/-! # `gz_init`: the `in`-allocation failure branch (`Zlib.Proof.GzwriteInitFail`)

`{ gz_error(state, Z_MEM_ERROR, "out of memory"); return -1; }` reduced to the `gz_error` core pre and
the return obligation after its core post (`GzInitErrRetHyp`). -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem coerceCallArgs_gz_error_mem {prog : Prog} {gEnv : Env} {m0 m : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (gzBid sb : BlockId) {stateTy : CTy} :
    Sem.coerceCallArgs m (gz_errorCoreSpec h userExt).spec.paramTys (gz_errorCoreSpec h userExt).spec.variadic
      [(.ptr gzBid 0, stateTy), (.int .i32 (BitVec.ofInt 32 (-4)), .int .i32), (.ptr sb 0, .ptr (.const_ (.int .i8)))] =
      some [.ptr gzBid 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] := by
  rw [(gz_errorCoreSpec h userExt).paramTys_eq, (gz_errorCoreSpec h userExt).variadic_eq]
  dsimp only [Zlib.Gzlib.gzlibTU_fn_gz_error, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum,
    Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl

/-- The `"out of memory"` literal block. -/
abbrev gzwOomMem (m : Mem) (sb : BlockId) (hle : m.nextBlock ≤ sb) (base : UInt64) : Mem :=
  allocAt m sb hle ("out of memory".utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte (("out of memory".toUTF8[i]?).getD 0)) (by decide) (by decide) (Nat.mod_one _)

theorem gzInit_inFail_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {userExt : ExtHandler}
    {D : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateInit2_
      (DeflateInit2Pre prog gEnv m0 os0) (FrozenDeflateInit2Post prog gEnv m0 os0)}
    {kk : ContPost} {m : Mem} {os : OSState} {gz : BlockId}
    (H : ∀ (sb : BlockId) (hle : m.nextBlock ≤ sb) (base : UInt64),
      GzErrorCorePre prog gEnv m0 os0 (gzwOomMem m sb hle base) os
        [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] ∧
      ∀ rv m2 os2, GzErrorCorePost prog gEnv m0 os0 (gzwOomMem m sb hle base) os
        [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] rv m2 os2 →
        kk.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m2 os2) :
    vcStmtGen true prog zlibPointerConfig (gzInitSpecs h userExt D).toContracts gEnv (.int .i32) kk
      { regs := gzInitRegs gz, stack := [], mem := m, os := os } gzInitInFail := by
  have hctr : (gzInitSpecs h userExt D).toContracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract := rfl
  dsimp only [gzInitInFail, gzInitBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzwriteTU_fn_gz_init]
  simp only [List.drop]
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  dsimp only [CTy.unqual, fnDefSig]
  rw [hctr]
  dsimp only [CallSpec.toCallContract]
  refine ⟨(gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq.symm,
    by rw [(gz_errorCoreSpec h userExt).paramTys_eq], (gz_errorCoreSpec h userExt).variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, gzInitRegs]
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
  rw [coerceCallArgs_gz_error_mem h userExt gz sb]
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
