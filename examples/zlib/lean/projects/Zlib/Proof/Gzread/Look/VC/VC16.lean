import Zlib.Proof.Gzread.Look.VC.VC15

/-! # `gz_look`, allocation failure branch: `gz_error(state, Z_MEM_ERROR, "out of memory"); return -1;`
(`Zlib.Proof.GzreadLookVC16`) -/

namespace Zlib.Proof
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem coerceCallArgs_gz_error_m4 {m : Mem} (gzBid sb : BlockId) {stateTy : CTy} :
    Sem.coerceCallArgs m (Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) false
      [(.ptr gzBid 0, stateTy), (.int .i32 (BitVec.ofInt 32 (-4)), .int .i32), (.ptr sb 0, .ptr (.const_ (.int .i8)))] =
      some [.ptr gzBid 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] := by
  dsimp only [Zlib.Gzlib.gzlibTU_fn_gz_error, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, valIntNum,
    Sem.ofIntCast, IntKind.signed, IntKind.bits, List.map, List.zip, List.length]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bind, Option.bind]; rfl

abbrev gzLookOomStr : String := "out of memory"

theorem gzLook_allocFail_err {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {c2 : CallContract} {m : Mem} {os : OSState} {gz : BlockId}
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (H : ∀ (hsz : gzLookOomStr.utf8ByteSize + 1 < ptrDiffLimit) (sb : BlockId) (hle : m.nextBlock ≤ sb) (base : UInt64),
      c2.pre (allocAt m sb hle (gzLookOomStr.utf8ByteSize + 1) 1 .ro .global base
          (fun i => .byte ((gzLookOomStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
        [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] ∧
      ∀ rv m'' os'', c2.post (allocAt m sb hle (gzLookOomStr.utf8ByteSize + 1) 1 .ro .global base
          (fun i => .byte ((gzLookOomStr.toUTF8[i]?).getD 0)) hsz (by decide) (Nat.mod_one _)) os
          [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-4)), .ptr sb 0] rv m'' os'' →
        K.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m'' os'') :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := [("strm", .ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), gzLookStrmTy),
          ("state", .ptr gz 0, gzLookStateTy)], stack := [], mem := m, os := os } (gzLookAllocFailList.drop 2) := by
  dsimp only [gzLookAllocFailList, gzLookAllocFail, gzLookAllocList, gzLookInitBlock, gzLookBodyList,
    annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gz_look]
  simp only [List.drop, List.take]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  simp only [CTy.unqual]
  rw [hc2]
  refine ⟨hsym2, by rw [hret2]; rfl, by rw [hpt2], by rw [hva2]; rfl, ?_⟩
  unfold vcCallArgs
  unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
  unfold vcCallArgs
  rw [vcExprR_strLit_mk]
  refine ⟨by decide, fun sb hle base => ?_⟩
  unfold vcCallArgs
  simp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt2, hva2]; erw [coerceCallArgs_gz_error_m4]
  dsimp only
  obtain ⟨hp2, hk2⟩ := H (by decide) sb hle base
  refine ⟨hp2, fun rv2 m'' os'' hpo2 => ?_⟩
  try dsimp only
  rw [vcStmtListGen_singleton_mk]
  unfold vcStmtGen
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  refine vcReturn_i32 ?_
  simp only [SymState.exitFn_of_stack_nil]
  exact hk2 rv2 m'' os'' hpo2

end Zlib.Proof
