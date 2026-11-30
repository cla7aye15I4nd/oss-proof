import Zlib.Proof.Gzread.Dc.IterB
import Zlib.Proof.Gzread.Look.VC.VC29

/-! # `gz_decomp` iteration, segment (c): `ret = inflate(strm, Z_NO_FLUSH);` (`Zlib.Proof.GzreadDcIterC`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_coerceCallArgs_inflate {m : Mem} (gz : BlockId) (off : Int64) (w : BitVec 32) (t1 t2 : CTy) :
    Sem.coerceCallArgs m (Zlib.Inflate.inflateTU_fn_inflate.params.map (·.ty)) false
      [(.ptr gz off, t1), (.int .i32 w, t2)] = some [.ptr gz off, .int .i32 w] := by
  simp [Zlib.Inflate.inflateTU_fn_inflate, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?,
    CTy.isVoid, Sem.ofIntCast, IntKind.signed, guard]
  exact congrArg _ (BitVec.ofInt_toInt (x := w))

/-- The `inflate` call arguments of `gz_decomp`. -/
abbrev gzdInfArgs (gz : BlockId) : List Val :=
  [.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))), .int .i32 (BitVec.ofInt 32 0)]

/-- Segment (c). -/
theorem gzd_segC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {gz : BlockId} {had ret : Val}
    {m : Mem} {os : OSState}
    (hc : contracts "inflate" = some c) (hsym : c.sym = "inflate") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = Zlib.Inflate.inflateTU_fn_inflate.params.map (·.ty)) (hva : c.variadic = false)
    (Hpre : c.pre m os (gzdInfArgs gz))
    (Hpost : ∀ rv m' os', c.post m os (gzdInfArgs gz) rv m' os' → ∃ r : BitVec 32, rv = .int .i32 r ∧
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzrDecompRegs gz had (.int .i32 r), stack := [], mem := m', os := os' } (gzdIterList.drop 3)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrDecompRegs gz had ret, stack := [], mem := m, os := os } (gzdIterList.drop 2) := by
  dsimp only [gzdIterList, gzrDecompLoopBody, gzrDecompBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzrDecompCfg, gzreadTU_fn_gz_decomp] at Hpost ⊢
  simp only [List.drop, ↓reduceIte] at Hpost ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [gzrDecompRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte,
    vcDiscardAssignVarCont]
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_inflate ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, by rw [hret]; rfl, by rw [hpt], by rw [hva]; rfl, ?_⟩
  unfold vcCallArgs
  unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  rw [vcExprR_lit_mk]
  unfold vcCallArgs
  simp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt, hva]; erw [gzd_coerceCallArgs_inflate]
  dsimp only
  refine ⟨Hpre, fun rv m' os' hpo => ?_⟩
  obtain ⟨r, rfl, HK⟩ := Hpost rv m' os' hpo
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  unfold vcDiscardAssignStepCont
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, assignOpToBin?]
  refine ⟨rfl, vcCast_i32 ⟨vst_int _, vcBindVal_int_intro ?_⟩⟩
  dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  exact HK

end Zlib.Proof.GzreadDc
