import Zlib.Proof.Gzread.Rd.Loop.Loop34
import Zlib.Proof.Gzread.Avail.VC10

/-! # `gz_read` loop: the `COPY` arm `err = gz_load(state, (unsigned char *)buf, n, &n);` (VC part)
(`Zlib.Proof.GzreadRdLoop35`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_read_loadCall {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {gz bb bid : BlockId} {boffC : Int64}
    {lenC got : BitVec 64} {mR : Mem} {os1 : OSState} {r : BitVec 32}
    (hc : contracts "gz_load" = some c) (hsym : c.sym = "gz_load") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_load.params.map (·.ty)) (hva : c.variadic = false)
    (hs : GzrdSlotOK mR bid) (hr : Sem.readVal prog.tags mR bid 0 (.int .u32) = some (.int .u32 r))
    (Hpre : c.pre mR os1 [.ptr gz 0, .ptr bb boffC, .int .u32 r, .ptr bid 0])
    (Hok : ∀ rv m' os', c.post mR os1 [.ptr gz 0, .ptr bb boffC, .int .u32 r, .ptr bid 0] rv m' os' →
      ∃ e : BitVec 32, rv = .int .i32 e ∧
        vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy K
          { regs := gzrdReadRegs gz (.ptr bb boffC) lenC (.int .u64 got) (.int .i32 e),
            stack := [("n", bid, .int .u32)], mem := m', os := os' } gzrdAcct) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy K
      { regs := gzrdReadRegs gz (.ptr bb boffC) lenC (.int .u64 got) (.int .i32 0),
        stack := [("n", bid, .int .u32)], mem := mR, os := os1 } (gzrdLoadArm :: gzrdAcct) := by
  have hblk : ∃ blk, mR.blocks bid = some blk := let ⟨blk, hb, _⟩ := hs; ⟨blk, hb⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some]
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_load ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_cons_mk, vcExprR_cast_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  refine vcCast_ptr_ptr ?_
  rw [vcCallArgs_cons_mk]
  refine gzrd_nRead rfl hblk hr ?_
  rw [vcCallArgs_cons_mk, vcExprR_addrOf_mk, vcExprL_var_mk]
  refine ⟨rfl, ?_⟩
  dsimp only [List.lookup, String.reduceBEq, ↓reduceIte]
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hpt, hva, coerceCallArgs_gz_load]
  dsimp only
  refine ⟨Hpre, fun rv m' os' hpo => ?_⟩
  obtain ⟨e, rfl, HK⟩ := Hok rv m' os' hpo
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignStepCont_some]
  refine ⟨rfl, ?_⟩
  dsimp only [Sem.assignOpToBin?]
  refine vcCast_i32 ⟨⟨_, rfl⟩, vcBindVal_int_intro ?_⟩
  dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  exact HK

end Zlib.Proof.GzreadRd
