import Zlib.Proof.Gzread.Dc.IterC
import Zlib.Proof.Gzread.Look.VC.VC23

/-! # `gz_decomp` iteration, segment (c'): `if (strm->avail_out < had) state->junk = 0;`
(`Zlib.Proof.GzreadDcIterJ`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_segJ {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {had ao : Nat} {ret : Val}
    {m : Mem} {os : OSState} {vals : FieldVals}
    (hao : readField? prog.tags m (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_out" = some (.int .u32 (BitVec.ofNat 32 ao))) (hao32 : ao < 2 ^ 32) (hhad : had < 2 ^ 32)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals)
    (HL : ao < had → ∀ m', StructAt prog.tags m' gz 0 gzStateSchema true
        (vals.set "junk" (.int .i32 (BitVec.ofInt 32 0))) → MemMutRange m m' gz 68 72 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzrDecompRegs gz (.int .u32 (BitVec.ofNat 32 had)) ret, stack := [], mem := m', os := os }
        (gzdIterList.drop 4))
    (HG : ¬ ao < had →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzrDecompRegs gz (.int .u32 (BitVec.ofNat 32 had)) ret, stack := [], mem := m, os := os }
        (gzdIterList.drop 4)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrDecompRegs gz (.int .u32 (BitVec.ofNat 32 had)) ret, stack := [], mem := m, os := os }
      (gzdIterList.drop 3) := by
  dsimp only [gzdIterList, gzrDecompLoopBody, gzrDecompBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzrDecompCfg, gzreadTU_fn_gz_decomp] at HL HG ⊢
  simp only [List.drop, ↓reduceIte] at HL HG ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  unfold vcExprR
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_out") (stTag := "z_stream_s")
    (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gz) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .int .u32 (BitVec.ofNat 32 ao))
    (zStreamLayoutOK_of_init h) rfl (hrf := hao) (hk := ?_)
  unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcBinary_u32_u32_lt_look rfl rfl ?_
  have e1 : (BitVec.ofNat 32 ao).toNat = ao := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hao32
  have e2 : (BitVec.ofNat 32 had).toNat = had := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hhad
  rw [e1, e2]
  by_cases hl : ao < had
  · have hc : Sem.cmpOrd .lt (ao : Int) (had : Int) = true := by simp [Sem.cmpOrd]; omega
    rw [hc]
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_arrow_gzState h rfl (by decide)
      (by gz_schema_field_tac : gzStateSchema.field? "junk" = some _) (by decide) ?_
    rw [vcExprR_lit_mk]
    refine gzState_vc_write hsat
      (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "junk" = some _)).1
      rfl rfl (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_i32 ⟨vst_int _, fun m1 _ hsat1 hmut1 => ?_⟩
    exact HL hl m1 hsat1 hmut1
  · have hc : Sem.cmpOrd .lt (ao : Int) (had : Int) = false := by simp [Sem.cmpOrd]; omega
    rw [hc]
    refine vcBranch_int_eq_zero rfl ?_
    exact HG hl

end Zlib.Proof.GzreadDc
