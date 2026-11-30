import Zlib.Proof.Gzread.DecompVC1
import Zlib.Proof.Gzread.Look.VC.VC7

/-! # `gz_decomp`: `had = strm->avail_out;` (`Zlib.Proof.GzreadDecompVC2`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_decomp_had {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {k : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {a : Nat}
    (hav : readField? prog.tags m (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_out" = some (.int .u32 (BitVec.ofNat 32 a)))
    (H : vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) (gzLoadKBlk k 1)
      { regs := gzrDecompRegs gz (.int .u32 (BitVec.ofNat 32 a)) (.int .i32 0), stack := [], mem := m, os := os }
      ((gzrDecompBodyList inv meas).drop 4)) :
    GzrDecompRestVC prog strict contracts gEnv inv meas k m os gz := by
  unfold GzrDecompRestVC
  dsimp only [gzrDecompBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzrDecompCfg,
    gzreadTU_fn_gz_decomp] at H ⊢
  simp only [↓reduceIte, List.drop] at H ⊢
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [gzrDecompRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte,
    vcDiscardAssignVarCont]
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_out") (stTag := "z_stream_s")
    (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gz) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .int .u32 (BitVec.ofNat 32 a))
    (zStreamLayoutOK_of_init h) rfl (hrf := hav) (hk := ?_)
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  unfold vcDiscardAssignStepCont
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte, assignOpToBin?]
  refine ⟨rfl, vcCast_u32 ⟨vst_int _, vcBindVal_int_intro ?_⟩⟩
  dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  exact H

end Zlib.Proof.Gzread
