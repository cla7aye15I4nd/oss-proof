import Zlib.Proof.Gzread.Dc.IterF

/-! # `gz_decomp`: the loop condition `strm->avail_out && ret != Z_STREAM_END` (`Zlib.Proof.GzreadDcCond`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_cond {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {gz : BlockId} {had : Val} {m : Mem} {os : OSState} {r : BitVec 32} {ao : Nat} {P Q : SymState → Prop}
    (hao : readField? prog.tags m (.ptr gz gzdZ) "z_stream_s" "avail_out" = some (.int .u32 (BitVec.ofNat 32 ao)))
    (ha32 : ao < 2 ^ 32)
    (HP : ao ≠ 0 → r.toInt ≠ 1 →
      P { regs := gzrDecompRegs gz had (.int .i32 r), stack := [], mem := m, os := os })
    (HQ : (ao = 0 ∨ r.toInt = 1) →
      Q { regs := gzrDecompRegs gz had (.int .i32 r), stack := [], mem := m, os := os }) :
    vcExprR prog zlibPointerConfig contracts gEnv
      { regs := gzrDecompRegs gz had (.int .i32 r), stack := [], mem := m, os := os } [] []
      (gzrDecompCond inv meas) (fun vc _ s3 _ _ => vcBranch vc (P s3) (Q s3)) := by
  dsimp only [gzrDecompCond, gzrDecompBodyList, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzrDecompCfg,
    gzreadTU_fn_gz_decomp]
  simp only [List.drop, ↓reduceIte]
  rw [vcExprR_logAnd_mk]
  refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_out") (stTag := "z_stream_s")
    (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
    (b := gz) (off := gzdZ) (v := .int .u32 (BitVec.ofNat 32 ao)) (zStreamLayoutOK_of_init h) rfl (hrf := hao) (hk := ?_)
  by_cases h0 : ao = 0
  · subst h0
    exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (HQ (Or.inl rfl)))
  have hna : BitVec.ofNat 32 ao ≠ 0 := fun hz => h0 (by
    have := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha32] at this; simpa using this)
  refine vcBranch_int_ne_zero hna ?_
  unfold vcExprR
  unfold vcExprR; dsimp only [gzrDecompRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
    ↓reduceIte]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  refine vcBinary_i32_ne (a' := r) (ha := ⟨rfl⟩) ?_
  by_cases h1 : r.toInt = 1
  · have : decide (r.toInt ≠ (BitVec.ofInt 32 1).toInt) = false := by simp [h1]
    rw [this]
    exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (HQ (Or.inr h1)))
  · have : decide (r.toInt ≠ (BitVec.ofInt 32 1).toInt) = true := by simp [h1]
    rw [this]
    exact vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) (HP h0 h1))

end Zlib.Proof.GzreadDc
