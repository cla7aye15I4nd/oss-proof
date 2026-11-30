import Zlib.Proof.Gzread.Dc.IterE

/-! # `gz_decomp` iteration, segment (d3) assembled (`Zlib.Proof.GzreadDcIterF`) -/

namespace Zlib.Proof.GzreadDc
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_errCall_mono {c2 : CallContract} {m : Mem} {os : OSState} {gz : BlockId} {n : Int} {str : String}
    {Q Q' : Mem → OSState → Prop} (hq : ∀ m os, Q m os → Q' m os) (H : GzdErrCall c2 m os gz n str Q) :
    GzdErrCall c2 m os gz n str Q' := fun hsz sb hle base =>
  ⟨(H hsz sb hle base).1, fun rv m'' os'' hp => hq _ _ ((H hsz sb hle base).2 rv m'' os'' hp)⟩

/-- Continuation of the junk-trailer block, ending in `Q` (memory after the three stores). -/
def GzdJunkK (prog : Prog) (m : Mem) (gz : BlockId) (zvals : FieldVals) (Q : Mem → Prop) : Prop :=
  ∀ m1, StructAt prog.tags m1 gz gzdZ zStreamSchema true
      (zvals.set "avail_in" (.int .u32 (BitVec.ofInt 32 0))) → MemMutRange m m1 gz 144 148 →
    ∃ vals1, StructAt prog.tags m1 gz 0 gzStateSchema true vals1 ∧
      ∀ m2, StructAt prog.tags m2 gz 0 gzStateSchema true (vals1.set "eof" (.int .i32 (BitVec.ofInt 32 1))) →
        MemMutRange m1 m2 gz 88 92 →
        ∀ m3, StructAt prog.tags m3 gz 0 gzStateSchema true
            ((vals1.set "eof" (.int .i32 (BitVec.ofInt 32 1))).set "how" (.int .i32 (BitVec.ofInt 32 0))) →
          MemMutRange m2 m3 gz 72 76 → Q m3

theorem gzd_segE {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c2 : CallContract} {K : ContPost} {gz : BlockId} {had : Val}
    {m : Mem} {os : OSState} {r : BitVec 32} {vals zvals : FieldVals} {j : Int} {msgv : Val}
    (hc2 : contracts "gz_error" = some c2) (hsym2 : c2.sym = "gz_error") (hret2 : c2.retTy = .void)
    (hpt2 : c2.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva2 : c2.variadic = false)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals)
    (hvj : vals "junk" = some (.int .i32 (BitVec.ofInt 32 j))) (hj1 : -2 ^ 31 ≤ j) (hj2 : j < 2 ^ 31)
    (hz : StructAt prog.tags m gz gzdZ zStreamSchema true zvals)
    (hmsg : readField? prog.tags m (.ptr gz gzdZ) "z_stream_s" "msg" = some msgv)
    (hmv : msgv = .null ∨ ∃ mb, msgv = .ptr mb 0)
    (HN : r.toInt ≠ -3 → K.normal { regs := gzrDecompRegs gz had (.int .i32 r), stack := [], mem := m, os := os })
    (HJ : r.toInt = -3 → j = 1 → GzdJunkK prog m gz zvals fun m3 =>
      K.onBreak { regs := gzrDecompRegs gz had (.int .i32 (BitVec.ofInt 32 0)), stack := [], mem := m3, os := os })
    (HE0 : r.toInt = -3 → j ≠ 1 → msgv = .null → GzdErrCall c2 m os gz 3 gzdDataStr fun m'' os'' =>
      K.onBreak { regs := gzrDecompRegs gz had (.int .i32 r), stack := [], mem := m'', os := os'' })
    (HE1 : r.toInt = -3 → j ≠ 1 → ∀ mb, msgv = .ptr mb 0 →
      c2.pre m os [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr mb 0] ∧
      ∀ rv m'' os'', c2.post m os [.ptr gz 0, .int .i32 (BitVec.ofInt 32 (-3)), .ptr mb 0] rv m'' os'' →
        K.onBreak { regs := gzrDecompRegs gz had (.int .i32 r), stack := [], mem := m'', os := os'' }) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrDecompRegs gz had (.int .i32 r), stack := [], mem := m, os := os } (gzdIterList.drop 6) := by
  dsimp only [gzdIterList, gzrDecompLoopBody, gzrDecompBodyList, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, gzrDecompCfg, gzreadTU_fn_gz_decomp]
  simp only [List.drop, ↓reduceIte]
  have e3 : (BitVec.ofInt 32 (-3)).toInt = -3 := by decide
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_mono (fun v _ s1 _ _ ⟨hv, hs1⟩ => ?_)
    (gzd_ret_eq_neg (n := 3) (r := r) (by decide) (by decide) (by decide) (by decide))
  subst hv hs1
  by_cases h3n : r.toInt ≠ -3
  · have : decide (r.toInt = (BitVec.ofInt 32 (-3)).toInt) = false := by simp [h3n]
    rw [this]
    exact vcBranch_int_eq_zero rfl (HN h3n)
  have h3 : r.toInt = -3 := Classical.byContradiction h3n
  have : decide (r.toInt = (BitVec.ofInt 32 (-3)).toInt) = true := by simp [h3]
  rw [this]
  refine vcBranch_int_ne_zero (by decide) ?_
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  unfold vcExprR
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "junk" = some _)
    (by decide) (fun _ hp => by cases hp) hvj ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_i32_eq ?_
  have hji : (BitVec.ofInt 32 j).toInt = j := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have e1 : (BitVec.ofInt 32 1).toInt = 1 := by decide
  rw [hji, e1]
  by_cases hj : j = 1
  · simp only [hj, decide_true, ↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) ?_
    exact gzd_junkBlock h hz (HJ h3 hj)
  · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine vcBranch_int_eq_zero rfl ?_
    rw [vcStmtListGen_cons_mk]
    refine gzd_dataErrCall h hc2 hsym2 hret2 hpt2 hva2 hmsg hmv (fun h0 => ?_) (fun mb hmb => ?_)
    · refine gzd_errCall_mono (fun m'' os'' hq => ?_) (HE0 h3 hj h0)
      try dsimp only
      rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
      dsimp only
      rw [gzd_exitBlockR]
      exact hq
    · obtain ⟨hp, hq⟩ := HE1 h3 hj mb hmb
      refine ⟨hp, fun rv m'' os'' hpo => ?_⟩
      try dsimp only
      rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
      dsimp only
      rw [gzd_exitBlockR]
      exact hq rv m'' os'' hpo

end Zlib.Proof.GzreadDc
