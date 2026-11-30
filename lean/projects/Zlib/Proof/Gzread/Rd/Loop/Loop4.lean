import Zlib.Proof.Gzread.Rd.Loop.Loop3
import Zlib.Proof.Gzread.Load.VC5

/-! # `gz_read` loop: `if (n > len) n = (unsigned)len;` (`Zlib.Proof.GzreadRdLoop4`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_mut_of_write {m m' : Mem} {bid : BlockId} {v : BitVec 32} (hs : GzrdSlotOK m bid)
    (hw : Sem.writeVal m bid 0 (.int .u32) (.int .u32 v) = some m') : MemMutRange m m' bid 0 4 := by
  obtain ⟨blk, hb, _⟩ := hs
  exact memMutRange_of_writeVal_int hb hw

theorem gzrd_lenLow_toNat {len : BitVec 64} (hlt : len.toNat < 2 ^ 32 - 1) :
    (BitVec.ofInt 32 (len.toNat : Int)).toNat = min len.toNat (2 ^ 32 - 1) := by
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem gzrd_lenHigh_toNat {len : BitVec 64} (hlt : ¬ len.toNat < 2 ^ 32 - 1) :
    (BitVec.ofInt 32 (-Int.ofNat 1)).toNat = min len.toNat (2 ^ 32 - 1) := by
  rw [gzrd_m1_toNat]; omega

theorem gzrd_cmp_gt_true {a b : Nat} (h : b < a) : Sem.cmpOrd .gt (a : Int) (b : Int) = true := by
  simp [Sem.cmpOrd]; omega

theorem gzrd_cmp_gt_false {a b : Nat} (h : ¬ b < a) : Sem.cmpOrd .gt (a : Int) (b : Int) = false := by
  simp [Sem.cmpOrd]; omega

/-- `if (n > len) n = (unsigned)len;` with `n = 0xffffffff`: afterwards the slot holds `min len (2^32 - 1)`. -/
theorem gzrd_read_s2 {prog : Prog} {gEnv : Env} {strict : Bool} {contracts : ContractEnv} {K : ContPost}
    {gz : BlockId} {buf : Val} {len : BitVec 64} {got err : Val} {bid : BlockId} {mA : Mem} {os1 : OSState}
    {s3 : AnnStmt} {rest : List AnnStmt}
    (hsA : GzrdSlotOK mA bid)
    (hrA : Sem.readVal prog.tags mA bid 0 (.int .u32) = some (.int .u32 (BitVec.ofInt 32 (-Int.ofNat 1))))
    (H : ∀ (m' : Mem) (v : BitVec 32), GzrdSlotOK m' bid →
      Sem.readVal prog.tags m' bid 0 (.int .u32) = some (.int .u32 v) → v.toNat = min len.toNat (2 ^ 32 - 1) →
      MemMutRange mA m' bid 0 4 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy K
        { regs := gzrdReadRegs gz buf len got err, stack := [("n", bid, .int .u32)], mem := m', os := os1 } (s3 :: rest)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy K
      { regs := gzrdReadRegs gz buf len got err, stack := [("n", bid, .int .u32)], mem := mA, os := os1 }
      (gzrdS2 :: s3 :: rest) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine gzrd_nRead rfl (let ⟨blk, hb, _⟩ := hsA; ⟨blk, hb⟩) hrA ?_
  unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  refine gzrd_vcBinary_u32_u64_gt rfl ?_
  by_cases hlt : len.toNat < 2 ^ 32 - 1
  · rw [gzrd_cmp_gt_true (a := (BitVec.ofInt 32 (-Int.ofNat 1)).toNat) (by rw [gzrd_m1_toNat]; omega)]
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_expr_mk]
    refine gzrd_nWrite rfl ?_
    rw [vcExprR_cast_mk]
    unfold vcExprR; dsimp only [RegEnv.lookup, String.reduceBEq, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    refine vcCast_int (k := .u32) rfl ?_
    refine gzrd_nFinish (v := BitVec.ofInt 32 (len.toNat : Int)) hsA (fun mB hwB => ?_)
    obtain ⟨hsB, hrB, -, -⟩ := gzrd_slot_after_write (prog := prog) hsA hwB
    exact H mB _ hsB hrB (gzrd_lenLow_toNat hlt) (gzrd_mut_of_write hsA hwB)
  · rw [gzrd_cmp_gt_false (a := (BitVec.ofInt 32 (-Int.ofNat 1)).toNat) (by rw [gzrd_m1_toNat]; omega)]
    refine vcBranch_int_eq_zero rfl ?_
    exact H mA _ hsA hrA (gzrd_lenHigh_toNat hlt) (MemMutRange.refl _ _ _ _)

end Zlib.Proof.GzreadRd
