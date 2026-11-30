import Zlib.Proof.Gzread.Rd.Loop.Loop42

/-! # `gz_read` loop, copy arm: `if (state->x.have < n) n = state->x.have;` (`Zlib.Proof.GzreadRdLoop43`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzrdCopyIf : AnnStmt :=
  .ifStmt (CExpr.binary BinOp.lt gzrdHave (gzrdV "n")) (.expr (CExpr.assign AssignOp.eq (gzrdV "n") gzrdHave)) none

theorem gzrd_copy_s1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {gz : BlockId} {buf : Val} {len : BitVec 64}
    {got err : Val} {bid : BlockId} {mR : Mem} {os1 : OSState} {r : BitVec 32} {xh : Nat} {vx : FieldVals}
    {s2 : AnnStmt} {rest : List AnnStmt}
    (hs : GzrdSlotOK mR bid) (hr : Sem.readVal prog.tags mR bid 0 (.int .u32) = some (.int .u32 r))
    (hsx : StructAt prog.tags mR gz 0 gzFileSchema true vx) (hvh : vx "have" = some (.int .u32 (BitVec.ofNat 32 xh)))
    (hxh : xh < 2 ^ 32)
    (H : ∀ (m' : Mem) (k : BitVec 32), GzrdSlotOK m' bid →
      Sem.readVal prog.tags m' bid 0 (.int .u32) = some (.int .u32 k) → k.toNat = min xh r.toNat →
      MemMutRange mR m' bid 0 4 →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy K
        { regs := gzrdReadRegs gz buf len got err, stack := [("n", bid, .int .u32)], mem := m', os := os1 }
        (s2 :: rest)) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy K
      { regs := gzrdReadRegs gz buf len got err, stack := [("n", bid, .int .u32)], mem := mR, os := os1 }
      (gzrdCopyIf :: s2 :: rest) := by
  have hblk : ∃ blk, mR.blocks bid = some blk := let ⟨blk, hb, _⟩ := hs; ⟨blk, hb⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk]
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (by decide) (fun _ hp => by cases hp) hvh ?_
  refine gzrd_nRead rfl hblk hr ?_
  refine vcBinary_u32_u32_lt_look rfl rfl ?_
  have hxn : (BitVec.ofNat 32 xh).toNat = xh := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxh]
  rw [hxn]
  by_cases hlt : xh < r.toNat
  · rw [show Sem.cmpOrd .lt (xh : Int) (r.toNat : Int) = true by simp [Sem.cmpOrd]; omega]
    refine vcBranch_int_ne_zero (by decide) ?_
    rw [vcStmtGen_expr_mk]
    refine gzrd_nWrite rfl ?_
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
      (by decide) (fun _ hp => by cases hp) hvh ?_
    refine gzrd_nFinish (v := BitVec.ofNat 32 xh) hs (fun mB hwB => ?_)
    obtain ⟨hsB, hrB, -, -⟩ := gzrd_slot_after_write (prog := prog) hs hwB
    exact H mB _ hsB hrB (by rw [hxn]; omega) (gzrd_mut_of_write hs hwB)
  · rw [show Sem.cmpOrd .lt (xh : Int) (r.toNat : Int) = false by simp [Sem.cmpOrd]; omega]
    refine vcBranch_int_eq_zero rfl ?_
    exact H mR r hs hr (by omega) (MemMutRange.refl _ _ _ _)

end Zlib.Proof.GzreadRd
