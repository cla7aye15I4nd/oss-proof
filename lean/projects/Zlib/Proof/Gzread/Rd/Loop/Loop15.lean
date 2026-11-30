import Zlib.Proof.Gzread.Rd.Loop.Loop14

/-! # `gz_read` loop: generic arm obligations and the overflow test
`if (n == 0 && state->x.have) { … break; }` (`Zlib.Proof.GzreadRdLoop15`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzrdOverflowBlk : AnnStmt :=
  .block [.expr (CExpr.assign AssignOp.eq gzrdHave (CExpr.lit (Int.ofNat 0))),
      .expr ((CExpr.var "gz_error").call [gzrdV "state", (CExpr.unary UnOp.neg (CExpr.lit (Int.ofNat 3))).paren,
        CExpr.strLit "position overflow"]),
      .breakStmt]

/-- An arm obligation: the hypotheses of `GzrdReadAfterRoomObl` plus the arm facts `P mR gw1 r`, for the
statement list `ss` (an arm followed by the rest of the body). -/
def GzrdArmObl (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (P : Mem → GzWitness → BitVec 32 → Prop) (ss : List AnnStmt) : Prop :=
  ∀ m os (gw : GzWitness) (bb : BlockId) (boff : Int64) len bid mA m2 os2 gw2,
    GzrdReadEntry prog gEnv m0 os0 m os gw (.ptr bb boff) len bid mA m2 os2 gw2 →
    (strict = true → os.readBudget.isSome = true) →
    ∀ (n : Nat) (gw1 : GzWitness) (got lenC : BitVec 64) (boffC : Int64) (m1 : Mem) (os1 : OSState),
      (strict = true → n = gzrdReadMeas prog
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boffC) lenC (.int .u64 got) (.int .i32 0),
          stack := [("n", bid, .int .u32)], mem := m1, os := os1 }) →
    ∀ (mR : Mem) (r : BitVec 32),
      GzrdReadHead prog gEnv m0 os0 bb boff len bid m2 os2 gw2 mR os1 gw1 got lenC boffC →
      MemMutRange m1 mR bid 0 4 →
      Sem.readVal prog.tags mR bid 0 (.int .u32) = some (.int .u32 r) → r.toNat ≤ min lenC.toNat (2 ^ 32 - 1) →
      (∀ xPos, readIntField? prog.tags mR (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
        xPos + (r.toNat : Int) ≤ 2 ^ 63 - 1) →
      gw1.gzBid = gw.gzBid → P mR gw1 r →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy
        (gzrdBlk51 (gzrdReadLoopK strict prog contracts gEnv (gzrdReadInv strict prog gEnv m0 os0) (gzrdReadMeas prog)
          (gzrdKBlk5 (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCohSH prog gEnv m0 os0) m os
            [.ptr gw.gzBid 0, .ptr bb boff, .int .u64 len]))
          { regs := gzrdReadRegs gw.gzBid (.ptr bb boff) len (.int .u64 0) (.int .i32 0),
            stack := [("n", bid, .int .u32)], mem := m2, os := os2 } n))
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boffC) lenC (.int .u64 got) (.int .i32 0),
          stack := [("n", bid, .int .u32)], mem := mR, os := os1 } ss

theorem gzrd_u32_ofNat_toNat (r : BitVec 32) : BitVec.ofNat 32 r.toNat = r := by simp

/-- The overflow test splits the iteration into the overflow arm and `gzrdS5`. -/
theorem gzrd_read_s4 {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    (HO : GzrdArmObl strict prog contracts gEnv m0 os0
      (fun mR gw1 r => r = 0 ∧ (∃ xh, readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh ∧ xh ≠ 0) ∧
      ∀ xPos, readIntField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some xPos → xPos = 2 ^ 63 - 1)
      (gzrdOverflowBlk :: gzrdS5 :: gzrdAcct))
    (H5 : GzrdArmObl strict prog contracts gEnv m0 os0
      (fun mR gw1 r => r = 0 → readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some 0)
      (gzrdS5 :: gzrdAcct)) :
    GzrdReadAfterRoomObl strict prog contracts gEnv m0 os0 := by
  intro m os gw bb boff len bid mA m2 os2 gw2 E hbud n gw1 got lenC boffC m1 os1 hn mR r hHR hmut hrR hle hpos hroomS
  have hgz12 : gw1.gzBid = gw2.gzBid := hHR.2.1.1.2.2.1
  have hgz2 : gw2.gzBid = gw.gzBid := E.2.2.2.2.2.1.1.2.2.1
  have hgz : gw1.gzBid = gw.gzBid := hgz12.trans hgz2
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  rw [← gzrd_u32_ofNat_toNat r] at hrR
  refine gzrd_nRead rfl (let ⟨blk, hb, _⟩ := hHR.2.2.2.2.2.2.2.2.2.2.2.2.1; ⟨blk, hb⟩) hrR ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) r.isLt (by decide) rfl ?_
  by_cases hr0 : r.toNat = 0
  · have hr : r = 0 := BitVec.eq_of_toNat_eq (by rw [hr0]; rfl)
    rw [hr0]
    refine vcBranch_int_ne_zero (by decide) ?_
    obtain ⟨xh, hxh, hlt, hsx⟩ := gzrd_haveStruct h hHR.1.2.1
    rw [hgz] at hsx
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    by_cases hx0 : xh = 0
    · subst hx0
      refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
      exact H5 m os gw bb boff len bid mA m2 os2 gw2 E hbud n gw1 got lenC boffC m1 os1 hn mR r hHR hmut
        (by rw [gzrd_u32_ofNat_toNat] at hrR; exact hrR) hle hpos hgz (fun _ => hxh)
    · have hne : BitVec.ofNat 32 xh ≠ 0 := fun hz => hx0 (by
        have := congrArg BitVec.toNat hz
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simpa using this)
      refine vcBranch_int_ne_zero hne (vcBranch_int_ne_zero (by decide) ?_)
      have := HO m os gw bb boff len bid mA m2 os2 gw2 E hbud n gw1 got lenC boffC m1 os1 hn mR r hHR hmut
        (by rw [gzrd_u32_ofNat_toNat] at hrR; exact hrR) hle hpos hgz ⟨hr, ⟨xh, hxh, hx0⟩, fun xPos hxP => by
        have hl := hHR.2.2.2.2.2.2.1
        have := hroomS (by rw [hr0]; omega) xPos (by rw [← hgz]; exact hxP)
        rw [hr0] at this; simpa using this.2⟩
      rw [vcStmtListGen_cons_mk] at this
      exact this
  · have hcmp : Sem.cmpOrd .eq (r.toNat : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, hr0]
    rw [hcmp]
    refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
    exact H5 m os gw bb boff len bid mA m2 os2 gw2 E hbud n gw1 got lenC boffC m1 os1 hn mR r hHR hmut
      (by rw [gzrd_u32_ofNat_toNat] at hrR; exact hrR) hle hpos hgz
      (fun h0 => absurd (by rw [h0]; rfl) hr0)

end Zlib.Proof.GzreadRd
