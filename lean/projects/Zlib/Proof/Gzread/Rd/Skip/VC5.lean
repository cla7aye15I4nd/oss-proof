import Zlib.Proof.Gzread.Rd.Skip.VC4

/-! # `gz_skip`: one loop iteration (`if (x.have) … else if (eof && avail_in == 0) … else …`),
with the `eof` arm as an explicit obligation (`Zlib.Proof.GzreadRdSkipVC5`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The `eof && avail_in == 0` arm (`gz_error` if `GZIP` and `err == Z_OK`; `skip = 0; past = 1; break;`). -/
def GzrdSkipEofArmVC (strict : Bool) (prog : Prog) (contracts : ContractEnv) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    Prop :=
  ∀ m os (gw gw1 : GzWitness) m1 os1 n, GzReadStepPre prog gEnv m0 os0 m os gw →
    GzrdSkipInv prog gEnv m0 os0 m os gw m1 os1 gw1 → gw1.gzBid = gw.gzBid →
    readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 →
    (∃ eof, readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "eof" = some eof ∧ eof ≠ 0) →
    readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0 →
    (strict = true → os1.readBudget.isSome = true) →
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
      (gzrdSkipIterK strict prog contracts gEnv m0 os0
        (fnEntryPost gzreadTU_fn_gz_skip (FrozenGzSkipPostCohSz prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
        { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m, os := os } n)
      { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m1, os := os1 } gzrdSkipEofBlk

theorem gzrd_skip_iter {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c1 c2 : CallContract} {m : Mem} {os : OSState} {gw gw1 : GzWitness}
    {m1 : Mem} {os1 : OSState} {n : Nat} {skip1 : Int}
    (hc1 : contracts "gz_skip_have" = some c1) (hsym1 : c1.sym = "gz_skip_have") (hret1 : c1.retTy = .void)
    (hpt1 : c1.paramTys = gzreadTU_fn_gz_skip_have.params.map (·.ty)) (hva1 : c1.variadic = false)
    (HC1 : GzSkipHavePre prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 0] →
      c1.pre m1 os1 [.ptr gw.gzBid 0] ∧ ∀ rv m2 os2, c1.post m1 os1 [.ptr gw.gzBid 0] rv m2 os2 →
        GzrdSkipHavePostV prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 0] rv m2 os2)
    (hc2 : contracts "gz_fetch" = some c2) (hsym2 : c2.sym = "gz_fetch") (hret2 : c2.retTy = .int .i32)
    (hpt2 : c2.paramTys = gzreadTU_fn_gz_fetch.params.map (·.ty)) (hva2 : c2.variadic = false)
    (HC2 : GzFetchPre prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 0] →
      c2.pre m1 os1 [.ptr gw.gzBid 0] ∧ ∀ rv m2 os2, c2.post m1 os1 [.ptr gw.gzBid 0] rv m2 os2 →
        Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 0] rv m2 os2)
    (HE : GzrdSkipEofArmVC strict prog contracts gEnv m0 os0)
    (hst0 : GzReadStepPre prog gEnv m0 os0 m os gw)
    (I : GzrdSkipInv prog gEnv m0 os0 m os gw m1 os1 gw1) (hgz : gw1.gzBid = gw.gzBid)
    (hsk : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some skip1) (hpos : 0 < skip1)
    (hmeas : strict = true → n = gzrdSkipMeasAt prog.tags m1 os1 gw.gzBid)
    (hbud : strict = true → os1.readBudget.isSome = true) :
    GzrdSkipIterVC strict prog contracts gEnv m0 os0
      (fnEntryPost gzreadTU_fn_gz_skip (FrozenGzSkipPostCohSz prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
      { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m, os := os } n
      { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m1, os := os1 } := by
  unfold GzrdSkipIterVC
  rw [vcStmtGen_ifStmt_some_mk]
  obtain ⟨xh, hxh, hlt, hsx⟩ := gzrd_haveStruct h I.1.2.1
  rw [hgz] at hxh hsx
  refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  by_cases hx0 : xh = 0
  · subst hx0
    refine vcBranch_int_eq_zero rfl ?_
    rw [vcStmtGen_ifStmt_some_mk]
    obtain ⟨eof, a, he, ha⟩ := gzrd_eofAvail I.1.2.1 I.1.2.2.1
    obtain ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _⟩ := I.1.2.1
    rw [hgz] at he ha hgz_blk hpath_f
    refine gzrd_eofCond h hgz_blk hpath_f he ha (fun hne ha0 => ?_) (fun hq => ?_)
    · subst ha0
      exact HE m os gw gw1 m1 os1 n hst0 I hgz hxh ⟨eof, he, hne⟩ ha hbud
    · have hne1 : ¬ (readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "eof" ≠ some 0 ∧
          readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0) := by
        rintro ⟨h1, h2⟩
        rcases hq with rfl | hq
        · exact h1 he
        · rw [ha] at h2; exact hq (Option.some.inj h2)
      have hfp : GzFetchPre prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 0] :=
        ⟨gw1, by rw [hgz], I.1, by rw [hgz]; exact hxh⟩
      exact gzrd_skip_fetchArm h hc2 hsym2 hret2 hpt2 hva2 (HC2 hfp).1 (HC2 hfp).2 hst0 I hgz hsk hpos hxh hne1
        hmeas hbud
  · have hne : BitVec.ofNat 32 xh ≠ 0 := fun hz => hx0 (by
      have := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; simpa using this)
    refine vcBranch_int_ne_zero hne ?_
    have hsp : GzSkipHavePre prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 0] := ⟨gw1, by rw [hgz], I.1⟩
    refine gzrd_skipHave_stmt h hc1 hsym1 hret1 hpt1 hva1 (HC1 hsp).1 (fun rv m2 os2 hpo => ?_)
    have V : GzrdSkipHavePostV prog gEnv m0 os0 m1 os1 [.ptr gw1.gzBid 0] rv m2 os2 := by
      rw [hgz]; exact (HC1 hsp).2 rv m2 os2 hpo
    obtain ⟨I2, hos, hdec⟩ := gzrd_skipInv_have hst0 I V
    obtain ⟨skip2, hsk2, hlt2⟩ := hdec xh skip1 (by rw [hgz]; exact hxh) (by rw [hgz]; exact hsk)
      (Nat.pos_of_ne_zero hx0) hpos
    have hnn2 := gzrd_skip_nonneg I2.1.2.1 hsk2
    rw [hgz] at hsk2
    show vcExprR prog zlibPointerConfig contracts gEnv
      (({ regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m2, os := os2 } : SymState).exitBlock 1 0)
      [] [] gzrdSkipCond _
    rw [gzrd_exitBlock1]
    refine gzrd_skip_afterBody h hst0 I2 hgz (fun hs => ?_)
    rw [hmeas hs, hos]
    exact gzrd_skipMeas_have hsk hsk2 hnn2 hlt2 (gzrd_skip_bound h hsk)

end Zlib.Proof.GzreadRd
