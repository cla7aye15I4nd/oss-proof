import Zlib.Proof.Gzread.Fetch.VC2
import Zlib.Proof.Gzread.Look.VC.VC7
import Zlib.Proof.Gzread.Look.VC.VC23

/-! # `gz_fetch`: the loop condition `state->x.have == 0 && (!state->eof || strm->avail_in)` evaluates
purely (`Zlib.Proof.GzreadFetchCond`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzrFetchCond : CExpr :=
  (CExpr.binary BinOp.eq (((CExpr.var "state").arrow "x").member "have") (CExpr.lit 0)).logAnd
    ((CExpr.unary UnOp.logNot ((CExpr.var "state").arrow "eof")).logOr ((CExpr.var "strm").arrow "avail_in")).paren

theorem gzr_fetchCond_pure {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {m : Mem} {os : OSState} {gz : BlockId} {room : Val} {vals fvals : FieldVals}
    {hv a : Nat} {eof : Int}
    (hfs : StructAt prog.tags m gz 0 gzFileSchema true fvals) (hvh : fvals "have" = some (.int .u32 (BitVec.ofNat 32 hv)))
    (hhv : hv < 2 ^ 32)
    (hsat : StructAt prog.tags m gz 0 gzStateSchema true vals) (hve : vals "eof" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits eof)))
    (he1 : -2 ^ 31 ≤ eof) (he2 : eof < 2 ^ 31)
    (hav : readField? prog.tags m (.ptr gz (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_in" = some (.int .u32 (BitVec.ofNat 32 a))) (ha : a < 2 ^ 32) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := gzrFetchRegs gz room, stack := [], mem := m, os := os } [] []
      gzrFetchCond
      (gzPure { regs := gzrFetchRegs gz room, stack := [], mem := m, os := os }
        (decide (hv = 0) && (decide (eof = 0) || decide (a ≠ 0)))) := by
  refine gzL_pure_logAnd ?_ (fun _ => ?_)
  · unfold vcExprR
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hfs
      (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) (by decide) (fun _ hp => by cases hp) hvh ?_
    rw [vcExprR_lit_mk]
    refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) hhv (by decide) rfl ⟨?_, rfl⟩
    by_cases h0 : hv = 0 <;> simp [h0, Sem.cmpOrd]
  · rw [vcExprR_paren_mk, vcExprR_logOr_mk, vcExprR_unary_mk]
    gz_read h, hsat, "eof"
    rw [vcUnary_int_mk]
    refine ⟨trivial, ?_⟩
    dsimp only [vcUnBody]
    by_cases h0 : eof = 0
    · subst h0
      refine vcBranch_int_ne_zero (by decide) ⟨by simp, rfl⟩
    · have hne : BitVec.ofInt 32 eof ≠ 0 := fun hz => h0 (by
        have := congrArg BitVec.toInt hz
        rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at this; simpa using this)
      have hb : (BitVec.ofInt IntKind.i32.bits eof == 0) = false := beq_eq_false_iff_ne.mpr hne
      rw [hb]
      refine vcBranch_int_eq_zero rfl ?_
      refine vcExprR_arrow_readField?_schema (x := "strm") (fld := "avail_in") (stTag := "z_stream_s")
        (pty := gzLookStrmTy) (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := [])
        (b := gz) (off := Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int))) (v := .int .u32 (BitVec.ofNat 32 a))
        (zStreamLayoutOK_of_init h) rfl (hrf := hav) (hk := ?_)
      by_cases ha0 : a = 0
      · subst ha0
        refine vcBranch_int_eq_zero rfl ⟨by simp [h0], rfl⟩
      · have hna : BitVec.ofNat 32 a ≠ 0 := fun hz => ha0 (by
          have := congrArg BitVec.toNat hz
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this; simpa using this)
        refine vcBranch_int_ne_zero hna ⟨by simp [h0, ha0], rfl⟩

end Zlib.Proof.Gzread

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore

/-- The loop condition followed by the exit `return 0;`: on exit the coherent `gz_fetch` post holds;
on continuation the back-edge obligation `X` is required. -/
theorem gzr_fetch_afterCond {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {m : Mem} {os : OSState} {gw : GzWitness}
    {m2 : Mem} {os2 : OSState} {gw2 : GzWitness} {room : Val} {vals fvals : FieldVals} {hv a : Nat} {eof : Int} {X : Prop}
    (hstep0 : GzReadStepPre prog gEnv m0 os0 m os gw)
    (I : GzrFetchInv prog gEnv m0 os0 m os gw m2 os2 gw2) (hgz : gw2.gzBid = gw.gzBid)
    (hfs : StructAt prog.tags m2 gw.gzBid 0 gzFileSchema true fvals)
    (hvh : fvals "have" = some (.int .u32 (BitVec.ofNat 32 hv))) (hhv : hv < 2 ^ 32)
    (hsat : StructAt prog.tags m2 gw.gzBid 0 gzStateSchema true vals)
    (hve : vals "eof" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits eof)))
    (he1 : -2 ^ 31 ≤ eof) (he2 : eof < 2 ^ 31)
    (hav : readField? prog.tags m2 (.ptr gw.gzBid (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_in" = some (.int .u32 (BitVec.ofNat 32 a))) (ha : a < 2 ^ 32)
    (hfH : readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" "have" = some hv)
    (heF : readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "eof" = some eof)
    (haF : readNatField? prog.tags m2 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a)
    (hinvT : ∀ xPos, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
      xPos < 2 ^ 63 - 1 → GzStateInv prog.tags gEnv m2 gw2)
    (HX : (decide (hv = 0) && (decide (eof = 0) || decide (a ≠ 0))) = true → X) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m2, os := os2 }
      [] [] gzrFetchCond (fun vc _ s3 _ _ => vcBranch vc X
        (vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
          (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) 1)
          s3 [AnnStmt.returnStmt (some (.lit 0))])) := by
  refine vcExprR_mono (fun v _ s3 _ _ ⟨hv', hs3⟩ => ?_)
    (gzr_fetchCond_pure (contracts := contracts) (os := os2) (room := room) h hfs hvh hhv hsat hve he1 he2 hav ha)
  subst hv' hs3
  by_cases hP : (decide (hv = 0) && (decide (eof = 0) || decide (a ≠ 0))) = true
  · rw [hP]; exact vcBranch_int_ne_zero (by decide) (HX hP)
  · rw [Bool.eq_false_iff.mpr hP]
    refine vcBranch_int_eq_zero (by decide) ?_
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_i32 ?_
    simp only [SymState.exitFn_of_stack_nil]
    refine gzr_fetchPostCoh_of_inv hstep0 I (Or.inl (by decide)) hinvT (fun _ _ h2 => Or.inl ?_)
    rw [hgz] at h2
    rw [hfH] at h2; cases h2
    simp only [decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or] at hP
    obtain ⟨hP1, hP2⟩ := hP
    have hP2' : a = 0 := Classical.byContradiction hP2
    subst hP2'
    rw [hgz]
    exact ⟨⟨eof, heF, hP1⟩, haF⟩

end Zlib.Proof.Gzread
