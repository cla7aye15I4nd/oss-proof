import Zlib.Proof.Gzread.Fetch.ArmT
import Zlib.Proof.Gzread.Fetch.Cond

/-! # `gz_fetch`: the loop condition after an arm that falls out of the `switch` (back edge / exit)
(`Zlib.Proof.GzreadFetchBack`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzr_fetch_m2facts {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (h : GzStateInvBase tP cX cI tags gEnv m gw)
    (hmd : readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247) :
    (∃ hv, readNatField? tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some hv) ∧
    (∃ eof, readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "eof" = some eof) ∧
    (∃ a, readNatField? tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a) := by
  rcases h with ⟨_, _, _, _, mode, _, size, _, _, _, _, _, _, _, _, xHave, _,
    f1, _, f3, _, _, _, _, _, _, _, _, f12, _, _, _, _, _, _, _, _, _, _, _, hmr, _, hsz0, hread, _⟩
  rw [hmd] at f1; cases f1
  obtain ⟨_, _, _, eof, _, _, _, j4, _⟩ := hmr rfl
  refine ⟨⟨xHave, f12⟩, ⟨eof, j4⟩, ?_⟩
  rcases Nat.eq_zero_or_pos size with h0 | h0
  · subst h0; obtain ⟨_, _, _, _, _, ha, _⟩ := hsz0 rfl; exact ⟨0, ha⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, a, _, ha, _⟩, _⟩ := hread ⟨h0, rfl⟩
    exact ⟨a, ha⟩

/-- After an arm falls out of the `switch` at `(m2, os2)` with the loop invariant re-established for `gw2`:
the loop condition, the exit `return 0` (coherent post), and the back edge `X` when the loop continues. -/
theorem gzr_fetch_backedge {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (_h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {s0 : SymState} {n : Nat} {m : Mem} {os : OSState} {gw gw2 : GzWitness} {room : Val} {m2 : Mem} {os2 : OSState}
    (hstep0 : GzReadStepPre prog gEnv m0 os0 m os gw)
    (I : GzrFetchInv prog gEnv m0 os0 m os gw m2 os2 gw2) (hgz : gw2.gzBid = gw.gzBid)
    (hinvT : ∀ xPos, readIntField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some xPos →
      xPos < 2 ^ 63 - 1 → GzStateInv prog.tags gEnv m2 gw2)
    (HX : readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0 →
      if strict then meas { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m2, os := os2 } < n ∧
          inv s0 (meas { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m2, os := os2 })
            { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m2, os := os2 }
        else inv s0 0 { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m2, os := os2 }) :
    (gzrFetchLoopK strict prog contracts gEnv inv meas
      (gzLoadKBlk (fnEntryPost gzreadTU_fn_gz_fetch (FrozenGzFetchPostCoh prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) 1)
      s0 n).normal { regs := gzrFetchRegs gw.gzBid room, stack := [], mem := m2, os := os2 } := by
  have hI := hstep0.1.1
  have S2 := I.1
  have hmd2 := S2.2.2.1
  rw [hgz] at hmd2
  obtain ⟨⟨hv, hhv⟩, ⟨eof, heof⟩, ⟨a, hai⟩⟩ := gzr_fetch_m2facts S2.2.1 S2.2.2.1
  rw [hgz] at hhv heof hai
  obtain ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩ := S2.2.1.2.1
  obtain ⟨plen, _, _, hpath⟩ := S2.2.1.2.2.1
  rw [hgz] at hgzb hpath
  have hrw : HeapRwBlock m2 gw.gzBid 248 8 := ⟨gzb, hgzb, hgzk, hgzp, hgzs, hgza⟩
  have hFL := hI.base.prog_tags_eq ▸ gzFileLayoutOK
  have hfs0 : StructAt prog.tags m2 gw.gzBid 0 gzFileSchema true FieldVals.empty :=
    HeapRwBlock.to_structAt_of_aligned hFL (hrw.mono (by decide) (by decide))
      (fun _ hb => isAligned_8_of_readField?_gz_path hI hb hpath)
  obtain ⟨hhv32, hrdv⟩ := readVal_u32_of_readNatField?_schema hFL rfl
    (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) rfl hhv
  have hfs := hfs0.withField (by gz_schema_field_tac : gzFileSchema.field? "have" = some _) hrdv
  obtain ⟨he1, he2, hrde⟩ := readVal_i32_of_readIntField?_schema (gzStateLayoutOK_of_init hI) rfl
    (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _) rfl heof
  have hsat := (gzState_to_structAt_empty hI hrw hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _) hrde
  have ha32 : a < 2 ^ 32 := readNatField?_u32_lt (zStreamLayoutOK_of_init hI) rfl (by gz_schema_field_tac) rfl hai
  have h136 : Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)) = 136 := by decide
  have hav : readField? prog.tags m2 (.ptr gw.gzBid (Int64.ofInt ((0 : Int64).toInt + ((136 : Nat) : Int)))) "z_stream_s"
      "avail_in" = some (.int .u32 (BitVec.ofNat 32 a)) := by
    rw [h136]; exact readField?_u32_of_readNat (zStreamLayoutOK_of_init hI) rfl (by gz_schema_field_tac) rfl hai
  show vcExprR _ _ _ _ _ _ _ _ _
  refine vcExprR_mono (fun v _ s3 _ _ ⟨hv', hs3⟩ => ?_)
    (gzr_fetchCond_pure (contracts := contracts) (os := os2) (room := room) hI hfs (by simp [FieldVals.set]; rfl) hhv32
      hsat (by simp [FieldVals.set]) he1 he2 hav ha32)
  subst hv' hs3
  by_cases hP : (decide (hv = 0) && (decide (eof = 0) || decide (a ≠ 0))) = true
  · rw [hP]
    refine vcBranch_int_ne_zero (by decide) ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
    obtain ⟨hc1, _⟩ := hP
    subst hc1
    exact HX hhv
  · rw [Bool.eq_false_iff.mpr hP]
    refine vcBranch_int_eq_zero (by decide) ?_
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
    refine vcReturn_i32 ?_
    simp only [SymState.exitFn_of_stack_nil]
    refine gzr_fetchPostCoh_of_inv hstep0 I (Or.inl (by decide)) hinvT (fun _ _ h2 => Or.inl ?_)
    rw [hgz] at h2
    rw [hhv] at h2; cases h2
    simp only [decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or] at hP
    obtain ⟨hP1, hP2⟩ := hP
    have hP2' : a = 0 := Classical.byContradiction hP2
    subst hP2'
    rw [hgz]
    exact ⟨⟨eof, heof, hP1⟩, hai⟩

end Zlib.Proof.Gzread
