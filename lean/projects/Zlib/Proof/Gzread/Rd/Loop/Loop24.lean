import Zlib.Proof.Gzread.Rd.Loop.Loop23

/-! # `gz_read` loop: the `gz_fetch` arm
`{ if (gz_fetch(state) == -1 && state->x.have == 0) err = -1; continue; }` (`Zlib.Proof.GzreadRdLoop24`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_pos_exists {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw) :
    ∃ x, readIntField? tags m (.ptr gw.gzBid 0) "gzFile_s" "pos" = some x := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, xPos, _, _, _, _, _, _, _, _, _, _, _, _, f13, _⟩ := hinv
  exact ⟨xPos, f13⟩

theorem gzrd_exitBlockR {R : RegEnv} {stk : Env} {m : Mem} {os : OSState} {L S : Nat}
    (hl : L = R.length) (hs : S = stk.length) :
    ({ regs := R, stack := stk, mem := m, os := os } : SymState).exitBlock L S =
      { regs := R, stack := stk, mem := m, os := os } := by
  subst hl hs; simp [SymState.exitBlock]

/-- A `continue` out of the body. -/
theorem gzrd_continue_next {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {contracts : ContractEnv} (HX : GzrdReadExitObl strict prog contracts gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {bb : BlockId} {boff : Int64} {len : BitVec 64} {bid : BlockId}
    {mA m2 : Mem} {os2 : OSState} {gw2 : GzWitness}
    (E : GzrdReadEntry prog gEnv m0 os0 m os gw (.ptr bb boff) len bid mA m2 os2 gw2) {n : Nat}
    {gwX : GzWitness} {gotX lenX : BitVec 64} {boffX : Int64} {errX : BitVec 32} {mX : Mem} {osX : OSState}
    (HN : lenX ≠ 0 → errX = 0 →
      GzrdReadHead prog gEnv m0 os0 bb boff len bid m2 os2 gw2 mX osX gwX gotX lenX boffX ∧
      (strict = true → gzrdReadMeas prog
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boffX) lenX (.int .u64 gotX) (.int .i32 0),
          stack := [("n", bid, .int .u32)], mem := mX, os := osX } < n))
    (HF : (lenX = 0 ∨ errX ≠ 0) →
      GzrdReadExitFacts prog gEnv m0 os0 bb boff len bid m2 os2 gw2 mX osX gwX gotX lenX boffX) :
    (gzrdBlk51 (gzrdReadLoopK strict prog contracts gEnv (gzrdReadInv strict prog gEnv m0 os0) (gzrdReadMeas prog)
        (gzrdKBlk5 (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCohSH prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0, .ptr bb boff, .int .u64 len]))
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boff) len (.int .u64 0) (.int .i32 0),
          stack := [("n", bid, .int .u32)], mem := m2, os := os2 } n)).onContinue
      { regs := gzrdReadRegs gw.gzBid (.ptr bb boffX) lenX (.int .u64 gotX) (.int .i32 errX),
        stack := [("n", bid, .int .u32)], mem := mX, os := osX } := by
  dsimp only [gzrdBlk51]
  rw [gzrd_exitBlock51]
  exact (gzrd_read_next HX E HN HF).2

theorem gzrd_read_fetchArm {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {c2 : CallContract}
    (hc2 : contracts "gz_fetch" = some c2) (hsym2 : c2.sym = "gz_fetch") (hret2 : c2.retTy = .int .i32)
    (hpt2 : c2.paramTys = gzreadTU_fn_gz_fetch.params.map (·.ty)) (hva2 : c2.variadic = false)
    (HC2 : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → GzFetchPre prog gEnv m0 os0 mS osS args →
      c2.pre mS osS args ∧ ∀ rv m'' os'', c2.post mS osS args rv m'' os'' →
        Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0 mS osS args rv m'' os'')
    (HX : GzrdReadExitObl strict prog contracts gEnv m0 os0) :
    GzrdArmObl strict prog contracts gEnv m0 os0
      (fun mR gw1 _ => GzrdNoData prog.tags mR gw1.gzBid) (gzrdFetchArm :: gzrdAcct) := by
  intro m os gw bb boff len bid mA m2 os2 gw2 E hbud n gw1 got lenC boffC m1 os1 hn mR r hHR hmut _ _ hpos hgz hND
  have hown2 : ∀ b ∈ gw2.ownedList, (m2.blocks b).isSome = true := gzrd_own_isSome E.2.2.2.2.1
  have hb1 : strict = true → os1.readBudget.isSome = true := fun hs =>
    hHR.2.2.2.1 (E.2.2.2.2.2.2.2.2.1 (hbud hs))
  have hgzne : gw1.gzBid ≠ bid := by
    obtain ⟨sblk, hsb, _, hsk, _⟩ := hHR.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨blk, h1, h2, _⟩ := hHR.1.2.1.owned_heap gw1.gzBid (by simp [GzWitness.ownedList])
    exact gzrd_ne_of_stack h1 hsb hsk (by rw [h2]; decide)
  have hph1 : 1 ≤ gzrdReadPhase prog.tags m1 gw.gzBid := by
    rw [← hgz, ← gzrdReadPhase_congr (hmut.2.1 _ hgzne)]; exact gzrdReadPhase_pos hND
  have hfp : GzFetchPre prog gEnv m0 os0 mR os1 [.ptr gw.gzBid 0] := ⟨gw1, by rw [hgz], hHR.1, hND.1⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk,
    vcExprR_logAnd_mk, vcExprR_binary_mk]
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_fetch ?_
  simp only [CTy.unqual]; rw [hc2]
  refine ⟨hsym2, by rw [hret2]; rfl, by rw [hpt2], by rw [hva2]; rfl, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hpt2, hva2, gzrd_coerceCallArgs_fetch]
  dsimp only
  refine ⟨(HC2 _ _ _ hb1 hfp).1, fun rv m3 os3 hpo => ?_⟩
  obtain ⟨r', gw3, rfl, W, F⟩ := (HC2 _ _ _ hb1 hfp).2 rv m3 os3 hpo gw1 (by rw [hgz]) hHR.1
  have hgz3 : gw3.gzBid = gw.gzBid := F.1.2.2.1.trans hgz
  have hst3 := gzrd_stepPre_of_post F.1
  obtain ⟨x, hx⟩ := gzrd_pos_exists hHR.1.2.1
  have hxle : x ≤ 2 ^ 63 - 1 := by
    have := hpos x (by rw [← hgz]; exact hx); omega
  have hrel3 : GzStateInv prog.tags gEnv m2 gw2 → GzStateInv prog.tags gEnv m3 gw3 ∨
      readIntField? prog.tags m3 (.ptr gw3.gzBid 0) "gzFile_s" "pos" = some (2 ^ 63 - 1) := fun _ => by
    by_cases hlt : x < 2 ^ 63 - 1
    · exact Or.inl (W.2.2.2.1 x hx hlt)
    · right; rw [W.2.1, hx]; congr 1; omega
  have H3 := gzrd_head_step hown2 hHR F hst3 W.2.2.2.2.2.1 W.2.2.2.2.2.2.1 hrel3
    (W.2.2.1.trans hHR.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have MEAS : (gzrdReadPhase prog.tags m3 gw.gzBid = 0 ∨
      ∀ rb, os1.readBudget = some rb → ∃ rb', os3.readBudget = some rb' ∧ rb' < rb) → strict = true →
      gzrdReadMeas prog
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boffC) lenC (.int .u64 got) (.int .i32 0),
          stack := [("n", bid, .int .u32)], mem := m3, os := os3 } < n := by
    intro hc hs
    rw [hn hs, gzrdReadMeas_eq, gzrdReadMeas_eq]
    obtain ⟨rb, hrb⟩ := Option.isSome_iff_exists.mp (hb1 hs)
    obtain ⟨rb', hrb', hle'⟩ := W.2.2.2.2.2.1 rb hrb
    rw [hrb, hrb']
    dsimp only [Option.getD]
    refine gzrdReadMeasN_lt (gzrdReadPhase_le _ _ _) hle' ?_
    rcases hc with h0 | hlt
    · exact Or.inl ⟨h0, hph1⟩
    · obtain ⟨rb'', h2, hlt'⟩ := hlt rb hrb; rw [hrb'] at h2; cases h2; exact Or.inr hlt'
  have hlen0 : lenC ≠ 0 := fun h0 => by have := hHR.2.2.2.2.2.2.1; rw [h0] at this; exact absurd this (by decide)
  have CONT0 : (gzrdReadPhase prog.tags m3 gw.gzBid = 0 ∨
      ∀ rb, os1.readBudget = some rb → ∃ rb', os3.readBudget = some rb' ∧ rb' < rb) →
      (gzrdBlk51 (gzrdReadLoopK strict prog contracts gEnv (gzrdReadInv strict prog gEnv m0 os0) (gzrdReadMeas prog)
        (gzrdKBlk5 (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCohSH prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0, .ptr bb boff, .int .u64 len]))
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boff) len (.int .u64 0) (.int .i32 0),
          stack := [("n", bid, .int .u32)], mem := m2, os := os2 } n)).onContinue
      { regs := gzrdReadRegs gw.gzBid (.ptr bb boffC) lenC (.int .u64 got) (.int .i32 0),
        stack := [("n", bid, .int .u32)], mem := m3, os := os3 } := fun hc =>
    gzrd_continue_next HX E (fun _ _ => ⟨H3, MEAS hc⟩) (fun hq => by
      rcases hq with h0 | h0
      · exact absurd h0 hlen0
      · exact absurd rfl h0)
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  rw [hret2]
  refine vcBinary_i32_eq (a' := r') (ha := ⟨rfl⟩) ?_
  obtain ⟨xh3, hxh3, hlt3, hsx3⟩ := gzrd_haveStruct h hst3.2.1
  have hxh3' := hxh3
  rw [hgz3] at hxh3 hsx3
  have hph0 : xh3 ≠ 0 → gzrdReadPhase prog.tags m3 gw.gzBid = 0 := fun h0 =>
    gzrdReadPhase_zero (Or.inl (by rw [hxh3]; exact fun he => h0 (Option.some.inj he)))
  by_cases hr : r'.toInt = -1
  · have hr' : r' = BitVec.ofInt 32 (-1) := BitVec.eq_of_toInt_eq (by rw [hr]; decide)
    subst hr'
    refine vcBranch_int_ne_zero (by simp; decide) ?_
    rw [vcExprR_binary_mk]
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx3 (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) hlt3 (by decide) rfl ?_
    by_cases h0 : xh3 = 0
    · subst h0
      refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
      rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
      dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
      rw [vcDiscardAssignVarCont_some]
      refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
      refine ⟨List.not_mem_nil, rfl, ?_⟩
      dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
      rw [vcDiscardAssignStepCont_some]
      refine ⟨rfl, ?_⟩
      dsimp only [Sem.assignOpToBin?]
      refine vcCast_int (k := .i32) rfl ⟨⟨_, rfl⟩, vcBindVal_int_intro ?_⟩
      dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
      rw [vcStmtListGen_singleton_mk, vcStmtGen_continueStmt_mk]
      dsimp only
      rw [gzrd_exitBlockR]
      · exact gzrd_continue_next HX E (fun _ he => absurd he (by simp only [valIntNum, IntKind.bits, IntKind.signed]; decide)) (fun _ =>
          gzrd_exit_of_head H3 (gzrd_tight_of_have0 hst3 hrel3 hxh3'))
      · rfl
      · rfl
    · have hcmp : Sem.cmpOrd .eq (xh3 : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, h0]
      rw [hcmp]
      refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
      rw [vcStmtListGen_singleton_mk, vcStmtGen_continueStmt_mk]
      dsimp only
      rw [gzrd_exitBlockR rfl rfl]
      exact CONT0 (Or.inl (hph0 h0))
  · have hr0 : r'.toInt = 0 := W.1.resolve_right hr
    have hm1' : (BitVec.ofInt 32 (-Int.ofNat 1)).toInt = -1 := by decide
    refine vcBranch_int_eq_zero (by
      split
      · rename_i hc; exact absurd ((of_decide_eq_true hc).trans hm1') hr
      · rfl) (vcBranch_int_eq_zero rfl ?_)
    rw [vcStmtListGen_singleton_mk, vcStmtGen_continueStmt_mk]
    dsimp only
    rw [gzrd_exitBlockR rfl rfl]
    refine CONT0 ?_
    by_cases h0 : xh3 = 0
    · subst h0
      rcases W.2.2.2.2.1 hND.1 hr0 hxh3' with ⟨⟨e, he, hne⟩, hav⟩ | hB
      · left; refine gzrdReadPhase_zero (Or.inr ⟨?_, ?_⟩)
        · rw [← hgz3, he]; exact fun hc => hne (Option.some.inj hc)
        · rw [← hgz3]; exact hav
      · exact Or.inr hB
    · exact Or.inl (hph0 h0)

end Zlib.Proof.GzreadRd
