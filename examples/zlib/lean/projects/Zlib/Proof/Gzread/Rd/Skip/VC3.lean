import Zlib.Proof.Gzread.Rd.Skip.VC2
import Zlib.Proof.Gzread.Look.VC.VC7

/-! # `gz_skip`: the `gz_fetch` arm `if (gz_fetch(state) == -1 && state->x.have == 0) return -1;`
(`Zlib.Proof.GzreadRdSkipVC3`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- `state->x.have` as a `gzFile_s` struct view. -/
theorem gzrd_haveStruct {tP cX cI : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI prog.tags gEnv m gw) :
    ∃ xHave, readNatField? prog.tags m (.ptr gw.gzBid 0) "gzFile_s" "have" = some xHave ∧ xHave < 2 ^ 32 ∧
      StructAt prog.tags m gw.gzBid 0 gzFileSchema true (FieldVals.empty.set "have" (.int .u32 (BitVec.ofNat 32 xHave))) := by
  obtain ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, _, _, _, _, _, _, xHave, _, _, _, _, _, _, _, _, _, _, _, _,
    f12, _⟩ := hinv
  have hok_x := gzFileLayoutOK_of_init h
  have hsat0 := gzState_to_structAt_empty h hgz_blk hpath_f
  refine ⟨xHave, f12, readNatField?_u32_lt hok_x rfl (by gz_schema_field_tac) rfl f12, ?_⟩
  exact (by simpa using gzState_x_member hsat0 hok_x : StructAt prog.tags m gw.gzBid 0 gzFileSchema true FieldVals.empty).withField
    (by gz_schema_field_tac) (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl f12).2

/-- Measure decrease over a `gz_fetch` back edge. -/
theorem gzrd_skipMeas_fetchW {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {r : BitVec 32} {gw2 : GzWitness} {m2 : Mem} {os2 : OSState}
    {s : Int} (W : Zlib.Proof.Gzread.GzrFetchPostW prog gEnv m0 os0 m1 os1 gw1 r gw2 m2 os2)
    (hgz : gw2.gzBid = gw1.gzBid)
    (hsk : readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "skip" = some s) (hb : 0 ≤ s ∧ s < 2 ^ 63)
    (hh1 : readNatField? prog.tags m1 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some 0)
    (hne1 : ¬ (readIntField? prog.tags m1 (.ptr gw1.gzBid 0) "gz_state" "eof" ≠ some 0 ∧
      readNatField? prog.tags m1 (.ptr gw1.gzBid 136) "z_stream_s" "avail_in" = some 0))
    (hbud : os1.readBudget.isSome = true)
    (hcase : r.toInt = 0 ∨ readNatField? prog.tags m2 (.ptr gw1.gzBid 0) "gzFile_s" "have" ≠ some 0) :
    gzrdSkipMeasAt prog.tags m2 os2 gw1.gzBid < gzrdSkipMeasAt prog.tags m1 os1 gw1.gzBid := by
  obtain ⟨_, _, hskE, _, hhv, hb1, _, _⟩ := W
  rw [hgz] at hskE hhv
  have hf1 : gzrdSkipFlag prog.tags m1 gw1.gzBid = 1 := by
    unfold gzrdSkipFlag; split
    · rfl
    · rename_i hc; exact absurd ⟨hh1, hne1⟩ hc
  obtain ⟨rb, hrb⟩ := Option.isSome_iff_exists.mp hbud
  obtain ⟨rb', hrb', hle⟩ := hb1 rb hrb
  refine gzrd_skipMeas_fetch hsk (hskE.trans hsk) hb hf1 ?_
  rw [hrb, hrb']
  dsimp only [Option.getD]
  by_cases hh2 : readNatField? prog.tags m2 (.ptr gw1.gzBid 0) "gzFile_s" "have" = some 0
  · have hr0 : r.toInt = 0 := hcase.resolve_right (fun h => h hh2)
    rcases hhv hh1 hr0 hh2 with ⟨⟨e, he, hne⟩, hav⟩ | hB
    · refine Or.inr ⟨hle, ?_⟩
      unfold gzrdSkipFlag
      split
      · rename_i hc
        exact absurd ⟨by rw [he]; exact fun hc => hne (Option.some.inj hc), hav⟩ hc.2
      · rfl
    · obtain ⟨rb2, h2, hlt⟩ := hB rb hrb
      rw [hrb'] at h2; cases h2
      exact Or.inl hlt
  · refine Or.inr ⟨hle, ?_⟩
    unfold gzrdSkipFlag
    split
    · rename_i hc; exact absurd hc.1 hh2
    · rfl

theorem gzrd_coerceCallArgs_fetch {m : Mem} (gz : BlockId) {t1 : CTy} :
    Sem.coerceCallArgs m (gzreadTU_fn_gz_fetch.params.map (·.ty)) false [(.ptr gz 0, t1)] = some [.ptr gz 0] := by
  simp [gzreadTU_fn_gz_fetch, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, guard]

/-- The `gz_fetch` arm (reached with `x.have = 0` and not `eof ∧ avail_in = 0`). -/
theorem gzrd_skip_fetchArm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {m : Mem} {os : OSState} {gw gw1 : GzWitness}
    {m1 : Mem} {os1 : OSState} {n : Nat} {skip1 : Int}
    (hc : contracts "gz_fetch" = some c) (hsym : c.sym = "gz_fetch") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_fetch.params.map (·.ty)) (hva : c.variadic = false)
    (hpre : c.pre m1 os1 [.ptr gw.gzBid 0])
    (hpost : ∀ rv m2 os2, c.post m1 os1 [.ptr gw.gzBid 0] rv m2 os2 →
      Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 0] rv m2 os2)
    (hst0 : GzReadStepPre prog gEnv m0 os0 m os gw)
    (I : GzrdSkipInv prog gEnv m0 os0 m os gw m1 os1 gw1) (hgz : gw1.gzBid = gw.gzBid)
    (hsk : readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some skip1) (hpos : 0 < skip1)
    (hh1 : readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gzFile_s" "have" = some 0)
    (hne1 : ¬ (readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "eof" ≠ some 0 ∧
      readNatField? prog.tags m1 (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some 0))
    (hmeas : strict = true → n = gzrdSkipMeasAt prog.tags m1 os1 gw.gzBid)
    (hbud : strict = true → os1.readBudget.isSome = true) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32)
      (gzrdSkipIterK strict prog contracts gEnv m0 os0
        (fnEntryPost gzreadTU_fn_gz_skip (FrozenGzSkipPostCohSz prog gEnv m0 os0) m os [.ptr gw.gzBid 0])
        { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m, os := os } n)
      { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m1, os := os1 } gzrdSkipFetchBlk := by
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk,
    vcExprR_binary_mk]
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_fetch ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, by rw [hret]; rfl, by rw [hpt], by rw [hva]; rfl, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hpt, hva, gzrd_coerceCallArgs_fetch]
  dsimp only
  refine ⟨hpre, fun rv m2 os2 hpo => ?_⟩
  have H : Zlib.Proof.Gzread.FrozenGzFetchPostCoh prog gEnv m0 os0 m1 os1 [.ptr gw1.gzBid 0] rv m2 os2 := by
    rw [hgz]; exact hpost rv m2 os2 hpo
  obtain ⟨r, gw2, rfl, W, I2⟩ := gzrd_skipInv_fetch hst0 I (by rw [hgz]; exact hsk) hpos H
  have hgz2 : gw2.gzBid = gw.gzBid := I2.2.1.1.2.2.1
  have hgz21 : gw2.gzBid = gw1.gzBid := hgz2.trans hgz.symm
  have hmeasW : (r.toInt = 0 ∨ readNatField? prog.tags m2 (.ptr gw.gzBid 0) "gzFile_s" "have" ≠ some 0) →
      strict = true → gzrdSkipMeasAt prog.tags m2 os2 gw.gzBid < n := by
    intro hcase hs
    rw [hmeas hs]
    have hlt := gzrd_skipMeas_fetchW W hgz21 (by rw [hgz]; exact hsk)
      ⟨gzrd_skip_nonneg I.1.2.1 (by rw [hgz]; exact hsk), gzrd_skip_bound h hsk⟩
      (by rw [hgz]; exact hh1) (by rw [hgz]; exact hne1) (hbud hs) (by rw [hgz]; exact hcase)
    rw [hgz] at hlt; exact hlt
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  rw [hret]
  refine vcBinary_i32_eq (a' := r) (ha := ⟨rfl⟩) ?_
  have hm1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
  by_cases hr : r.toInt = -1
  · have hr' : r = BitVec.ofInt 32 (-1) := BitVec.eq_of_toInt_eq (by rw [hr]; decide)
    subst hr'
    refine vcBranch_int_ne_zero (by simp; decide) ?_
    rw [vcExprR_binary_mk]
    obtain ⟨xh2, hxh2, hlt2, hsx2⟩ := gzrd_haveStruct h I2.1.2.1
    rw [hgz2] at hxh2 hsx2
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx2 (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) hlt2 (by decide) rfl ?_
    by_cases h0 : xh2 = 0
    · subst h0
      refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
      rw [vcStmtGen_returnStmt_some_mk]
      refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
      simp only [SymState.exitFn_of_stack_nil]
      exact gzrd_skipPostSz_of_inv hst0 I2 (Or.inr (by decide)) (fun h => absurd h (by decide)) (fun _ => hxh2)
    · have hcmp : Sem.cmpOrd .eq (xh2 : Int) ((0 : Nat) : Int) = false := by
        simp [Sem.cmpOrd, h0]
      rw [hcmp]
      refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
      show vcExprR prog zlibPointerConfig contracts gEnv
        ((({ regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m2, os := os2 } : SymState).exitBlock 1 0).exitBlock 1 0)
        [] [] gzrdSkipCond _
      rw [gzrd_exitBlock1, gzrd_exitBlock1]
      exact gzrd_skip_afterBody h hst0 I2 hgz2
        (hmeasW (Or.inr (by rw [hxh2]; exact fun he => h0 (Option.some.inj he))))
  · have hr0 : r.toInt = 0 := W.1.resolve_right hr
    have hm1' : (BitVec.ofInt 32 (-Int.ofNat 1)).toInt = -1 := by decide
    refine vcBranch_int_eq_zero (by
      split
      · rename_i hc; exact absurd ((of_decide_eq_true hc).trans hm1') hr
      · rfl) (vcBranch_int_eq_zero rfl ?_)
    show vcExprR prog zlibPointerConfig contracts gEnv
      ((({ regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m2, os := os2 } : SymState).exitBlock 1 0).exitBlock 1 0)
      [] [] gzrdSkipCond _
    rw [gzrd_exitBlock1, gzrd_exitBlock1]
    exact gzrd_skip_afterBody h hst0 I2 hgz2 (hmeasW (Or.inl hr0))

end Zlib.Proof.GzreadRd
