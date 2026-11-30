import Zlib.Proof.Gzread.Rd.Loop.Loop26

/-! # `gz_read` loop exit: the tail `if (len && state->eof) state->past = 1; return got;`, reduced to the
function post from the exit facts (`GzrdReadRetObl`) (`Zlib.Proof.GzreadRdLoop27`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- The post of `gz_read` from the exit facts, at the memory with the slot `n` freed. -/
def GzrdReadRetObl (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os (gw : GzWitness) (bb : BlockId) (boff : Int64) len bid mA m2 os2 gw2,
    GzrdReadEntry prog gEnv m0 os0 m os gw (.ptr bb boff) len bid mA m2 os2 gw2 →
    ∀ (gwX : GzWitness) (gotX lenX : BitVec 64) (boffX : Int64) (mX : Mem) (osX : OSState),
      GzrdReadExitFacts prog gEnv m0 os0 bb boff len bid m2 os2 gw2 mX osX gwX gotX lenX boffX →
      FrozenGzReadPostCohSH prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .ptr bb boff, .int .u64 len] (.int .u64 gotX)
        (mX.freeStack [bid]) osX

theorem gzrd_read_exit {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} (HR : GzrdReadRetObl prog gEnv m0 os0) :
    GzrdReadExitObl strict prog contracts gEnv m0 os0 := by
  intro m os gw bb boff len bid mA m2 os2 gw2 E gwX gotX lenX boffX errX mX osX HF
  have hown2 : ∀ b ∈ gw2.ownedList, (m2.blocks b).isSome = true := gzrd_own_isSome E.2.2.2.2.1
  have hgz2 : gw2.gzBid = gw.gzBid := E.2.2.2.2.2.1.1.2.2.1
  have hgzX : gwX.gzBid = gw.gzBid := HF.2.1.1.2.2.1.trans hgz2
  have RET : ∀ mY osY gwY, GzrdReadExitFacts prog gEnv m0 os0 bb boff len bid m2 os2 gw2 mY osY gwY gotX lenX boffX →
      vcStmtListGen strict prog zlibPointerConfig contracts gEnv gzrdLenTy
        (gzrdKBlk5 (fnEntryPost gzreadTU_fn_gz_read (FrozenGzReadPostCohSH prog gEnv m0 os0) m os
          [.ptr gw.gzBid 0, .ptr bb boff, .int .u64 len]))
        { regs := gzrdReadRegs gw.gzBid (.ptr bb boffX) lenX (.int .u64 gotX) (.int .i32 errX),
          stack := [("n", bid, .int .u32)], mem := mY, os := osY } [.returnStmt (some (CExpr.var "got"))] := by
    intro mY osY gwY HY
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
    unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    refine vcReturn_int (k := .u64) (k1 := .u64) rfl ?_
    have hv : Sem.ofIntCast .u64 (valIntNum .u64 gotX) = .int .u64 gotX := by
      simp [Sem.ofIntCast, valIntNum, IntKind.signed, IntKind.bits]
    rw [hv]
    exact HR m os gw bb boff len bid mA m2 os2 gw2 E gwY gotX lenX boffX mY osY HY
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk]
  unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  by_cases hl : lenX = 0
  · subst hl
    exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (RET mX osX gwX HF))
  refine vcBranch_int_ne_zero hl ?_
  have S := HF.1
  obtain ⟨size, how, eof, a, _, _, he, _⟩ := gzrd_readFields S.2.1 S.2.2.1
  obtain ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _⟩ := S.2.1
  rw [hgzX] at hgz_blk hpath_f he
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨he1, he2, herv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl he
  have hsat0 := gzState_to_structAt_empty h hgz_blk hpath_f
  have hsat := hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _) herv
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "eof" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  by_cases h0 : eof = 0
  · subst h0
    exact vcBranch_int_eq_zero (by decide) (vcBranch_int_eq_zero rfl (RET mX osX gwX HF))
  have hne : BitVec.ofInt IntKind.i32.bits eof ≠ 0 := fun hz => h0 (by
    have := congrArg BitVec.toInt hz
    change (BitVec.ofInt 32 eof).toInt = (0 : BitVec 32).toInt at this
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at this; simpa using this)
  refine vcBranch_int_ne_zero hne (vcBranch_int_ne_zero (by decide) ?_)
  rw [vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_arrow_gzState h rfl (by decide)
    (by gz_schema_field_tac : gzStateSchema.field? "past" = some _) (by decide) ?_
  rw [vcExprR_lit_mk]
  refine gzState_vc_write hsat0
    (StructSchema.field?_mem (by gz_schema_field_tac : gzStateSchema.field? "past" = some _)).1
    rfl rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_i32 ⟨vst_int _, fun mC _ hsatC hmutC => ?_⟩
  try dsimp only
  have heff0 : OSLocalEffect mX mX osX osX (gzrdPastMr gw.gzBid) (fun _ => False) (fun _ => False) (fun _ => False) :=
    OSLocalEffect.refl_mr mX osX _
  have heffC := OSLocalEffect.step_range_mem heff0 hmutC (Option.isSome_iff_exists.mpr hsat0.blk_some) (.head _)
    (by change 92 ≤ 0 + 92; omega) (by change 0 + 92 + 4 ≤ 96; omega)
  have hpastC : readIntField? prog.tags mC (.ptr gw.gzBid 0) "gz_state" "past" = some 1 :=
    hsatC.readIntField?_i32 rfl (by gz_schema_field_tac) (by vc_field_vals_tac) (by decide)
  rw [← hgzX] at heffC hpastC
  obtain ⟨F, hpos, hhave, hskE⟩ := gzrd_pastWrite_step h S heffC hpastC
  exact RET mC osX gwX (gzrd_exit_step hown2 HF F (gzrd_stepPre_of_post F.1) (fun rb h => ⟨rb, h, Nat.le_refl _⟩) id
    (fun hi => GzStateInvBase.tighten hi F.1.2.2.2.2.1 hpos hhave) hskE hhave)

end Zlib.Proof.GzreadRd
