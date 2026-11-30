import Zlib.Proof.Gzread.Rd.Skip.VC1

/-! # `gz_skip`: the loop condition `state->skip`, the final `return 0;`, and the `gz_skip_have` arm
(`Zlib.Proof.GzreadRdSkipVC2`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_exitBlock1 (gz : BlockId) (m : Mem) (os : OSState) :
    ({ regs := gzrdSkipRegs gz, stack := [], mem := m, os := os } : SymState).exitBlock 1 0 =
      { regs := gzrdSkipRegs gz, stack := [], mem := m, os := os } := by
  simp [SymState.exitBlock]

/-- `state->skip` as a loop condition. -/
theorem gzrd_skipCond {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {contracts : ContractEnv} {m : Mem} {os : OSState} {gz : BlockId} {skip : Int} {pv : Val}
    {P Q : SymState → Prop}
    (hblk : HeapRwBlock m gz 248 8) (hpath : readField? prog.tags m (.ptr gz 0) "gz_state" "path" = some pv)
    (hsk : readIntField? prog.tags m (.ptr gz 0) "gz_state" "skip" = some skip)
    (HP : skip ≠ 0 → P { regs := gzrdSkipRegs gz, stack := [], mem := m, os := os })
    (HQ : skip = 0 → Q { regs := gzrdSkipRegs gz, stack := [], mem := m, os := os }) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := gzrdSkipRegs gz, stack := [], mem := m, os := os } [] []
      gzrdSkipCond (fun vc _ s3 _ _ => vcBranch vc (P s3) (Q s3)) := by
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨hlo, hhi, hrv⟩ := readVal_i64_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hsk
  have hsat := (gzState_to_structAt_empty h hblk hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _) hrv
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  have hti : (BitVec.ofInt 64 skip).toInt = skip := bv64_ofInt_toInt_of_range hlo hhi
  by_cases h0 : skip = 0
  · subst h0
    exact vcBranch_int_eq_zero (by decide) (HQ rfl)
  · refine vcBranch_int_ne_zero (fun hz => h0 ?_) (HP h0)
    have := congrArg BitVec.toInt hz
    exact (hti.symm.trans this).trans (by decide)

/-- The final `return 0;` with the coherent post. -/
theorem gzrd_skipAfter_ret0 {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {contracts : ContractEnv} {m : Mem} {os : OSState} {gz : BlockId} {m3 : Mem} {os3 : OSState}
    (H : FrozenGzSkipPostCohSz prog gEnv m0 os0 m os [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 0)) m3 os3) :
    gzrdSkipAfter strict prog contracts gEnv
      (fnEntryPost gzreadTU_fn_gz_skip (FrozenGzSkipPostCohSz prog gEnv m0 os0) m os [.ptr gz 0])
      { regs := gzrdSkipRegs gz, stack := [], mem := m3, os := os3 } := by
  unfold gzrdSkipAfter
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
  refine vcReturn_i32 ?_
  simp only [SymState.exitFn_of_stack_nil]
  exact H

/-- The loop condition after a body iteration, from the invariant at the new state. -/
theorem gzrd_skip_afterBody {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {m : Mem} {os : OSState}
    {gw gw2 : GzWitness} {m2 : Mem} {os2 : OSState} {n : Nat}
    (hst0 : GzReadStepPre prog gEnv m0 os0 m os gw)
    (I : GzrdSkipInv prog gEnv m0 os0 m os gw m2 os2 gw2) (hgz : gw2.gzBid = gw.gzBid)
    (hmeas : strict = true → gzrdSkipMeasAt prog.tags m2 os2 gw.gzBid < n) :
    vcExprR prog zlibPointerConfig contracts gEnv { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m2, os := os2 }
      [] [] gzrdSkipCond (fun vc _ s3 _ _ => vcBranch vc
        (GzrdSkipBE strict prog gEnv m0 os0 { regs := gzrdSkipRegs gw.gzBid, stack := [], mem := m, os := os } n s3)
        (gzrdSkipAfter strict prog contracts gEnv
          (fnEntryPost gzreadTU_fn_gz_skip (FrozenGzSkipPostCohSz prog gEnv m0 os0) m os [.ptr gw.gzBid 0]) s3)) := by
  have hinv2 := I.1.2.1
  obtain ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, _, _, _, _, skip2, _, _, _, _, _, _, _, _, _, _, _, _,
    f10, _⟩ := hinv2
  have hnn := gzrd_skip_nonneg I.1.2.1 f10
  rw [hgz] at hgz_blk hpath_f f10
  refine gzrd_skipCond h hgz_blk hpath_f f10 (fun hne => ?_) (fun h0 => ?_)
  · exact gzrd_skipBE_of ⟨rfl, rfl, gw, gw2, rfl, hst0, I, skip2, f10, by omega⟩ hmeas
  · subst h0
    refine gzrd_skipAfter_ret0 (gzrd_skipPostSz_of_inv hst0 I (Or.inl (by decide)) (fun _ => ?_)
      (fun h => absurd h (by decide)))
    rw [hgz]; exact f10

theorem gzrd_coerceCallArgs_state1 {m : Mem} (gz : BlockId) {t1 : CTy} :
    Sem.coerceCallArgs m (gzreadTU_fn_gz_skip_have.params.map (·.ty)) false [(.ptr gz 0, t1)] = some [.ptr gz 0] := by
  simp [gzreadTU_fn_gz_skip_have, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, guard]

/-- `gz_skip_have(state);` as an expression statement. -/
theorem gzrd_skipHave_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {m1 : Mem} {os1 : OSState}
    {gz : BlockId}
    (hc : contracts "gz_skip_have" = some c) (hsym : c.sym = "gz_skip_have") (hret : c.retTy = .void)
    (hpt : c.paramTys = gzreadTU_fn_gz_skip_have.params.map (·.ty)) (hva : c.variadic = false)
    (hpre : c.pre m1 os1 [.ptr gz 0])
    (H : ∀ rv m2 os2, c.post m1 os1 [.ptr gz 0] rv m2 os2 →
      K.normal { regs := gzrdSkipRegs gz, stack := [], mem := m2, os := os2 }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrdSkipRegs gz, stack := [], mem := m1, os := os1 }
      (.expr ((CExpr.var "gz_skip_have").call [CExpr.var "state"])) := by
  rw [vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_skip_have ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, by rw [hret]; rfl, by rw [hpt], by rw [hva]; rfl, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hpt, hva, gzrd_coerceCallArgs_state1]
  dsimp only
  refine ⟨hpre, fun rv m2 os2 hpo => ?_⟩
  exact H rv m2 os2 hpo

end Zlib.Proof.GzreadRd
