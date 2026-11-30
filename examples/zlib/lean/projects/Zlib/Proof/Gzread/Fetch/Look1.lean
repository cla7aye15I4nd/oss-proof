import Zlib.Proof.Gzread.Fetch.ArmT
import Zlib.Proof.Gzread.Look.VC.VC6

/-! # `gz_fetch`, `LOOK` arm: `if (gz_look(state) == -1) return -1; if (state->how == LOOK) return 0; break;`
(`Zlib.Proof.GzreadFetchLook1`) -/

namespace Zlib.Proof.Gzread
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem coerceCallArgs_gz_look {m : Mem} (gz : BlockId) {t1 : CTy} :
    Sem.coerceCallArgs m (gzreadTU_fn_gz_look.params.map (·.ty)) false [(.ptr gz 0, t1)] = some [.ptr gz 0] := by
  simp [gzreadTU_fn_gz_look, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, guard]

theorem gzr_fetch_lookArm {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {inv : SymState → Nat → SymState → Prop} {meas : SymState → Nat}
    {c : CallContract} {K : ContPost} {gz : BlockId} {room : Val} {m1 : Mem} {os1 : OSState}
    (hc : contracts "gz_look" = some c) (hsym : c.sym = "gz_look") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_look.params.map (·.ty)) (hva : c.variadic = false)
    (Hpre : c.pre m1 os1 [.ptr gz 0])
    (Hrv : ∀ rv m' os', c.post m1 os1 [.ptr gz 0] rv m' os' → ∃ r, rv = .int .i32 r)
    (HF : ∀ m' os', c.post m1 os1 [.ptr gz 0] (.int .i32 (BitVec.ofInt 32 (-1))) m' os' →
      K.onReturn (.int .i32 (BitVec.ofInt 32 (-1))) m' os')
    (HR : ∀ r m' os', c.post m1 os1 [.ptr gz 0] (.int .i32 r) m' os' → r.toInt ≠ -1 →
      ∃ (vals : FieldVals) (hw : Int), StructAt prog.tags m' gz 0 gzStateSchema true vals ∧
        vals "how" = some (.int .i32 (BitVec.ofInt 32 hw)) ∧ -2 ^ 31 ≤ hw ∧ hw < 2 ^ 31 ∧
        (hw = 0 → K.onReturn (.int .i32 (BitVec.ofInt 32 0)) m' os') ∧
        (hw ≠ 0 → K.onBreak { regs := gzrFetchRegs gz room, stack := [], mem := m', os := os' })) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrFetchRegs gz room, stack := [], mem := m1, os := os1 }
      (.block (.nop :: (gzrFetchCaseList inv meas).drop 1)) := by
  rw [vcStmtGen_block_cons_mk]
  dsimp only [gzrFetchCaseList, gzrFetchSwitchBody, gzrFetchLoopBody, gzrFetchBodyList, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, gzrFetchCfg, gzreadTU_fn_gz_fetch]
  simp only [↓reduceIte, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_nop_mk]
  dsimp only
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  unfold vcExprR; unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_look ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, hret.symm, by rw [hpt], hva.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hpt, hva, coerceCallArgs_gz_look]
  dsimp only
  refine ⟨Hpre, fun rv m' os' hpo => ?_⟩
  obtain ⟨r, rfl⟩ := Hrv _ _ _ hpo
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  rw [hret]
  refine vcBinary_i32_eq (a' := r) (ha := ⟨rfl⟩) ?_
  have hm1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
  by_cases hr : r.toInt = -1
  · have hr' : r = BitVec.ofInt 32 (-1) := BitVec.eq_of_toInt_eq (by rw [hr]; decide)
    subst hr'
    refine vcBranch_int_ne_zero (by simp; decide) ?_
    rw [vcStmtGen_returnStmt_some_mk]
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    simp only [SymState.exitFn_of_stack_nil]
    exact HF m' os' hpo
  · refine vcBranch_int_eq_zero (by
      split
      · rename_i hc'; exact absurd ((of_decide_eq_true hc').trans hm1) hr
      · rfl) ?_
    obtain ⟨vals, hw, hsat, hvh, hw1, hw2, H0, HB⟩ := HR r m' os' hpo hr
    rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
    unfold vcExprR
    refine vcExprR_arrow_gzState (mv := []) (mh := []) h rfl (by decide) hsat
      (by gz_schema_field_tac : gzStateSchema.field? "how" = some _) (by decide) (fun _ hp => by cases hp) hvh ?_
    unfold vcExprR
    refine vcBinary_i32_eq ?_
    have hwi : (BitVec.ofInt 32 hw).toInt = hw := by
      rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
    by_cases h0 : hw = 0
    · subst h0
      refine vcBranch_int_ne_zero (by decide) ?_
      rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
      refine vcReturn_i32 ?_
      simp only [SymState.exitFn_of_stack_nil]
      exact H0 rfl
    · refine vcBranch_int_eq_zero (by
        split
        · rename_i hc'; exact absurd ((of_decide_eq_true hc').symm.trans hwi |>.symm.trans (by decide)) h0
        · rfl) ?_
      dsimp only
      rw [vcStmtListGen_cons_mk, vcStmtGen_breakStmt_mk]
      exact HB h0

end Zlib.Proof.Gzread
