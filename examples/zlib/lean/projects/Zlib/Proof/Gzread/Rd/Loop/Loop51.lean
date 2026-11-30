import Zlib.Proof.Gzread.Rd.Loop.Loop50

/-! # `gz_read` loop: the overflow arm `{ state->x.have = 0; gz_error(state, Z_DATA_ERROR, "position overflow");
break; }` (`Zlib.Proof.GzreadRdLoop51`) -/

namespace Zlib.Proof.GzreadRd
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

theorem gzrd_read_overflowArm {strict : Bool} {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv} {c3 : CallContract}
    (hc3 : contracts "gz_error" = some c3) (hsym3 : c3.sym = "gz_error") (hret3 : c3.retTy = .void)
    (hpt3 : c3.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva3 : c3.variadic = false)
    (HC3 : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 mS osS args →
      c3.pre mS osS args ∧ ∀ rv m'' os'', c3.post mS osS args rv m'' os'' →
        GzErrorCorePost prog gEnv m0 os0 mS osS args rv m'' os'') :
    GzrdArmObl strict prog contracts gEnv m0 os0
      (fun mR gw1 r => r = 0 ∧ (∃ xh, readNatField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "have" = some xh ∧ xh ≠ 0) ∧
        ∀ xPos, readIntField? prog.tags mR (.ptr gw1.gzBid 0) "gzFile_s" "pos" = some xPos → xPos = 2 ^ 63 - 1)
      (gzrdOverflowBlk :: gzrdS5 :: gzrdAcct) := by
  intro m os gw bb boff len bid mA m2 os2 gw2 E hbud n gw1 got lenC boffC m1 os1 _ mR r hHR _ _ _ _ hgz hP
  obtain ⟨_, _, hposM⟩ := hP
  have hb1 : strict = true → os1.readBudget.isSome = true := fun hs =>
    hHR.2.2.2.1 (E.2.2.2.2.2.2.2.2.1 (hbud hs))
  have hown2 : ∀ b ∈ gw2.ownedList, (m2.blocks b).isSome = true := gzrd_own_isSome E.2.2.2.2.1
  have HX := gzrd_read_exit (strict := strict) (contracts := contracts) h gzrd_read_ret
  have S := hHR.1
  obtain ⟨x, hx⟩ := gzrd_pos_exists S.2.1
  have hxM : x = 2 ^ 63 - 1 := hposM x hx
  have hok_x := gzFileLayoutOK_of_init h
  have hrwR := S.2.1.2.1
  obtain ⟨-, -, -, hpathR⟩ := S.2.1.2.2.1
  have hsat0 := gzState_to_structAt_empty h hrwR hpathR
  have hsx : StructAt prog.tags mR gw1.gzBid 0 gzFileSchema true FieldVals.empty := by
    simpa using gzState_x_member hsat0 hok_x
  rw [hgz] at hsx
  rw [vcStmtListGen_cons_mk, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  refine vcExprDiscard_assign_member_arrow_gzFile (fd := gzrdXHaveFd) h rfl List.not_mem_nil gzrd_field_x_have rfl ?_
  rw [vcExprR_lit_mk]
  refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := _, mem := mR, os := os1 }) hsx
    (StructSchema.field?_mem gzrd_field_x_have).1 rfl rfl (by decide) (fun _ hp => by cases hp) ?_
  refine vcCast_i32_to_u32 ⟨vst_int _, fun mH _ hsH hmutH => ?_⟩
  change MemMutRange mR mH gw.gzBid 0 4 at hmutH
  try dsimp only
  have hhvH : readNatField? prog.tags mH (.ptr gw1.gzBid 0) "gzFile_s" "have" = some 0 := by
    rw [hgz]; unfold readNatField?
    rw [gzrd_structAt_readField (v := Val.int .u32 (BitVec.ofInt 32 (Int.ofNat 0))) hsH rfl gzrd_field_x_have
      (by simp only [FieldVals.set, beq_self_eq_true, ↓reduceIte]; rfl)]
    rfl
  have hgS : (mR.blocks gw.gzBid).isSome = true := by
    obtain ⟨g, hg, _⟩ := hrwR; rw [← hgz, hg]; rfl
  have effH : OSLocalEffect mR mH os1 os1 (gzrdHaveMr gw1.gzBid) (fun _ => False) (fun _ => False) (fun _ => False) := by
    rw [hgz]
    exact OSLocalEffect.step_range_mem (OSLocalEffect.refl_mr mR os1 _) hmutH hgS (.head _) (Nat.le_refl _)
      (Nat.le_refl _)
  obtain ⟨F1, hposE, _, hskE⟩ := gzrd_haveZero_step h S effH hhvH (fun x' hx' => by rw [hposM x' hx']; decide)
  have H1 := gzrd_head_step hown2 hHR F1 (gzrd_stepPre_of_post F1.1) (fun rb h => ⟨rb, h, Nat.le_refl _⟩) id
    (fun _ => Or.inr (by rw [hposE, hx, hxM])) (hskE.trans hHR.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have S1 := H1.1
  have hT1 := gzrd_tight_of_have0 S1 H1.2.2.2.2.1 hhvH
  have EX1 := gzrd_exit_of_head H1 hT1
  -- `gz_error(state, Z_DATA_ERROR, "position overflow");`
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
  simp only [CTy.unqual]
  rw [hc3]
  refine ⟨hsym3, by rw [hret3]; rfl, by rw [hpt3], by rw [hva3]; rfl, ?_⟩
  unfold vcCallArgs
  unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  unfold vcCallArgs
  refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) ?_
  unfold vcCallArgs
  rw [vcExprR_strLit_mk]
  refine ⟨by decide, fun sb hle base => ?_⟩
  unfold vcCallArgs
  simp only [List.nil_append, List.cons_append, CTy.decay]
  rw [hpt3, hva3]; erw [coerceCallArgs_gz_error_m3]
  dsimp only
  obtain ⟨hro, hcs⟩ := gzrd_ovfStr_alloc (base := base) hle (by decide)
  have hpreE := gzErrorCorePre_after_strLit
    (gzErrorCorePre_of_inv (BitVec.ofInt 32 (-3)) S1.1 S1.2.1 S1.2.2.2.1) hro (mH.fresh sb hle) hcs
  rw [hgz] at hpreE
  obtain ⟨hp2, hk2⟩ := HC3 _ _ _ hb1 hpreE
  refine ⟨hp2, fun rv2 m'' os'' hpo2 => ?_⟩
  try dsimp only
  have hpoE := hk2 rv2 m'' os'' hpo2
  rw [← hgz] at hpoE
  obtain ⟨gw3, hos, F, hp, hh, hsk⟩ := gzrd_gzErrorOvf_step h S1 (by decide) sb hle base hpoE
  subst hos
  have EX2 := gzrd_exit_step hown2 EX1 F (gzrd_stepPre_of_post F.1) (fun rb h => ⟨rb, h, Nat.le_refl _⟩) id
    (fun hi => GzStateInvBase.tighten hi F.1.2.2.2.2.1 hp hh) hsk hh
  rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
  dsimp only
  rw [gzrd_exitBlock51']
  exact gzrd_break_exit HX E EX2

end Zlib.Proof.GzreadRd
