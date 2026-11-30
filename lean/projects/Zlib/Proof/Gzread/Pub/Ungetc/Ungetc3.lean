import Zlib.Proof.Gzread.Pub.Ungetc.Basic
import Zlib.Proof.Gzread.Fetch.Coh
import Zlib.Proof.Gzread.Api.Direct3

/-! # `gzungetc` tail, segment 1: `if (state->how == LOOK && state->x.have == 0) (void)gz_look(state);`
(`Zlib.Proof.GzreadPubUngetc3`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

/-- The `gzungetc` state after some read steps from the entry `(m, os, gw)`. -/
def GzrpUSt (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState) (gw : GzWitness)
    (m1 : Mem) (os1 : OSState) (gw1 : GzWitness) : Prop :=
  GzReadStepPre prog gEnv m0 os0 m1 os1 gw1 ∧ FrozenGzReadStepPost prog gEnv m0 os0 m os gw (fun _ => False) m1 os1 gw1 ∧
    GzStateInv prog.tags gEnv m1 gw1 ∧ gw1.gzBid = gw.gzBid ∧
    (∀ rb, os.readBudget = some rb → ∃ rb', os1.readBudget = some rb' ∧ rb' ≤ rb) ∧
    (os.readBudget.isSome = true → os1.readBudget.isSome = true)

/-- Any return from a reached state meets the body post. -/
theorem gzrp_ungetc_retSt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {cv : Val}
    (hgw : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (St : GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1) (r : BitVec 32)
    (hR : GzrpRestOK prog.tags m gw.gzBid → GzrpRestOK prog.tags m1 gw.gzBid) :
    GzrpUPost prog gEnv m0 os0 m os [cv, .ptr gw.gzBid 0] (.int .i32 r) m1 os1 := by
  obtain ⟨_, F, hinv1, _, hb1, hb2⟩ := St
  refine ⟨cv, _, rfl, ⟨⟨r, rfl⟩, hb1, hb2, Or.inr ⟨gw.gzBid, rfl, hmode, fun gwX hgX hiX hsX => ?_⟩⟩,
    fun gb hf h0 => ?_⟩
  rotate_left
  · injection hf with e _; subst e; exact hR h0
  have e := GzStateInvBase.gzr_witness_unique hgw hiX hgX.symm hmode
  subst e
  exact ⟨gw1, F, hinv1⟩

/-- `(void)gz_look(state);` with the `gzungetc` registers. -/
theorem gzrp_ungetc_look_stmt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {c : CallContract} {K : ContPost} {m1 : Mem} {os1 : OSState}
    {gz : BlockId} {cv : Val}
    (hc : contracts "gz_look" = some c) (hsym : c.sym = "gz_look") (hret : c.retTy = .int .i32)
    (hpt : c.paramTys = gzreadTU_fn_gz_look.params.map (·.ty)) (hva : c.variadic = false)
    (hpre : c.pre m1 os1 [.ptr gz 0])
    (H : ∀ rv m2 os2, c.post m1 os1 [.ptr gz 0] rv m2 os2 →
      K.normal { regs := gzrpURegs gz cv, stack := [], mem := m2, os := os2 }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrpURegs gz cv, stack := [], mem := m1, os := os1 }
      (.expr (CExpr.cast CTy.void ((CExpr.var "gz_look").call [CExpr.var "state"]))) := by
  rw [vcStmtGen_expr_mk, vcExprDiscard_cast_mk, vcExprR_cast_mk]
  unfold vcExprR
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_look ?_
  simp only [CTy.unqual]; rw [hc]
  refine ⟨hsym, by rw [hret]; rfl, by rw [hpt], by rw [hva]; rfl, ?_⟩
  rw [vcCallArgs_cons_mk]
  unfold vcExprR; try dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  try dsimp only
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append]
  rw [hpt, hva, gzra_coerce_look]
  dsimp only
  exact ⟨hpre, fun rv m2 os2 hpo => gzra_vcCast_void (H rv m2 os2 hpo)⟩

abbrev gzrpUCond1 : CExpr :=
  (CExpr.binary BinOp.eq ((CExpr.var "state").arrow "how")
      (CExpr.lit 0 IntKind.i32 LitSuffix.none LitRadix.dec (some "LOOK"))).logAnd
    (CExpr.binary BinOp.eq (((CExpr.var "state").arrow "x").member "have") (CExpr.lit 0))

theorem gzrp_ungetc_if1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {K : ContPost} {m : Mem} {os : OSState} {gz : BlockId} {pv cv : Val}
    {how : Int} {xHave : Nat} {thn : AnnStmt}
    (hblk : HeapRwBlock m gz 248 8) (hpath : readField? prog.tags m (.ptr gz 0) "gz_state" "path" = some pv)
    (hhw : readIntField? prog.tags m (.ptr gz 0) "gz_state" "how" = some how)
    (hhv : readNatField? prog.tags m (.ptr gz 0) "gzFile_s" "have" = some xHave)
    (HT : how = 0 → xHave = 0 →
      vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
        { regs := gzrpURegs gz cv, stack := [], mem := m, os := os } thn)
    (HF : ¬ (how = 0 ∧ xHave = 0) → K.normal { regs := gzrpURegs gz cv, stack := [], mem := m, os := os }) :
    vcStmtGen strict prog zlibPointerConfig contracts gEnv (.int .i32) K
      { regs := gzrpURegs gz cv, stack := [], mem := m, os := os } (.ifStmt gzrpUCond1 thn none) := by
  have hok_g := gzStateLayoutOK_of_init h
  have hok_x := gzFileLayoutOK_of_init h
  have hsat0 := gzState_to_structAt_empty h hblk hpath
  have hxlt : xHave < 2 ^ 32 := readNatField?_u32_lt hok_x rfl (by gz_schema_field_tac) rfl hhv
  have hsx := (by simpa using gzState_x_member hsat0 hok_x : StructAt prog.tags m gz 0 gzFileSchema true FieldVals.empty).withField
    (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
    (readVal_u32_of_readNatField?_schema hok_x rfl (by gz_schema_field_tac) rfl hhv).2
  obtain ⟨hh1, hh2, hhrv⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hhw
  have hsatH := hsat0.withField (by gz_schema_field_tac : gzStateSchema.field? "how" = some _) hhrv
  rw [vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_binary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsatH (by gz_schema_field_tac : gzStateSchema.field? "how" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  rw [vcExprR_lit_mk]
  refine vcBinary_i32_eq ?_
  rw [gzra_toInt32 hh1 hh2]
  refine gzra_vcBranch_ite (fun hc2 => ?_) (fun hc2 => ?_)
  · have hw0 : how = 0 := by
      have := of_decide_eq_true hc2; rw [show (BitVec.ofInt 32 0).toInt = 0 by decide] at this; exact this
    rw [vcExprR_binary_mk]
    refine vcExprR_member_arrow_gzFile h rfl (by decide) hsx (by gz_schema_field_tac : gzFileSchema.field? "have" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    rw [vcExprR_lit_mk]
    refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) hxlt (by decide) rfl ?_
    by_cases hx0 : xHave = 0
    · subst hx0
      refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
      exact HT hw0 rfl
    · have hcmp : Sem.cmpOrd .eq (xHave : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, hx0]
      rw [hcmp]
      exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (HF (fun ⟨_, h3⟩ => hx0 h3)))
  · refine vcBranch_int_eq_zero rfl (HF (fun ⟨h2, _⟩ => hc2 ?_))
    subst h2; decide

end Zlib.Proof.GzreadPub
