import Zlib.Proof.GzreadPubGets13
import Zlib.Proof.GzreadRdRoom
import Zlib.Proof.GzreadRdLoop51

/-! # `gzgets` loop body, statement 5: `if (n == 0) { state->x.have = 0; gz_error(state, Z_DATA_ERROR,
"position overflow"); break; }` (`Zlib.Proof.GzreadPubGets14`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzwriteApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

/-- Named: the body from statement 6 on (`eol = memchr(…); …`), with `n = k`, `1 ≤ k ≤ min(have, left)`,
`pos + k ≤ GZ_OFF_MAX` and the tight invariant. -/
def GzrpGSegCHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) (LA : LoopAnn) : Prop :=
  ∀ (S0 : SymState) (gz b : BlockId) (o : Int64) (bv : BitVec 32) (j : Nat) (eolV : Val) (mm : Mem)
    (oss : OSState) (gw2 : GzWitness) (xh k : Nat) (kb : ContPost),
    GzrpGI prog gEnv m0 os0 S0 gz b o bv j
      (gzrpGSt gz b o bv eolV (.int .u32 (BitVec.ofNat 32 k)) j [] mm oss) gw2 →
    readNatField? prog.tags mm (.ptr gz 0) "gzFile_s" "have" = some xh →
    1 ≤ k → k ≤ xh → k ≤ bv.toInt.toNat - 1 - j →
    (∀ x, readIntField? prog.tags mm (.ptr gz 0) "gzFile_s" "pos" = some x → x + (k : Int) ≤ 2 ^ 63 - 1) →
    GzStateInv prog.tags gEnv mm gw2 →
    (strict = true → oss.readBudget.isSome = true) →
    GzrpGKb prog gEnv m0 os0 S0 gz b o bv j kb →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr kb
      (gzrpGSt gz b o bv eolV (.int .u32 (BitVec.ofNat 32 k)) j [] mm oss) ((gzrpGBL LA).drop 5)

theorem gzrp_gets_ovf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {LA : LoopAnn} {c3 : CallContract}
    (hc3 : contracts "gz_error" = some c3) (hsym3 : c3.sym = "gz_error") (hret3 : c3.retTy = .void)
    (hpt3 : c3.paramTys = Zlib.Gzlib.gzlibTU_fn_gz_error.params.map (·.ty)) (hva3 : c3.variadic = false)
    (HC3 : ∀ mS osS args, (strict = true → osS.readBudget.isSome = true) → GzErrorCorePre prog gEnv m0 os0 mS osS args →
      c3.pre mS osS args ∧ ∀ rv m'' os'', c3.post mS osS args rv m'' os'' →
        GzErrorCorePost prog gEnv m0 os0 mS osS args rv m'' os'')
    (HC : GzrpGSegCHyp prog gEnv m0 os0 strict contracts LA)
    (S0 : SymState) (gz b : BlockId) (o : Int64) (bv : BitVec 32) (j : Nat) (eolV : Val) (mm : Mem)
    (oss : OSState) (gw2 : GzWitness) (xh k : Nat) (kb : ContPost)
    (G : GzrpGI prog gEnv m0 os0 S0 gz b o bv j
      (gzrpGSt gz b o bv eolV (.int .u32 (BitVec.ofNat 32 k)) j [] mm oss) gw2)
    (hxh : readNatField? prog.tags mm (.ptr gz 0) "gzFile_s" "have" = some xh)
    (hk32 : k < 2 ^ 32) (hkx : k ≤ xh) (hkl : k ≤ bv.toInt.toNat - 1 - j)
    (hpos : ∀ x, readIntField? prog.tags mm (.ptr gz 0) "gzFile_s" "pos" = some x → x + (k : Int) ≤ 2 ^ 63 - 1)
    (hpos0 : k = 0 → ∀ x, readIntField? prog.tags mm (.ptr gz 0) "gzFile_s" "pos" = some x → 0 < x)
    (hbud : strict = true → oss.readBudget.isSome = true)
    (KB : GzrpGKb prog gEnv m0 os0 S0 gz b o bv j kb) :
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr kb
      (gzrpGSt gz b o bv eolV (.int .u32 (BitVec.ofNat 32 k)) j [] mm oss) ((gzrpGBL LA).drop 4) := by
  have HC' := HC S0 gz b o bv j eolV mm oss gw2 xh k kb G hxh
  unfold gzrpGBL gzrpGBody gzrpGLoop gzrpGetsTail at HC' ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg] at HC' ⊢
  simp only [List.drop] at HC' ⊢
  have S2 := G.2.2.2.2.2.1
  have hg2 : gw2.gzBid = gz := G.2.2.2.2.2.2.1
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    Bool.false_eq_true, ↓reduceIte, vcVarCont_some, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨rfl, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  refine vcBinary_u32_lit_cmp (n := 0) (Or.inl rfl) hk32 (by decide) rfl ?_
  by_cases h0 : k = 0
  · subst h0
    refine vcBranch_int_ne_zero (by decide) ?_
    obtain ⟨x, hx⟩ := gzrd_pos_exists S2.2.1
    have hx0 : 0 < x := hpos0 rfl x (hg2 ▸ hx)
    have hok_x := gzFileLayoutOK_of_init h
    have hrwR := S2.2.1.2.1
    obtain ⟨-, -, -, hpathR⟩ := S2.2.1.2.2.1
    have hsat0 := gzState_to_structAt_empty h hrwR hpathR
    have hsx : StructAt prog.tags mm gw2.gzBid 0 gzFileSchema true FieldVals.empty := by
      simpa using gzState_x_member hsat0 hok_x
    rw [hg2] at hsx
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    refine vcExprDiscard_assign_member_arrow_gzFile (fd := gzrdXHaveFd) h rfl List.not_mem_nil gzrd_field_x_have rfl ?_
    rw [vcExprR_lit_mk]
    refine StructAt.vc_write_match_by_mem (s := { regs := _, stack := _, mem := mm, os := oss }) hsx
      (StructSchema.field?_mem gzrd_field_x_have).1 rfl rfl (by decide) (fun _ hp => by cases hp) ?_
    refine vcCast_i32_to_u32 ⟨vst_int _, fun mH _ hsH hmutH => ?_⟩
    change MemMutRange mm mH gz 0 4 at hmutH
    try dsimp only
    have hhvH : readNatField? prog.tags mH (.ptr gw2.gzBid 0) "gzFile_s" "have" = some 0 := by
      rw [hg2]; unfold readNatField?
      rw [gzrd_structAt_readField (v := Val.int .u32 (BitVec.ofInt 32 (Int.ofNat 0))) hsH rfl gzrd_field_x_have
        (by simp only [FieldVals.set, beq_self_eq_true, ↓reduceIte]; rfl)]
      rfl
    have hgS : (mm.blocks gw2.gzBid).isSome = true := by
      obtain ⟨g, hg, _⟩ := hrwR; rw [hg]; rfl
    have effH : OSLocalEffect mm mH oss oss (gzrdHaveMr gw2.gzBid) (fun _ => False) (fun _ => False)
        (fun _ => False) := by
      rw [hg2]
      exact OSLocalEffect.step_range_mem (OSLocalEffect.refl_mr mm oss _) hmutH (hg2 ▸ hgS) (.head _) (Nat.le_refl _)
        (Nat.le_refl _)
    obtain ⟨F1, hposE, _, hskE⟩ := gzrd_haveZero_step h S2 effH hhvH (fun x' hx' => by
      rw [hx] at hx'; cases hx'; omega)
    rw [hg2] at hposE hskE hhvH
    have G1 := gzrp_GI_step [] (gzrpGSt gz b o bv eolV (.int .u32 (BitVec.ofNat 32 0)) j [] mm oss).regs G F1
      (fun rb h => ⟨rb, h, Nat.le_refl _⟩) id hposE hskE (fun x' hx' hlt => by
        have := Zlib.Proof.Gzread.gzr_inv_tight_of_bound F1.1.2.2.2.2.1 (by rw [F1.1.2.2.1, hg2, hposE]; exact hx')
          (by rw [F1.1.2.2.1, hg2]; exact hhvH)
        exact this (by omega)) rfl
    have S1 := G1.2.2.2.2.2.1
    have hg1 : gw2.gzBid = gz := G1.2.2.2.2.2.2.1
    -- `gz_error(state, Z_DATA_ERROR, "position overflow");`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    unfold vcExprDiscard
    unfold vcExprR
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_error ?_
    simp only [CTy.unqual]
    rw [hc3]
    refine ⟨hsym3, by rw [hret3]; rfl, by rw [hpt3], by rw [hva3]; rfl, ?_⟩
    unfold vcCallArgs
    unfold vcExprR; dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false,
      ↓reduceIte]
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
    rw [hg1] at hpreE
    obtain ⟨hp2, hk2⟩ := HC3 _ _ _ hbud hpreE
    refine ⟨hp2, fun rv2 m'' os'' hpo2 => ?_⟩
    try dsimp only
    have hpoE := hk2 rv2 m'' os'' hpo2
    rw [← hg1] at hpoE
    obtain ⟨gw3, hos, F, hp, hh, hsk⟩ := gzrd_gzErrorOvf_step h S1 (by decide) sb hle base hpoE
    subst os''
    have hg3 : gw3.gzBid = gz := F.1.2.2.1.trans hg1
    rw [hg3, hg1] at hp hh hsk
    have G2 := gzrp_GI_step [] (gzrpGSt gz b o bv eolV (.int .u32 (BitVec.ofNat 32 0)) j [] mH oss).regs G1 F
      (fun rb h => ⟨rb, h, Nat.le_refl _⟩) id hp hsk (fun x' hx' hlt => by
        have := Zlib.Proof.Gzread.gzr_inv_tight_of_bound F.1.2.2.2.2.1 (by rw [hg3, hp]; exact hx')
          (by rw [hg3, hh]; exact hhvH)
        exact this (by omega)) rfl
    rw [vcStmtListGen_singleton_mk, vcStmtGen_breakStmt_mk]
    dsimp only
    rw [gzrd_exitBlockR rfl rfl]
    exact KB.2 _ j eolV _ (gzrp_at_of_GI_have0 G2 rfl (hh.trans hhvH))
  · have hcmp : Sem.cmpOrd .eq (k : Int) ((0 : Nat) : Int) = false := by simp [Sem.cmpOrd, h0]
    rw [hcmp]
    refine vcBranch_int_eq_zero rfl ?_
    obtain ⟨x, hx⟩ := gzrd_pos_exists S2.2.1
    rw [hg2] at hx
    have hxlt : x < 2 ^ 63 - 1 := by have := hpos x hx; omega
    exact HC' (by omega) hkx hkl hpos (G.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx hxlt) hbud KB

end Zlib.Proof.GzreadPub
