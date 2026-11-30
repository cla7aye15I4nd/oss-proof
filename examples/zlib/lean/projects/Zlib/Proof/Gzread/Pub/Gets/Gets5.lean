import Zlib.Proof.Gzread.Pub.Gets.Gets4
import Zlib.Proof.Gzread.Pub.Rest
import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc8
import Zlib.Proof.Gzread.Rd.Loop.Loop20

/-! # `gzgets` tail, segment 3: `if (state->skip && gz_skip(state) == -1) return NULL;`; continuation
`GzrpGetsTail4Hyp` (`Zlib.Proof.GzreadPubGets5`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

/-- `return NULL` from a reached state meets the `gzgets` body post. -/
theorem gzrp_gets_retNullSt {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {gw : GzWitness} {m1 : Mem} {os1 : OSState} {gw1 : GzWitness} {b : BlockId} {o : Int64}
    {bv : BitVec 32}
    (hgw : GzStateInv prog.tags gEnv m gw)
    (hmode : readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247)
    (St : GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1)
    (hR : GzrpRestOK prog.tags m1 gw.gzBid) :
    GzrpGetsPost prog gEnv m0 os0 m os [.ptr gw.gzBid 0, .ptr b o, .int .i32 bv] .null m1 os1 := by
  obtain ⟨_, F, hinv1, _, hb1, hb2⟩ := St
  refine ⟨⟨Or.inl rfl, hb1, hb2, Or.inr ⟨gw.gzBid, rfl, hmode, fun gwX hgX hiX _ => ?_⟩⟩, fun gb hgb _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Val.ptr.injEq, and_true] at hgb
    subst hgb; exact gzrp_readRest_of_restOK hR⟩
  have e := GzStateInvBase.gzr_witness_unique hgw hiX hgX.symm hmode
  subst e
  exact ⟨gw1, gzrd_frozenStep_mono (fun _ h => h.elim) F, hinv1⟩

/-- Named continuation (segment 4 on): after the `skip` processing. -/
def GzrpGetsTail4Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) (LA : LoopAnn) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (b : BlockId) (o : Int64) (bv : BitVec 32) (k : ContPost)
    (m1 : Mem) (os1 : OSState) (gw1 : GzWitness),
    GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1 →
    GzrpGetsBuf m os gw b o bv →
    (strict = true → os1.readBudget.isSome = true) →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzgets (GzrpGetsPost prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, .ptr b o, .int .i32 bv]).onReturn →
    readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (CTy.int IntKind.i8).ptr k
      { regs := gzrpGRegs gw.gzBid b o bv, stack := [], mem := m1, os := os1 } ((gzrpGetsTail LA).drop 3)

theorem gzrp_gets_tail3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {LA : LoopAnn} {cS : CallContract}
    (hcS : contracts "gz_skip" = some cS) (hsymS : cS.sym = "gz_skip") (hretS : cS.retTy = .int .i32)
    (hptS : cS.paramTys = gzreadTU_fn_gz_skip.params.map (·.ty)) (hvaS : cS.variadic = false)
    (HS : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzSkipPre prog gEnv m0 os0 m1 os1 args →
      cS.pre m1 os1 args ∧ ∀ rv m2 os2, cS.post m1 os1 args rv m2 os2 →
        FrozenGzSkipPostCohSz prog gEnv m0 os0 m1 os1 args rv m2 os2)
    (H4 : GzrpGetsTail4Hyp prog gEnv m0 os0 strict contracts LA) :
    GzrpGetsTail3Hyp prog gEnv m0 os0 strict contracts LA := by
  intro m os gw b o bv k m1 os1 gw1 hgw hmode St hbf hbud hk
  have hg1 := St.2.2.2.1
  obtain ⟨hblk, hpath, _, _, _⟩ := gzrp_ungetc_fields St.2.2.1
  obtain ⟨sk, hsk, hsk0⟩ := gzrp_skip_field St.2.2.1
  rw [hg1] at hblk hpath hsk
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hgw.owned_heap b hb; rw [h1]; rfl
  have H4' := H4 m os gw b o bv k
  unfold gzrpGetsTail at H4' ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzgets, gzrpGCfg] at H4' ⊢
  simp only [List.drop] at H4' ⊢
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨hs1, hs2, hsrv⟩ := readVal_i64_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hsk
  have hsat := (gzState_to_structAt_empty h hblk hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _) hsrv
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  by_cases hz : sk = 0
  · subst hz
    exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (H4' m1 os1 gw1 hgw hmode St hbf hbud hk (by first | exact hsk | (rw [hg1]; exact hsk) | (rw [← hg1]; exact hsk))))
  · refine vcBranch_int_ne_zero (fun he => hz ?_) ?_
    · have := congrArg BitVec.toInt he
      have e : (BitVec.ofInt IntKind.i64.bits sk).toInt = sk := by
        show (BitVec.ofInt 64 sk).toInt = sk
        rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [e] at this; simpa using this
    have hpS : GzSkipPre prog gEnv m0 os0 m1 os1 [.ptr gw.gzBid 0] :=
      ⟨gw1, by rw [hg1], St.1, sk, by rw [hg1]; exact hsk, by omega⟩
    rw [vcExprR_binary_mk]
    unfold vcExprR
    refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_gz_skip ?_
    simp only [CTy.unqual]; rw [hcS]
    refine ⟨hsymS, by rw [hretS]; rfl, by rw [hptS], by rw [hvaS]; rfl, ?_⟩
    rw [vcCallArgs_cons_mk]
    unfold vcExprR; try dsimp only [gzrpGRegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
      ite_bool_false, ↓reduceIte]
    refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
    try dsimp only
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, List.cons_append]
    rw [hptS, hvaS, gzrp_coerce_skip]
    dsimp only
    refine ⟨(HS _ _ _ hbud hpS).1, fun rv m2 os2 hpo => ?_⟩
    have hcohSz := (HS _ _ _ hbud hpS).2 rv m2 os2 hpo
    have hcoh := hcohSz.1
    obtain ⟨r, gw2, hrv, hr01, hinvI, hskR, hb1', hb2', F⟩ := hcoh gw1 (by rw [hg1]) St.1
    subst hrv
    have hg2 : gw2.gzBid = gw.gzBid := F.1.2.2.1.trans hg1
    have St2 : GzrpUSt prog gEnv m0 os0 m os gw m2 os2 gw2 := by
      obtain ⟨_, F0, hinv1, _, hb1, hb2⟩ := St
      refine ⟨gzrd_stepPre_of_post F.1, frozenGzReadStepPost_trans hown F0 F, hinvI hinv1, hg2, fun rb hrb => ?_,
        fun hs => hb2' (hb2 hs)⟩
      obtain ⟨rb1, e1, e2⟩ := hb1 rb hrb
      obtain ⟨rb2, e3, e4⟩ := hb1' rb1 e1
      exact ⟨rb2, e3, by omega⟩
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    rw [hretS]
    refine vcBinary_i32_eq (a' := r) (ha := ⟨rfl⟩) ?_
    have hm1 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
    by_cases hr : r.toInt = -1
    · have hr' : r = BitVec.ofInt 32 (-1) := BitVec.eq_of_toInt_eq (hr.trans (by decide))
      subst hr'
      refine vcBranch_int_ne_zero (by simp; decide) (vcBranch_int_ne_zero (by decide) ?_)
      rw [vcStmtGen_returnStmt_some_mk, vcExprR_lit_mk]
      refine gzrp_vcReturn_null rfl rfl ?_
      simp only [SymState.exitFn_of_stack_nil]
      rw [hk]
      have hRS := gzrp_rest_after_skip (gw := gw1) St.1 (by rw [hg1]; exact hcohSz)
      rw [hg1] at hRS
      exact gzrp_gets_retNullSt hgw hmode St2 hRS
    · refine vcBranch_int_eq_zero (by
        split
        · rename_i hc'; exact absurd ((of_decide_eq_true hc').trans hm1) hr
        · rfl) (vcBranch_int_eq_zero rfl ?_)
      exact H4' m2 os2 gw2 hgw hmode St2 hbf (fun hs => hb2' (hbud hs)) hk
        (by first | exact hskR (hr01.resolve_right hr) | (rw [← hg2]; exact hskR (hr01.resolve_right hr)) | (rw [hg2]; exact hskR (hr01.resolve_right hr)))

end Zlib.Proof.GzreadPub
