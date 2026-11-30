import Zlib.Proof.Gzread.Pub.Ungetc.Ungetc7
import Zlib.Proof.Gzread.PostsCoh
import Zlib.Proof.Gzread.Rd.Skip.Basic
import Zlib.Proof.Gzread.Pub.Rest

/-! # `gzungetc` tail, segment 4: `if (state->skip && gz_skip(state) == -1) return -1;` (`Zlib.Proof.GzreadPubUngetc8`) -/

namespace Zlib.Proof.GzreadPub
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzreadApi Zlib.Proof.GzreadRd
set_option maxRecDepth 200000

theorem gzrp_coerce_skip {m : Mem} (gz : BlockId) {t1 : CTy} :
    Sem.coerceCallArgs m (gzreadTU_fn_gz_skip.params.map (·.ty)) false [(.ptr gz 0, t1)] = some [.ptr gz 0] := by
  simp [gzreadTU_fn_gz_skip, Sem.coerceCallArgs, Sem.castVal, CTy.unqual, CTy.intKind?, CTy.isVoid, guard]

/-- Narrowed `gz_skip` fact (absent from the frozen post): `gz_skip` leaves `state->size` unchanged or it was 0. -/
def GzrpSkipSizeHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ m os (gw : GzWitness) rv m' os', GzReadStepPre prog gEnv m0 os0 m os gw →
    Zlib.Proof.FrozenGzSkipPostCoh prog gEnv m0 os0 m os [.ptr gw.gzBid 0] rv m' os' →
    readNatField? prog.tags m' (.ptr gw.gzBid 0) "gz_state" "size" =
        readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" ∨
      readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some 0

/-- Named continuation (segment 5 on): after the `skip` processing. -/
def GzrpUngetcTail5Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (strict : Bool)
    (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (cv : Val) (gw : GzWitness) (k : ContPost) (m1 : Mem) (os1 : OSState) (gw1 : GzWitness),
    (∃ cb : BitVec 32, cv = .int .i32 cb) → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 7247 →
    GzrpUSt prog gEnv m0 os0 m os gw m1 os1 gw1 →
    (∀ sz, readNatField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "size" = some sz → sz ≠ 0) →
    (strict = true → os1.readBudget.isSome = true) →
    readIntField? prog.tags m1 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    k.onReturn = (fnEntryPost gzreadTU_fn_gzungetc (GzrpUPost prog gEnv m0 os0) m os [cv, .ptr gw.gzBid 0]).onReturn →
    vcStmtListGen strict prog zlibPointerConfig contracts gEnv (.int .i32) k
      { regs := gzrpURegs gw.gzBid cv, stack := [], mem := m1, os := os1 } ((gzrpUngetcTail strict).drop 4)

theorem gzrp_skip_field {tP cX cI : Bool} {tags : TypeEnv} {gEnv : Env} {m : Mem} {gw : GzWitness}
    (hinv : GzStateInvBase tP cX cI tags gEnv m gw) :
    ∃ sk, readIntField? tags m (.ptr gw.gzBid 0) "gz_state" "skip" = some sk ∧ 0 ≤ sk := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, skip, _, _, _,
    _, _, _, _, _, _, _, _, _, f10, _, _, _, _, _, _, _, _, b6, _⟩ := hinv
  exact ⟨skip, f10, b6⟩

theorem gzrp_ungetc_tail4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {strict : Bool} {contracts : ContractEnv} {cS : CallContract}
    (hcS : contracts "gz_skip" = some cS) (hsymS : cS.sym = "gz_skip") (hretS : cS.retTy = .int .i32)
    (hptS : cS.paramTys = gzreadTU_fn_gz_skip.params.map (·.ty)) (hvaS : cS.variadic = false)
    (HS : ∀ m1 os1 args, (strict = true → os1.readBudget.isSome = true) → GzSkipPre prog gEnv m0 os0 m1 os1 args →
      cS.pre m1 os1 args ∧ ∀ rv m2 os2, cS.post m1 os1 args rv m2 os2 →
        FrozenGzSkipPostCohSz prog gEnv m0 os0 m1 os1 args rv m2 os2)
    (H5 : GzrpUngetcTail5Hyp prog gEnv m0 os0 strict contracts) :
    GzrpUngetcTail4Hyp prog gEnv m0 os0 strict contracts := by
  intro m os cv gw k m1 os1 gw1 hcv hgw hmode St hpos hbud hk
  have hg1 := St.2.2.2.1
  obtain ⟨hblk, hpath, _, _, _⟩ := gzrp_ungetc_fields St.2.2.1
  obtain ⟨sk, hsk, hsk0⟩ := gzrp_skip_field St.2.2.1
  rw [hg1] at hblk hpath hsk
  have hown : ∀ b ∈ gw.ownedList, (m.blocks b).isSome = true := fun b hb => by
    obtain ⟨blk, h1, _⟩ := hgw.owned_heap b hb; rw [h1]; rfl
  have H5' := H5 m os cv gw k
  unfold gzrpUngetcTail at H5' ⊢
  dsimp only [annotateCStmt, annotateCStmtAux, annotateCStmtListAux, gzreadTU_fn_gzungetc, gzrpUCfg] at H5' ⊢
  simp only [List.drop] at H5' ⊢
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨hs1, hs2, hsrv⟩ := readVal_i64_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl hsk
  have hsat := (gzState_to_structAt_empty h hblk hpath).withField
    (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _) hsrv
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "skip" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  by_cases hz : sk = 0
  · subst hz
    exact vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl (H5' m1 os1 gw1 hcv hgw hmode St hpos hbud hsk hk))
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
    unfold vcExprR; try dsimp only [gzrpURegs, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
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
    have hszOK := (hcohSz.2 gw.gzBid rfl).1
    obtain ⟨r, gw2, hrv, hr01, hinvI, hsk0, hb1', hb2', F⟩ := hcoh gw1 (by rw [hg1]) St.1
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
      rw [vcStmtGen_returnStmt_some_mk]
      refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
      simp only [SymState.exitFn_of_stack_nil]
      rw [hk]
      refine gzrp_ungetc_retSt hgw hmode St2 _ (fun _ => ?_)
      have := gzrp_rest_after_skip (gw := gw1) St.1 (by rw [hg1]; exact hcohSz)
      rw [hg1] at this; exact this
    · refine vcBranch_int_eq_zero (by
        split
        · rename_i hc'; exact absurd ((of_decide_eq_true hc').trans hm1) hr
        · rfl) (vcBranch_int_eq_zero rfl ?_)
      have hsk2 : readIntField? prog.tags m2 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 := by
        have := hsk0 (hr01.resolve_right hr); rw [hg2] at this; exact this
      refine H5' m2 os2 gw2 hcv hgw hmode St2 (fun sz hs => ?_) (fun hs => hb2' (hbud hs)) hsk2 hk
      rw [← hg1] at hs
      rw [← hg1] at hszOK
      rcases hszOK with e | e
      · rw [e] at hs; exact hpos sz (by rw [← hg1]; exact hs)
      · exact absurd rfl (hpos 0 (by rw [← hg1]; exact e))

end Zlib.Proof.GzreadPub
