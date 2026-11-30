import Zlib.Proof.Gzwrite.Api.Close.W3
import Zlib.Proof.Gzwrite.Api.ZeroIfD
import Zlib.Proof.Gzwrite.Api.Flush4

/-! # `gzclose_w`, segment 2 (`Zlib.Proof.GzwriteApiCloseW4`)

`gzwa_cw_seg1`: `if (state->skip && gz_zero(state) == -1) ret = state->err;` (via `gzwa_zeroIf`), reducing
`GzwaCloseWTailHypC` to the narrowed tail `GzwaCloseWTail2HypC` (from `gz_comp(state, Z_FINISH)` on), which takes a
coherent write step from the entry state, the rest implication and an `int` value of `ret`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

abbrev gzwaCloseWRegsR (gz : BlockId) (rv : Val) : RegEnv :=
  [("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)), ("ret", rv, .int .i32),
    ("file", .ptr gz 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))]

/-- Named continuation: `gzclose_w` from `if (gz_comp(state, Z_FINISH) == -1) …` on. -/
def GzwaCloseWTail2HypC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (v : ClientView) (owned : BlockSet) (gw : GzWitness) (k : ContPost)
    (m2 : Mem) (os2 : OSState) (gw2 : GzWitness) (r : BitVec 32),
    ZlibInv prog gEnv m0 os0 v owned m os → gw.gzBid ∈ v.gzFiles → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzclose_w (GzwaCloseWPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0]).onReturn →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m2 os2 gw2 →
    (∀ b ∈ gw.ownedList, b ∉ gw2.ownedList → m2.blocks b = none) →
    (GzwaRest prog.tags m gw.gzBid → GzwaRest prog.tags m2 gw.gzBid) →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaCloseWRegsR gw.gzBid (.int .i32 r), stack := [], mem := m2, os := os2 } (gzwaCloseWTail.drop 1)

theorem gzwa_cw_seg1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_zero" = some Zc.spec.toCallContract)
    (HZr : GzwaZeroRestHyp prog gEnv m0 os0) (HZD : GzwaZeroDropHyp prog gEnv m0 os0)
    (H2 : GzwaCloseWTail2HypC prog gEnv m0 os0 contracts) :
    GzwaCloseWTailHypC prog gEnv m0 os0 contracts := by
  intro m os v owned gw k hInv hhas hinv hmode hk
  obtain ⟨_, _, gwL, _, _, _, _, _, _, _, _, hbid, hinvL, hown, hfr⟩ := hInv.lookup_gz hhas
  have e : gwL = gw := gzWitness_eq_of_inv hbid hinvL hinv
  subst e
  have hstep : GzWriteStepPre prog gEnv m0 os0 m os gwL :=
    ⟨hInv.toLibGlobalsOk, hinv, hmode, hfr, fun b hb => by
      obtain ⟨hno, h0, hne, hblk⟩ := hInv.strerrorValid hb
      exact ⟨fun hm => hno (hown b hm), h0, hne, hblk⟩, hInv.gzMsgSafe _ hhas⟩
  dsimp only [gzwaCloseWTail, gzwriteTU_fn_gzclose_w, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  refine gzwa_zeroIfD h Zc hctr HZr HZD rfl rfl (gzw_frozenStep_refl hstep)
    (fun b hb => by obtain ⟨blk, hbk, _⟩ := hinv.owned_heap b hb; exact lt_nextBlock_of_some hbk)
    (fun b hb hn => absurd hb hn)
    (fun k' hk' m4 os4 gw4 F4 hd4 hR4 hk'n => ?_) (fun m4 os4 gw4 F4 hd4 _ _ hR4 _ => ?_)
  · -- `ret = state->err;`
    have hb4 : gw4.gzBid = gwL.gzBid := F4.1.2.2.2.1
    have hinv4 := F4.1.2.2.2.2.2.1
    have hinv4' := hinv4
    rcases hinv4' with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, _, _, _, _, _, err, _, _,
      _, _, _, _, _, _, _, _, _, _, f11, _⟩
    rw [hb4] at hgz_blk hpath_f f11
    have hok_g := gzStateLayoutOK_of_init h
    have hsat : StructAt prog.tags m4 gwL.gzBid 0 gzStateSchema true
        (FieldVals.empty.set "err" (.int .i32 (BitVec.ofInt 32 err))) :=
      (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
        (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11).2.2
    rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcDiscardAssignVarCont_some]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
      ite_bool_false, ↓reduceIte, Sem.assignOpToBin?]
    refine ⟨rfl, ?_⟩
    refine vcCast_int rfl ⟨vst_int _, vcBindVal_int_intro ?_⟩
    dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    exact hk'n _ (H2 m os v owned gwL k m4 os4 gw4 _ hInv hhas hinv hmode hk F4 hd4 hR4)
  · exact H2 m os v owned gwL k m4 os4 gw4 (BitVec.ofInt 32 0) hInv hhas hinv hmode hk F4 hd4 hR4

/-- Named continuation: `gzclose_w` from `if (state->size) { … }` on (after both flushing calls). -/
def GzwaCloseWTail3HypC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (v : ClientView) (owned : BlockSet) (gw : GzWitness) (k : ContPost)
    (m5 : Mem) (os5 : OSState) (gw5 : GzWitness) (r : BitVec 32),
    ZlibInv prog gEnv m0 os0 v owned m os → gw.gzBid ∈ v.gzFiles → GzStateInv prog.tags gEnv m gw →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzclose_w (GzwaCloseWPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0]).onReturn →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5 →
    (∀ b ∈ gw.ownedList, b ∉ gw5.ownedList → m5.blocks b = none) →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaCloseWRegsR gw.gzBid (.int .i32 r), stack := [], mem := m5, os := os5 } (gzwaCloseWTail.drop 2)

/-- `if (gz_comp(state, Z_FINISH) == -1) ret = state->err;`. -/
theorem gzwa_cw_seg2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (GzwriteWr.GzCompPostC2 prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_comp" = some Cc.spec.toCallContract)
    (HCD : GzwaCompDropHyp prog gEnv m0 os0)
    (H3 : GzwaCloseWTail3HypC prog gEnv m0 os0 contracts) :
    GzwaCloseWTail2HypC prog gEnv m0 os0 contracts := by
  intro m os v owned gw k m4 os4 gw4 r0 hInv hhas hinv hmode hk F4 hd4 _
  have F4c := F4
  obtain ⟨⟨hlib4, _, _, hb4, _, hinv4, hmode4, hfresh4, _, hsv4, _, _, _, _, hms4⟩, _⟩ := F4c
  have hpre4 : GzWriteStepPre prog gEnv m0 os0 m4 os4 gw4 := ⟨hlib4, hinv4, hmode4, hfresh4, hsv4, hms4⟩
  have hargs4 : ([.ptr gw.gzBid 0, .int .i32 (BitVec.ofInt 32 4)] : List Val) =
      [.ptr gw4.gzBid 0, .int .i32 (BitVec.ofInt 32 4)] := by rw [hb4]
  dsimp only [gzwaCloseWTail, gzwriteTU_fn_gzclose_w, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_call_mk]
  unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_comp ?_
  (try dsimp only [CTy.unqual]); rw [hctr]
  refine ⟨Cc.sym_eq, Cc.retTy_eq.symm, by rw [Cc.paramTys_eq], Cc.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, show Sem.ofIntCast IntKind.i32 4 = Val.int IntKind.i32 (BitVec.ofInt 32 4)
    from rfl]
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [gzwa_coerce_comp Cc gw.gzBid (BitVec.ofInt 32 4)]
  dsimp only
  rw [Cc.pre_eq]
  refine ⟨by rw [hargs4]; exact gzwa_compPre hpre4 (by decide) (by decide), fun rv m5 os5 hpo => ?_⟩
  rw [Cc.post_eq, hargs4] at hpo
  have hpreF : GzWriteStepPreCore false prog gEnv m0 os0 m4 os4 gw4 :=
    ⟨hlib4, GzStateInvBase.weaken id id (fun _ => rfl) hinv4, hmode4, hfresh4, hsv4, hms4⟩
  obtain ⟨s, hs⟩ : ∃ s, readNatField? prog.tags m4 (.ptr gw4.gzBid 0) "gz_state" "size" = some s := by
    have hi := hinv4
    rcases hi with ⟨_, _, _, _, _, _, size, _, _, _, _, _, _, _, _, _, _, _, _, f3, _⟩
    exact ⟨size, f3⟩
  have key : ∃ gw5, FrozenGzWriteStepPostCore false prog gEnv m0 os0 m4 os4 gw4 m5 os5 gw5 ∧
      GzStateInvBase true true true prog.tags gEnv m5 gw5 := by
    by_cases hs0 : s = 0
    · subst hs0
      obtain ⟨gw5, _, S⟩ := hpo.2 gw4 _ rfl hpreF hs
      exact ⟨gw5, S, gzwa_comp_inv5 hinv4 hmode4 hpo.1.1.1.1 S (Or.inl hs)⟩
    · obtain ⟨gw5, _, hin5, hblk5, S⟩ := hpo.1.2 gw4 _ rfl hpreF s hs (by omega)
      exact ⟨gw5, S, gzwa_comp_inv5 hinv4 hmode4 hpo.1.1.1.1 S (Or.inr ⟨s, hs, by omega, hin5, hblk5⟩)⟩
  obtain ⟨gw5, S, hinv5⟩ := key
  have hdrop5 : ∀ b ∈ gw.ownedList, b ∉ gw5.ownedList → m5.blocks b = none := by
    have hnb4 : m.nextBlock ≤ m4.nextBlock := by obtain ⟨_, _, heff, _⟩ := F4.2; exact heff.1
    obtain ⟨_, _, heffS, _⟩ := S.2
    exact gzwa_drop_trans (fun b hb => by obtain ⟨blk, hbk, _⟩ := hinv.owned_heap b hb; exact lt_nextBlock_of_some hbk)
      hnb4 heffS hd4 (fun b hb hn => HCD m4 os4 gw4 _ _ m5 os5 gw5 hpo S b hb hn)
  have Ff : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5 :=
    GzwriteWr.gzww_step_setInv (gzw_frozenStepPost_trans F4 S) hinv5
  obtain ⟨r, hr'⟩ : ∃ r : BitVec 32, rv = .int .i32 r := by
    obtain ⟨_, _, r, _, _, hrv, _⟩ := hpo.1.1.1.1; exact ⟨r, hrv⟩
  subst hr'
  refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
  rw [Cc.retTy_eq]
  refine vcBinary_i32_eq (a := (r : BitVec IntKind.i32.bits)) (b := BitVec.ofInt IntKind.i32.bits (-1)) ?_
  by_cases hr1 : r = BitVec.ofInt 32 (-1)
  · subst hr1
    simp only [decide_true, ↓reduceIte]
    refine vcBranch_int_ne_zero (by decide) ?_
    -- `ret = state->err;`
    have hb5 : gw5.gzBid = gw.gzBid := Ff.1.2.2.2.1
    have hinv5' := hinv5
    rcases hinv5' with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, _, _, _, _, _, err, _, _,
      _, _, _, _, _, _, _, _, _, _, f11, _⟩
    rw [hb5] at hgz_blk hpath_f f11
    have hok_g := gzStateLayoutOK_of_init h
    have hsat : StructAt prog.tags m5 gw.gzBid 0 gzStateSchema true
        (FieldVals.empty.set "err" (.int .i32 (BitVec.ofInt 32 err))) :=
      (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
        (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11).2.2
    rw [vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcDiscardAssignVarCont_some]
    refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
      (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
    refine ⟨List.not_mem_nil, rfl, ?_⟩
    dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
      ite_bool_false, ↓reduceIte, Sem.assignOpToBin?]
    refine ⟨rfl, ?_⟩
    refine vcCast_int rfl ⟨vst_int _, vcBindVal_int_intro ?_⟩
    dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    exact H3 m os v owned gw k m5 os5 gw5 _ hInv hhas hinv hmode hk Ff hdrop5
  · have hne : decide (r.toInt = (BitVec.ofInt 32 (-1)).toInt) = false := by
      simp only [decide_eq_false_iff_not]; intro he; exact hr1 (BitVec.eq_of_toInt_eq he)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine vcBranch_int_eq_zero rfl ?_
    exact H3 m os v owned gw k m5 os5 gw5 r0 hInv hhas hinv hmode hk Ff hdrop5

end Zlib.Proof.GzwriteApi
