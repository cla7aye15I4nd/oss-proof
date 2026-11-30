import Zlib.Proof.Gzwrite.Api.Flush2

/-! # `gzflush` body, segment 4: `if (state->skip && gz_zero(state) == -1) return state->err;`
(`Zlib.Proof.GzwriteApiFlush3`)

Against a coherent `gz_zero` spec `Zc` (post `GzwriteWr.GzZeroPostC`, finding W1), from the named continuation
`GzwaFlushTail4Hyp` (`(void)gz_comp(state, flush); return state->err;`), whose explicit state is a coherent write
step from the entry witness. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Statements 7.. of the annotated `gzflush` body. -/
def gzwaFlushTail4 : List AnnStmt :=
  match annotateCStmt {} gzwriteTU_fn_gzflush.body with
  | .block ss => ss.drop 7
  | _ => []

/-- Named continuation (segment 5): `(void)gz_comp(state, flush); return state->err;`. -/
def GzwaFlushTail4Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fl : BitVec 32) (k : ContPost) (m4 : Mem) (os4 : OSState)
    (gw4 : GzWitness),
    GzStateInv prog.tags gEnv m gw →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m4 os4 gw4 →
    0 ≤ fl.toInt → fl.toInt ≤ 4 → GzwaRest prog.tags m4 gw.gzBid →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzflush (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [.ptr gw.gzBid 0, .int .i32 fl]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)),
          ("flush", .int .i32 fl, .int .i32), ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))],
        stack := [], mem := m4, os := os4 } gzwaFlushTail4

/-- `return state->err` after a coherent write step meets `GzwaPost`. -/
theorem gzwa_flush_ret_err {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {m : Mem} {os : OSState} {gw : GzWitness} {fl : BitVec 32} {k : ContPost} {m4 : Mem} {os4 : OSState}
    {gw4 : GzWitness} (hinv0 : GzStateInv prog.tags gEnv m gw)
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m4 os4 gw4) (hR : GzwaRest prog.tags m4 gw.gzBid)
    (hk : k.onReturn = (fnEntryPost gzwriteTU_fn_gzflush (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [.ptr gw.gzBid 0, .int .i32 fl]).onReturn) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)),
          ("flush", .int .i32 fl, .int .i32), ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))],
        stack := [], mem := m4, os := os4 }
      (.returnStmt (some (.arrow (.var "state") "err"))) := by
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hbid4 : gw4.gzBid = gw.gzBid := F.1.2.2.2.1
  have hinv4 := F.1.2.2.2.2.2.1
  rcases hinv4 with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, _, _, _, _, _, err, _, _,
    _, _, _, _, _, _, _, _, _, _, f11, _, _, _⟩
  rw [hbid4] at hgz_blk hpath_f f11
  have hok_g := gzStateLayoutOK_of_init h
  have hsat : StructAt prog.tags m4 gw.gzBid 0 gzStateSchema true
      (FieldVals.empty.set "err" (.int .i32 (BitVec.ofInt 32 err))) :=
    (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
      (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11).2.2
  rw [vcStmtGen_returnStmt_some_mk]
  gz_read h, hsat, "err"
  refine vcReturn_int rfl ?_
  dsimp only [SymState.exitFn, List.map]; rw [hk, hfs]
  refine ⟨⟨_, rfl⟩, Or.inr ⟨gw.gzBid, rfl, fun gw0 hb0 hi0 => ?_⟩⟩
  cases gzWitness_eq_of_inv hb0 hi0 hinv0
  exact ⟨_, F, hR⟩

/-- Segment 4. -/
theorem gzwa_flush_tail3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (Zc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_zero
      (GzZeroPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzZeroPostCR prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_zero" = some Zc.spec.toCallContract)
    (HZr : GzwaZeroRestHyp prog gEnv m0 os0)
    (HT4 : GzwaFlushTail4Hyp prog gEnv m0 os0 contracts) :
    GzwaFlushTail3Hyp prog gEnv m0 os0 contracts := by
  intro m os gw fl k m3 _ hinv0 _ _ _ F _ h0 h4 hrest3 hk
  have F0 := F
  obtain ⟨⟨hlib3, _, _, _, _, hinv3, hmode3, hfresh3, _, hsv3, _, _, _, _, hms3⟩, _⟩ := F
  have hpre3 : GzWriteStepPre prog gEnv m0 os0 m3 os { gw with msg? := none } :=
    ⟨hlib3, hinv3, hmode3, hfresh3, hsv3, hms3⟩
  have hinv3' := hinv3
  rcases hinv3' with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, _, _, _, _, skip, _, _, _,
    _, _, _, _, _, _, _, _, _, f10, _, _, _, _⟩
  have hok_g := gzStateLayoutOK_of_init h
  obtain ⟨_, _, hsv⟩ := readVal_i64_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f10
  have hsat : StructAt prog.tags m3 gw.gzBid 0 gzStateSchema true
      (FieldVals.empty.set "skip" (.int .i64 (BitVec.ofInt 64 skip))) :=
    (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac) hsv
  dsimp only [gzwaFlushTail3, gzwriteTU_fn_gzflush, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk]
  gz_read h, hsat, "skip"
  by_cases hs0 : BitVec.ofInt 64 skip = 0
  · refine vcBranch_int_eq_zero hs0 (vcBranch_int_eq_zero rfl ?_)
    exact HT4 m os gw fl k m3 os { gw with msg? := none } hinv0 F0 h0 h4 hrest3 hk
  · refine vcBranch_int_ne_zero hs0 ?_
    rw [vcExprR_binary_mk, vcExprR_call_mk]
    unfold vcExprR
    dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
    refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_zero ?_
    (try dsimp only [CTy.unqual]); rw [hctr]
    refine ⟨Zc.sym_eq, Zc.retTy_eq.symm, by rw [Zc.paramTys_eq], Zc.variadic_eq.symm, ?_⟩
    rw [vcCallArgs_cons_mk, vcExprR_var_mk]
    dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
    rw [vcVarCont_some]
    refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
    rw [vcCallArgs_nil_mk]
    dsimp only [List.nil_append, CTy.decay]
    have hco : Sem.coerceCallArgs m3 Zc.spec.paramTys Zc.spec.variadic [(.ptr gw.gzBid 0, CTy.ptr gzStateAnonTy)] =
        some [.ptr gw.gzBid 0] := by
      rw [Zc.paramTys_eq, Zc.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨gw.gzBid, 0, rfl⟩)
    rw [hco]
    dsimp only
    rw [Zc.pre_eq]
    refine ⟨⟨{ gw with msg? := none }, rfl, hpre3⟩, fun rv m4 os4 hpo => ?_⟩
    rw [Zc.post_eq] at hpo
    have hrest4 : GzwaRest prog.tags m4 gw.gzBid := HZr m3 os { gw with msg? := none } _ m4 os4 ⟨_, rfl, hpre3⟩ hpo hrest3
    replace hpo := hpo.1
    obtain ⟨gw4, _, F4, _⟩ := hpo.2 { gw with msg? := none } rfl hpre3
    have F34 := gzw_frozenStepPost_trans F0 F4
    obtain ⟨r, hrv⟩ : ∃ r : BitVec 32, rv = .int .i32 r := by
      obtain ⟨⟨⟨_, r, _, _, hrv, _⟩, _⟩, _⟩ := hpo; exact ⟨r, hrv⟩
    subst hrv
    refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
    rw [Zc.retTy_eq]
    refine vcBinary_i32_eq (a := (r : BitVec IntKind.i32.bits)) (b := BitVec.ofInt IntKind.i32.bits (-1)) ?_
    by_cases hr : r = BitVec.ofInt 32 (-1)
    · subst hr
      simp only [decide_true, ↓reduceIte]
      refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
      exact gzwa_flush_ret_err h hinv0 F34 hrest4 hk
    · have hne : decide (r.toInt = (BitVec.ofInt 32 (-1)).toInt) = false := by
        simp only [decide_eq_false_iff_not]; intro he; exact hr (BitVec.eq_of_toInt_eq he)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
      exact HT4 m os gw fl k m4 os4 gw4 hinv0 F34 h0 h4 hrest4 hk

end Zlib.Proof.GzwriteApi
