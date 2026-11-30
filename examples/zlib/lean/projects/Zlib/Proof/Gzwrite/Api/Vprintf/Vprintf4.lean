import Zlib.Proof.Gzwrite.Api.Vprintf.Vprintf3
import Zlib.Proof.Gzwrite.LowerRest

/-! # `gzvprintf`, segment 5 (`Zlib.Proof.GzwriteApiVprintf4`)

`ret = gz_vacate(state); if (state->err) { if (ret && state->again) { … } if (!state->again) return state->err; }`
(`gzwa_vp_seg4`), against a `gz_vacate` spec with the corrected post `GzwaVacatePostR`: the frozen post, the coherent
step from the caller's witness (W1), and "a call from a rest point returns 0" (line 350 of the patched source:
`next_in == NULL` or `next_in + avail_in ≤ in + size`).  The latter two are lower-layer facts (named spec `V`).
With a rest point at the call the stalled branch (`ret == 1`) is unreachable; the continuation
`GzwaVprintfTail6HypC` starts at `if (strm->avail_in == 0) …` with a rest point. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Corrected `gz_vacate` post (lower-layer obligation). -/
def GzwaVacatePostR (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenGzVacatePost prog gEnv m0 os0 m os args ret m' os' ∧
  (∀ gw : GzWitness, args = [.ptr gw.gzBid 0] → GzWriteStepPre prog gEnv m0 os0 m os gw →
    ∃ gw', gw'.gzBid = gw.gzBid ∧ FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m' os' gw') ∧
  (∀ gz, args = [.ptr gz 0] → GzwaRest prog.tags m gz → ret = .int .i32 0)

abbrev gzwaVprintfRegsR (gz : BlockId) (fmtPtr rv : Val) : RegEnv :=
  [("strm", .ptr gz 136, gzwStrmTy), ("state", .ptr gz 0, .typedef "gz_statep" (.ptr gzStateAnonTy)),
    ("next", .undef, (CTy.int .i8).ptr), ("ret", rv, .int .i32), ("len", .undef, .int .i32),
    ("va", .vaList true, CTy.vaList), ("format", fmtPtr, (CTy.int .i8).const_.ptr),
    ("file", .ptr gz 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))]

/-- `return state->err;` after a coherent step. -/
theorem gzwa_vp_ret_errR {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {contracts : ContractEnv}
    {m : Mem} {os : OSState} {gw : GzWitness} {fmtPtr : Val} {k : ContPost} {m4 : Mem} {os4 : OSState}
    {gw4 : GzWitness} {rv : Val} (hinv0 : GzStateInv prog.tags gEnv m gw)
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m4 os4 gw4)
    (hR : GzwaRest prog.tags m gw.gzBid → GzwaRest prog.tags m4 gw.gzBid)
    (hk : k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn) :
    vcStmtGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsR gw.gzBid fmtPtr rv, stack := [], mem := m4, os := os4 }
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
  exact gzwa_vprintfPost_of_step hinv0 F hR

/-- Named continuation: `gzvprintf` from `if (strm->avail_in == 0) strm->next_in = state->in;` on, at a rest point. -/
def GzwaVprintfTail6HypC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fmtPtr : Val) (k : ContPost) (m5 : Mem) (os5 : OSState)
    (gw5 : GzWitness),
    GzStateInv prog.tags gEnv m gw → SafeFmtString m fmtPtr →
    DisjointFrom fmtPtr (fun b => b ∈ gw.ownedList ∨ b = os.errnoBlk ∨ os.strerrorBlk = some b) →
    FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5 →
    (∃ s, readNatField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "size" = some s ∧ 0 < s) →
    readIntField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 →
    GzwaRest prog.tags m5 gw.gzBid →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzvprintf (GzwaVprintfPostC prog gEnv m0 os0) m os
      [.ptr gw.gzBid 0, fmtPtr, .vaList true]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := gzwaVprintfRegsR gw.gzBid fmtPtr (.int .i32 0), stack := [], mem := m5, os := os5 }
      (gzwaVprintfTail.drop 6)

theorem gzwa_vp_seg4 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (V : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_vacate
      (GzVacatePre prog gEnv m0 os0) (Zlib.Proof.GzwVacatePostR prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_vacate" = some V.spec.toCallContract)
    (H6 : GzwaVprintfTail6HypC prog gEnv m0 os0 contracts) :
    GzwaVprintfTail4HypC prog gEnv m0 os0 contracts := by
  intro m os gw fmtPtr k m2 os2 gw2 hinv hfmt hdj F2 hsz2 hsk2 hR2 hrest hk
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  obtain ⟨s, hs, hpos⟩ := hsz2
  have hb2 : gw2.gzBid = gw.gzBid := F2.1.2.2.2.1
  have hstep2 : GzWriteStepPre prog gEnv m0 os0 m2 os2 gw2 := GzwriteWr.gzww_pre_of_post F2.1
  dsimp only [gzwaVprintfTail, gzwriteTU_fn_gzvprintf, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcDiscardAssignVarCont_some, vcExprR_call_mk]
  unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_vacate ?_
  (try dsimp only [CTy.unqual]); rw [hctr]
  refine ⟨V.sym_eq, V.retTy_eq.symm, by rw [V.paramTys_eq], V.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  have hco : Sem.coerceCallArgs m2 V.spec.paramTys V.spec.variadic [(.ptr gw.gzBid 0, CTy.ptr gzStateAnonTy)] =
      some [.ptr gw.gzBid 0] := by
    rw [V.paramTys_eq, V.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨gw.gzBid, 0, rfl⟩)
  rw [hco]
  dsimp only
  rw [V.pre_eq]
  refine ⟨⟨gw2, s, by rw [hb2], hstep2, by rw [hb2]; exact hs, hpos⟩, fun rv m5 os5 hpo => ?_⟩
  rw [V.post_eq] at hpo
  have hr0 : rv = .int .i32 0 := hpo.2.2.1 gw.gzBid rfl (hR2 hrest)
  subst hr0
  have hrest5 : GzwaRest prog.tags m5 gw.gzBid := Zlib.Proof.Gzwrite.gzw_vacatePost_rest0 hpo.1
  obtain ⟨gw5, hb5, F5⟩ := hpo.2.1 gw2 (by rw [hb2]) hstep2
  have F25 := gzw_frozenStepPost_trans F2 F5
  obtain ⟨⟨gwv, r, gwv', hargsv, _, _, hstepv, hszv, hskv, _⟩, _⟩ := hpo.1
  have hgv : gwv.gzBid = gw.gzBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsv; exact hargsv.symm
  have hgv' : gwv'.gzBid = gw.gzBid := hstepv.2.2.2.1.trans hgv
  rw [hgv', hgv] at hszv hskv
  have hsz5 : readNatField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "size" = some s := by rw [hszv]; exact hs
  have hsk5 : readIntField? prog.tags m5 (.ptr gw.gzBid 0) "gz_state" "skip" = some 0 := by rw [hskv]; exact hsk2
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true,
    ite_bool_false, ↓reduceIte, Sem.assignOpToBin?]
  refine ⟨rfl, ?_⟩
  refine vcCast_int rfl ⟨vst_int _, vcBindVal_int_intro ?_⟩
  dsimp only [RegEnv.set, List.map, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  -- `if (state->err) { … }`
  have hb5' : gw5.gzBid = gw.gzBid := F25.1.2.2.2.1
  have hinv5 := F25.1.2.2.2.2.2.1
  have hinv5' := hinv5
  rcases hinv5' with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, _, _, _, again, _, _, _, _, err, _, _,
    _, _, _, _, _, f6, _, _, _, _, f11, _, _, _⟩
  rw [hb5'] at hgz_blk hpath_f f11 f6
  have hok_g := gzStateLayoutOK_of_init h
  have hsat : StructAt prog.tags m5 gw.gzBid 0 gzStateSchema true
      ((FieldVals.empty.set "err" (.int .i32 (BitVec.ofInt 32 err))).set "again" (.int .i32 (BitVec.ofInt 32 again))) :=
    ((gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
      (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11).2.2).withField
      (by gz_schema_field_tac) (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f6).2.2
  have K6 := H6 m os gw fmtPtr k m5 os5 gw5 hinv hfmt hdj F25 ⟨s, hsz5, hpos⟩ hsk5 hrest5 hk
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "err" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  by_cases he0 : BitVec.ofInt 32 err = 0
  · rw [he0]; exact vcBranch_int_eq_zero rfl K6
  refine vcBranch_int_ne_zero he0 ?_
  rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk, vcExprR_unary_mk]
  refine vcExprR_arrow_gzState h rfl (by decide) hsat (by gz_schema_field_tac : gzStateSchema.field? "again" = some _)
    (by decide) (fun _ hp => by cases hp) (by vc_field_vals_tac) ?_
  refine (vcUnary_int_mk .logNot .i32 (BitVec.ofInt 32 again) _).mpr ⟨trivial, ?_⟩
  dsimp only [vcUnBody]
  split
  · refine vcBranch_int_ne_zero (by decide) ?_
    exact gzwa_vp_ret_errR h hinv F25 (fun _ => hrest5) hk
  · refine vcBranch_int_eq_zero rfl ?_
    simp only [SymState.exitBlock, List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero,
      List.map_nil, hfs]
    exact K6

end Zlib.Proof.GzwriteApi
