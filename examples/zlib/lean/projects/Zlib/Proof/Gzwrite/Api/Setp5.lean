import Zlib.Proof.Gzwrite.Api.Setp4
import Zlib.Proof.Gzwrite.Api.Flush4

/-! # `gzsetparams`: the `size` block (`Zlib.Proof.GzwriteApiSetp5`)

`if (state->size) { if (strm->avail_in && gz_comp(state, Z_BLOCK) == -1) return state->err;
deflateParams(strm, level, strategy); }`, then `gzwa_setp_tail4`.  The `deflateParams` call is against the frozen
`DP` spec; its pre at the call state and the re-established write step after its post are the narrowed obligation
`GzwaSetpDPHyp`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.GzwriteWr
set_option maxRecDepth 200000

/-- Narrowed obligation: `deflateParams(strm, level, strategy)` at a write step with `size > 0`. -/
def GzwaSetpDPHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (m5 : Mem) (os5 : OSState) (gw5 : GzWitness) (lv st : BitVec 32),
    GzStateInv prog.tags gEnv m gw → FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5 →
    (∃ sz, readNatField? prog.tags m5 (.ptr gw5.gzBid 0) "gz_state" "size" = some sz ∧ 0 < sz) →
    readIntField? prog.tags m5 (.ptr gw5.gzBid 0) "gz_state" "direct" = some 0 →
    DeflateParamsPre prog gEnv m0 os0 m5 os5 [.ptr gw5.gzBid 136, .int .i32 lv, .int .i32 st] ∧
    ∀ rv m6 os6, FrozenDeflateParamsPost prog gEnv m0 os0 m5 os5 [.ptr gw5.gzBid 136, .int .i32 lv, .int .i32 st]
      rv m6 os6 → ∃ gw6, FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m6 os6 gw6 ∧
        (GzwaRest prog.tags m5 gw5.gzBid → GzwaRest prog.tags m6 gw5.gzBid)

private theorem gzwa_readField_u32 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {schema : StructSchema} {stTag fld : String} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stTag) (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u32)
    (hrn : readNatField? tags m (.ptr b off) stTag fld = some n) :
    n < 2 ^ 32 ∧ readField? tags m (.ptr b off) stTag fld = some (.int .u32 (BitVec.ofNat IntKind.u32.bits n)) := by
  obtain ⟨hlt, hrv⟩ := readVal_u32_of_readNatField?_schema hok hty hf hfty hrn
  refine ⟨hlt, ?_⟩
  cases hrf : readField? tags m (.ptr b off) stTag fld with
  | none => unfold readNatField? at hrn; rw [hrf] at hrn; cases hrn
  | some v => rw [readVal_of_readField?_schema hok hty hf hrf] at hrv; rw [hrv]

private theorem gzwa_ofNat32_ne {n : Nat} (h0 : n ≠ 0) (hl : n < 2 ^ 32) :
    (BitVec.ofNat IntKind.u32.bits n) ≠ 0 := by
  intro hz; have := congrArg BitVec.toNat hz
  simp only [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt hl] at this; exact h0 this

theorem gzwa_coerce_dp {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {m : Mem}
    {Pre : Mem → OSState → List Val → Prop} {Post : Mem → OSState → List Val → Val → Mem → OSState → Prop}
    (C : FrozenCallSpec prog cfg ext Zlib.Deflate.deflateTU_fn_deflateParams Pre Post) (gz : BlockId)
    (lv st : BitVec 32) {sTy : CTy} :
    Sem.coerceCallArgs m C.spec.paramTys C.spec.variadic
      [(.ptr gz 136, sTy), (.int .i32 lv, .int .i32), (.int .i32 st, .int .i32)] =
      some [.ptr gz 136, .int .i32 lv, .int .i32 st] := by
  have hcast : ∀ x : BitVec 32, Sem.castVal m (.int .i32) (.int .i32 x) = some (.int .i32 x) :=
    fun x => (vst_int (k := .i32) x).castVal_self m
  rw [C.paramTys_eq, C.variadic_eq]
  dsimp only [Zlib.Deflate.deflateTU_fn_deflateParams, Sem.coerceCallArgs, CTy.isVoid, Bool.false_eq_true, ↓reduceIte,
    guard, Nat.reduceAdd, beq_self_eq_true, List.length, List.zip, List.zipWith, List.map, List.mapM, List.mapM.loop,
    List.reverse, List.reverseAux, bind, Option.bind, pure, Pure.pure]
  rw [hcast, hcast]; rfl

theorem gzwa_setp_dpCall {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (DP : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateParams
      (DeflateParamsPre prog gEnv m0 os0) (FrozenDeflateParamsPost prog gEnv m0 os0))
    {contracts : ContractEnv} (hdp : contracts "deflateParams" = some DP.spec.toCallContract)
    (HDP : GzwaSetpDPHyp prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} {lv st : BitVec 32} (hinv0 : GzStateInv prog.tags gEnv m gw)
    (k'' : ContPost) (m5 : Mem) (os5 : OSState) (gw5 : GzWitness)
    (F : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5)
    (hsz : ∃ sz, readNatField? prog.tags m5 (.ptr gw5.gzBid 0) "gz_state" "size" = some sz ∧ 0 < sz)
    (hdir : readIntField? prog.tags m5 (.ptr gw5.gzBid 0) "gz_state" "direct" = some 0)
    (hR5 : GzwaRest prog.tags m5 gw5.gzBid)
    (K : ∀ m6 os6 gw6, FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m6 os6 gw6 → GzwaRest prog.tags m6 gw.gzBid →
      k''.normal { regs := gzwaSetpRegs gw.gzBid lv st, stack := [], mem := m6, os := os6 }) :
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k''
      { regs := gzwaSetpRegs gw.gzBid lv st, stack := [], mem := m5, os := os5 }
      [.expr ((CExpr.var "deflateParams").call [CExpr.var "strm", CExpr.var "level", CExpr.var "strategy"])] := by
  have hbid : gw5.gzBid = gw.gzBid := F.1.2.2.2.1
  obtain ⟨hpre, hpost⟩ := HDP m os gw m5 os5 gw5 lv st hinv0 F hsz hdir
  rw [hbid] at hpre hpost hR5
  rw [vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
  unfold vcExprDiscard; unfold vcExprR; unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_deflateParams ?_
  (try dsimp only [CTy.unqual]); rw [hdp]
  refine ⟨DP.sym_eq, DP.retTy_eq.symm, by rw [DP.paramTys_eq], DP.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, List.cons_append, CTy.decay]
  rw [gzwa_coerce_dp DP gw.gzBid lv st]
  dsimp only
  rw [DP.pre_eq]
  refine ⟨hpre, fun rv m6 os6 hpo => ?_⟩
  rw [DP.post_eq] at hpo
  obtain ⟨gw6, F6, hR6⟩ := hpost rv m6 os6 hpo
  exact K m6 os6 gw6 F6 (hR6 hR5)

theorem gzwa_setp_tail3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {userExt : ExtHandler}
    (Cc : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) gzwriteTU_fn_gz_comp
      (GzCompPre prog gEnv m0 os0) (Zlib.Proof.Gzwrite.GzCompPostC2R prog gEnv m0 os0))
    (DP : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) Zlib.Deflate.deflateTU_fn_deflateParams
      (DeflateParamsPre prog gEnv m0 os0) (FrozenDeflateParamsPost prog gEnv m0 os0))
    {contracts : ContractEnv} (hctr : contracts "gz_comp" = some Cc.spec.toCallContract)
    (hdp : contracts "deflateParams" = some DP.spec.toCallContract)
    (HDP : GzwaSetpDPHyp prog gEnv m0 os0) :
    GzwaSetpTail3Hyp prog gEnv m0 os0 contracts := by
  intro m os gw lv st k m4 os4 gw4 hinv0 F hdir4 hrest4 hk
  have hbid : gw4.gzBid = gw.gzBid := F.1.2.2.2.1
  have hinv4 := F.1.2.2.2.2.2.1
  have hinv4' := hinv4
  rcases hinv4' with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, _, _, size, _, _, _, _, _, _, _, _, _, _,
    _, _, f3, _⟩
  have hok_g := gzStateLayoutOK_of_init h
  rw [hbid] at hgz_blk hpath_f f3
  have hsat : StructAt prog.tags m4 gw.gzBid 0 gzStateSchema true
      (FieldVals.empty.set "size" (.int .u32 (BitVec.ofNat IntKind.u32.bits size))) :=
    (gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
      (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl f3).2
  have hszlt := (readVal_u32_of_readNatField?_schema hok_g rfl (by gz_schema_field_tac) rfl f3).1
  dsimp only [gzwaSetpTail3, gzwriteTU_fn_gzsetparams, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.drop]
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk]
  gz_read h, hsat, "size"
  by_cases hs0 : size = 0
  · subst hs0
    refine vcBranch_int_eq_zero rfl ?_
    exact gzwa_setp_tail4 h hinv0 F hrest4 hk
  · refine vcBranch_int_ne_zero (gzwa_ofNat32_ne hs0 hszlt) ?_
    have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
    have hsz4 : readNatField? prog.tags m4 (.ptr gw4.gzBid 0) "gz_state" "size" = some size := by rw [hbid]; exact f3
    have hmode4 := F.1.2.2.2.2.2.2.1
    obtain ⟨nI, aI, hnI, haI⟩ : ∃ nI aI, readField? prog.tags m4 (.ptr gw4.gzBid 136) "z_stream_s" "next_in" = some nI ∧
        readNatField? prog.tags m4 (.ptr gw4.gzBid 136) "z_stream_s" "avail_in" = some aI := by
      have hi := hinv4
      rcases hi with ⟨_, _, _, _, mode, _, size', _, _, _, _, _, _, _, _, _, _, f1, _, f3', _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwrite⟩
      rw [hmode4] at f1; cases f1; rw [hsz4] at f3'; cases f3'
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hinC, _⟩ := hwrite ⟨Nat.pos_of_ne_zero hs0, rfl⟩
      obtain ⟨nI, aI, h1, h2, _⟩ := hinC rfl
      exact ⟨nI, aI, h1, h2⟩
    have hrf := gzwa_readField_u32 (zStreamLayoutOK_of_init h) rfl (by gz_schema_field_tac) rfl haI
    rw [hbid] at hrf
    have Kfin : ∀ m6 os6 gw6, FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m6 os6 gw6 →
        GzwaRest prog.tags m6 gw.gzBid →
        vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
          (SymState.exitBlock { regs := gzwaSetpRegs gw.gzBid lv st, stack := [], mem := m6, os := os6 }
            (gzwaSetpRegs gw.gzBid lv st).length 0) gzwaSetpTail4 := fun m6 os6 gw6 F6 hR6 => by
      rw [symState_exitBlock_mk]
      simp only [List.length_cons, List.length_nil, Nat.sub_self, List.drop_zero, List.take_zero, List.map_nil, hfs]
      exact gzwa_setp_tail4 h hinv0 F6 hR6 hk
    rw [vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_logAnd_mk]
    refine vcExprR_arrow_readField?_schema (zStreamLayoutOK_of_init h) (x := "strm") (stTag := "z_stream_s")
      (pty := gzwStrmTy) (sty := .typedef "z_stream" (.structTy "z_stream_s")) rfl (by decide) (by decide) rfl rfl rfl
      (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _) (by decide) hrf.2 ?_
    by_cases ha0 : aI = 0
    · subst ha0
      refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
      exact gzwa_setp_dpCall h DP hdp HDP hinv0 _ m4 os4 gw4 F ⟨size, hsz4, Nat.pos_of_ne_zero hs0⟩ (by rw [hbid]; exact hdir4)
        (by rw [hbid]; exact hrest4) (fun m6 os6 gw6 F6 hR6 => Kfin m6 os6 gw6 F6 hR6)
    · refine vcBranch_int_ne_zero (gzwa_ofNat32_ne ha0 hrf.1) ?_
      have hpre4 : GzWriteStepPre prog gEnv m0 os0 m4 os4 gw4 := gzww_pre_of_post F.1
      obtain ⟨hlib4, _, _, hfresh4, hsv4, hms4⟩ := hpre4
      have hargs4 : ∀ fl : BitVec 32, ([.ptr gw.gzBid 0, .int .i32 fl] : List Val) = [.ptr gw4.gzBid 0, .int .i32 fl] :=
        fun _ => by rw [hbid]
      rw [vcExprR_binary_mk, vcExprR_call_mk]
      unfold vcExprR
      dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
      refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_comp ?_
      (try dsimp only [CTy.unqual]); rw [hctr]
      refine ⟨Cc.sym_eq, Cc.retTy_eq.symm, by rw [Cc.paramTys_eq], Cc.variadic_eq.symm, ?_⟩
      rw [vcCallArgs_cons_mk, vcExprR_var_mk]
      dsimp only [RegEnv.lookup, List.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]
      rw [vcVarCont_some]
      refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
      rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
      dsimp only [List.nil_append, List.cons_append, CTy.decay]
      rw [show Sem.ofIntCast IntKind.i32 5 = Val.int IntKind.i32 (5 : BitVec 32) from rfl,
        gzwa_coerce_comp Cc gw.gzBid _]
      dsimp only
      rw [Cc.pre_eq]
      refine ⟨by rw [hargs4]; exact gzwa_compPre ⟨hlib4, hinv4, hmode4, hfresh4, hsv4, hms4⟩ (by decide) (by decide),
        fun rv m5 os5 hpo => ?_⟩
      rw [Cc.post_eq, hargs4] at hpo
      have hrest5 : GzwaRest prog.tags m5 gw4.gzBid :=
        gzwa_rest_compC h ⟨hlib4, hinv4, hmode4, hfresh4, hsv4, hms4⟩
          (gzwa_compPre ⟨hlib4, hinv4, hmode4, hfresh4, hsv4, hms4⟩ (by decide) (by decide)) hpo (by rw [hbid]; exact hrest4)
      replace hpo := hpo.1
      have hpreF : GzWriteStepPreCore false prog gEnv m0 os0 m4 os4 gw4 :=
        ⟨hlib4, GzStateInvBase.weaken id id (fun _ => rfl) hinv4, hmode4, hfresh4, hsv4, hms4⟩
      obtain ⟨gw5, _, hin5, hblk5, S⟩ := hpo.1.2 gw4 _ rfl hpreF size hsz4 (Nat.pos_of_ne_zero hs0)
      have hinv5 := gzwa_comp_inv5 hinv4 hmode4 hpo.1.1.1.1 S (Or.inr ⟨size, hsz4, Nat.pos_of_ne_zero hs0, hin5, hblk5⟩)
      have Ff : FrozenGzWriteStepPost prog gEnv m0 os0 m os gw m5 os5 gw5 :=
        gzww_step_setInv (gzw_frozenStepPost_trans F S) hinv5
      obtain ⟨gwA, flA, r, gwA', hargsA, hrv, _, _, hfldsA, _, _, hcaseA, hstepA⟩ := hpo.1.1.1.1
      have hA : gwA.gzBid = gw4.gzBid := by
        simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargsA; exact hargsA.1.symm
      have hsz5 : ∃ sz, readNatField? prog.tags m5 (.ptr gw5.gzBid 0) "gz_state" "size" = some sz ∧ 0 < sz := by
        refine ⟨size, ?_, Nat.pos_of_ne_zero hs0⟩
        have hb5 : gw5.gzBid = gwA'.gzBid := by rw [S.1.2.2.2.1, hstepA.2.2.2.1, hA]
        rw [hb5]
        exact (hcaseA size nI aI (by rw [hA]; exact hsz4) (Nat.pos_of_ne_zero hs0) (by rw [hA]; exact hnI)
          (by rw [hA]; exact haI)).2.1
      have hdir5 : readIntField? prog.tags m5 (.ptr gw5.gzBid 0) "gz_state" "direct" = some 0 := by
        have hb5 : gw5.gzBid = gwA'.gzBid := by rw [S.1.2.2.2.1, hstepA.2.2.2.1, hA]
        unfold readIntField? at hdir4 ⊢
        rw [hb5, hfldsA "direct" (by simp), hA, hbid]; exact hdir4
      subst hrv
      refine vcExprR_neg_lit (by decide) (by decide) (by decide) (by decide) ?_
      rw [Cc.retTy_eq]
      refine vcBinary_i32_eq (a := (r : BitVec IntKind.i32.bits)) (b := BitVec.ofInt IntKind.i32.bits (-1))
        (a' := r) (b' := BitVec.ofInt 32 (-1)) (ha := ⟨rfl⟩) (hb := ⟨rfl⟩) ?_
      by_cases hr : r = BitVec.ofInt 32 (-1)
      · subst hr
        simp only [decide_true, ↓reduceIte]
        refine vcBranch_int_ne_zero (by decide) (vcBranch_int_ne_zero (by decide) ?_)
        exact gzwa_setp_ret_err h hinv0 Ff (by rw [← hbid]; exact hrest5) hk
      · split
        · rename_i hc; exact absurd (BitVec.eq_of_toInt_eq (of_decide_eq_true hc)) hr
        refine vcBranch_int_eq_zero rfl (vcBranch_int_eq_zero rfl ?_)
        have hb5' : gw5.gzBid = gw4.gzBid := S.1.2.2.2.1
        exact gzwa_setp_dpCall h DP hdp HDP hinv0 _ m5 os5 gw5 Ff hsz5 hdir5 (by rw [hb5']; exact hrest5)
          (fun m6 os6 gw6 F6 hR6 => Kfin m6 os6 gw6 F6 hR6)

end Zlib.Proof.GzwriteApi
