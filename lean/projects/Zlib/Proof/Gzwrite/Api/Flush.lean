import Zlib.Proof.Gzwrite.Api.Step
import Zlib.Proof.Gzlib.SeekRew
import Zlib.Proof.Gzwrite.Api.Rest

/-! # `gzflush` body, segment 1 (`Zlib.Proof.GzwriteApiFlush`)

`gzwa_flush_vc`: the `vcFn` of `gzflush` against `GzwaPre … GzwaExtraI32` / `GzwaPost … GzwaRetI32`, proved for
the `file == NULL` return, the `state = (gz_statep)file` assignment and the mode / error test
`state->mode != GZ_WRITE || (state->err != Z_OK && !state->again)` (both `return Z_STREAM_ERROR` exits: no effect),
from the named continuation `GzwaFlushTailHyp`: the remaining statements `gzwaFlushTail`
(`gz_error(state, Z_OK, NULL); if (flush < 0 || flush > Z_FINISH) return Z_STREAM_ERROR;
if (state->skip && gz_zero(state) == -1) return state->err; (void)gz_comp(state, flush); return state->err;`)
from the explicit state predicate: write-mode handle with the `GzwaPre` facts and `err == 0 ∨ again != 0`. -/

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Statements 4.. of the annotated `gzflush` body. -/
def gzwaFlushTail : List AnnStmt :=
  match annotateCStmt {} gzwriteTU_fn_gzflush.body with
  | .block ss => ss.drop 4
  | _ => []

/-- Named continuation: the `gzflush` tail from the state after the mode / error test. -/
def GzwaFlushTailHyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fl : BitVec 32) (k : ContPost),
    LibGlobalsOk prog gEnv m0 os0 m os → GzStateInv prog.tags gEnv m gw →
    HeapBlocksFreshFromLib m0 os0 gw.ownedList → OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList) →
    GzStrmMsgSafe prog.tags m os gw.gzBid →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
    (∀ err again, readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "err" = some err →
      readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "again" = some again → err = 0 ∨ again ≠ 0) →
    GzwaRest prog.tags m gw.gzBid →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzflush (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [.ptr gw.gzBid 0, .int .i32 fl]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)),
          ("flush", .int .i32 fl, .int .i32), ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))],
        stack := [], mem := m, os := os } gzwaFlushTail

private theorem gzwa_i32_toInt {x : Int} (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem gzwa_flush_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (specs : SpecEnv prog zlibPointerConfig (zlibExt userExt))
    (HT : GzwaFlushTailHyp prog gEnv m0 os0 specs.toContracts) :
    vcFn prog zlibPointerConfig specs gzwriteTU_fn_gzflush (annotateCStmt {} gzwriteTU_fn_gzflush.body)
      (GzwaPre prog gEnv m0 os0 0 GzwaExtraI32) (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) := by
  rw [vcFn_nonVoid (ty := .int .i32) rfl rfl rfl]
  rintro m os args _ _ ⟨hlib, file, hfile, hcase⟩
  have hx : ∃ fl : BitVec 32, args = [file, .int .i32 fl] := by
    rcases hcase with ⟨_, hx⟩ | ⟨_, _, _, _, _, _, hx, _⟩ <;> exact hx
  obtain ⟨fl, rfl⟩ := hx
  change vcStmt prog zlibPointerConfig _ (prog.fnStatics "gzflush" ++ prog.globalEnv) _ _ _ _
  rw [h.prog_fnStatics_gzflush, List.nil_append]
  dsimp only [gzwriteTU_fn_gzflush, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, fnEntryState, fnEntryPost]
  simp only [List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  have hfs : ∀ mm : Mem, mm.freeStack [] = mm := fun mm => by cases mm; simp [Mem.freeStack]
  have hfn_ne : file ≠ .undef := by
    rcases hcase with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact Val.noConfusion
  gz_file_entry hfn_ne
  rcases hcase with ⟨rfl, _⟩ | ⟨gw, rfl, hgz_inv, hfresh, hstrv, hmsafe, _, hrest⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_ne_zero (by decide) ?_)
    unfold vcStmtGen
    refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
    dsimp only [SymState.exitFn, List.map]; rw [hfs]
    exact ⟨⟨_, rfl⟩, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩
  · refine vcBinary_ptr_eq_null rfl rfl (vcBranch_int_eq_zero rfl ?_)
    gz_assign_state
    have hinv0 := hgz_inv
    rcases hgz_inv with ⟨_, hgz_blk, ⟨_, _, _, hpath_f⟩, _, mode, _, size, _, _, again, _, _, _, skip, err, _, _,
      f1, _, f3, _, _, f6, _, _, _, f10, f11, _, _, b1, _⟩
    have hok_g := gzStateLayoutOK_of_init h
    obtain ⟨he1, he2, hev⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f11
    obtain ⟨ha1, ha2, hav⟩ := readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f6
    have hsat : StructAt prog.tags m gw.gzBid 0 gzStateSchema true
        (((FieldVals.empty.set "mode" (.int .i32 (BitVec.ofInt 32 mode))).set "err" (.int .i32 (BitVec.ofInt 32 err))).set
          "again" (.int .i32 (BitVec.ofInt 32 again))) :=
      (((gzState_to_structAt_empty h hgz_blk hpath_f).withField (by gz_schema_field_tac)
        (readVal_i32_of_readIntField?_schema hok_g rfl (by gz_schema_field_tac) rfl f1).2.2).withField
        (by gz_schema_field_tac) hev).withField (by gz_schema_field_tac) hav
    have hei := gzwa_i32_toInt he1 he2
    have hai := gzwa_i32_toInt ha1 ha2
    have hret2 : ∀ (k1 : ContPost) (r1 : RegEnv),
        k1.onReturn = (fnEntryPost gzwriteTU_fn_gzflush (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
          [.ptr gw.gzBid 0, .int .i32 fl]).onReturn →
        vcStmtGen true prog zlibPointerConfig specs.toContracts prog.globalEnv (.int .i32) k1
          { regs := r1, stack := [], mem := m, os := os }
          (.returnStmt (some (.paren (.unary .neg (.lit 2))))) := fun k1 r1 hk1 => by
      unfold vcStmtGen
      refine vcExprR_neg_lit_paren (by decide) (by decide) (by decide) (by decide) (vcReturn_i32 ?_)
      dsimp only [SymState.exitFn, List.map]; rw [hk1, hfs]
      exact ⟨⟨_, rfl⟩, Or.inl ⟨OSLocalEffect.refl m os, rfl⟩⟩
    gz_cons
    rcases b1 with rfl | rfl
    · refine vcStmt_if_logOr_pure (P := true) (Q := false) ?_ (fun hc => by cases hc) (fun _ => hret2 _ _ rfl)
        (fun hc => by cases hc)
      unfold vcExprR; gz_read h, hsat, "mode"; unfold vcExprR; refine vcBinary_i32_ne ?_; exact ⟨by decide, rfl⟩
    · refine vcStmt_if_logOr_pure (P := false) (Q := decide (err ≠ 0) && decide (again = 0)) ?_ (fun _ => ?_)
        (fun _ => hret2 _ _ rfl) (fun _ hQ => ?_)
      · unfold vcExprR; gz_read h, hsat, "mode"; unfold vcExprR; refine vcBinary_i32_ne ?_; exact ⟨by decide, rfl⟩
      · rw [vcExprR_paren_mk, vcExprR_logAnd_mk]
        unfold vcExprR; gz_read h, hsat, "err"; unfold vcExprR; refine vcBinary_i32_ne ?_
        dsimp only [IntKind.bits]; rw [hei, show (BitVec.ofInt 32 0).toInt = 0 by decide]
        by_cases he0 : err = 0
        · subst he0; exact vcBranch_int_eq_zero rfl ⟨by simp, rfl⟩
        · simp only [he0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
          refine vcBranch_int_ne_zero (by decide) ?_
          rw [vcExprR_unary_mk]; gz_read h, hsat, "again"
          refine (vcUnary_int_mk .logNot .i32 (BitVec.ofInt 32 again) _).mpr ⟨trivial, ?_⟩
          dsimp only [vcUnBody]
          by_cases ha0 : again = 0
          · subst ha0; exact vcBranch_int_ne_zero (by decide) ⟨by simp, rfl⟩
          · have hne : BitVec.ofInt 32 again ≠ 0 := fun hz => ha0 (by
              have := congrArg BitVec.toInt hz; rw [hai] at this; simpa using this)
            split
            · rename_i hz; exact absurd (beq_iff_eq.mp hz) hne
            · exact vcBranch_int_eq_zero rfl ⟨by simp [ha0], rfl⟩
      · exact HT m os gw fl _ hlib hinv0 hfresh hstrv hmsafe f1
          (fun e a he ha => by
            rw [f11] at he; cases he; rw [f6] at ha; cases ha
            by_cases h0 : err = 0
            · exact Or.inl h0
            · exact Or.inr (fun ha0 => by simp [h0, ha0] at hQ)) hrest rfl

end Zlib.Proof.GzwriteApi

namespace Zlib.Proof.GzwriteApi
open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Gzwrite Zlib.Proof Zlib.Proof.GzlibCore
set_option maxRecDepth 200000

/-- Statements 5.. of the annotated `gzflush` body (after `gz_error(state, Z_OK, NULL);`). -/
def gzwaFlushTail2 : List AnnStmt :=
  match annotateCStmt {} gzwriteTU_fn_gzflush.body with
  | .block ss => ss.drop 5
  | _ => []

/-- Named continuation (segment 3): the `gzflush` tail after `gz_error(state, Z_OK, NULL)`, from the explicit state
`m3`: `msg` cleared (`{gw with msg? := none}`), `err = 0`, the effect confined to bytes `[120, 136)` of the
`gz_state` block plus freeing the old message. -/
def GzwaFlushTail2Hyp (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (contracts : ContractEnv) : Prop :=
  ∀ (m : Mem) (os : OSState) (gw : GzWitness) (fl : BitVec 32) (k : ContPost) (m3 : Mem),
    LibGlobalsOk prog gEnv m0 os0 m os → GzStateInv prog.tags gEnv m gw →
    HeapBlocksFreshFromLib m0 os0 gw.ownedList → OsStrerrorValid m0 m os (fun b => b ∈ gw.ownedList) →
    readIntField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
    LibGlobalsOk prog gEnv m0 os0 m3 os → GzStateInv prog.tags gEnv m3 { gw with msg? := none } →
    OSLocalEffect m m3 os os [(gw.gzBid, 120, 136)] (fun _ => False) (fun _ => False) (fun b => gw.msg? = some b) →
    readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 →
    readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "err" = some 0 →
    GzwaRest prog.tags m3 gw.gzBid →
    k.onReturn = (fnEntryPost gzwriteTU_fn_gzflush (GzwaPost prog gEnv m0 os0 0 GzwaRetI32) m os
      [.ptr gw.gzBid 0, .int .i32 fl]).onReturn →
    vcStmtListGen true prog zlibPointerConfig contracts prog.globalEnv (.int .i32) k
      { regs := [("state", .ptr gw.gzBid 0, .typedef "gz_statep" (.ptr gzStateAnonTy)),
          ("flush", .int .i32 fl, .int .i32), ("file", .ptr gw.gzBid 0, .typedef "gzFile" (.ptr (.structTy "gzFile_s")))],
        stack := [], mem := m3, os := os } gzwaFlushTail2

/-- Segment 2: `gz_error(state, Z_OK, NULL);` -/
theorem gzwa_flush_tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) {contracts : ContractEnv}
    (hlu_e : contracts "gz_error" = some (gz_errorCoreSpec h userExt).spec.toCallContract)
    (HT2 : GzwaFlushTail2Hyp prog gEnv m0 os0 contracts) :
    GzwaFlushTailHyp prog gEnv m0 os0 contracts := by
  intro m os gw fl k hlib hinv0 hfresh hstrv _ hmode _ hrest hk
  dsimp only [gzwaFlushTail, gzwriteTU_fn_gzflush, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.drop]
  have hgz_inv := hinv0
  rcases hgz_inv with ⟨hnd, hgz_blk, ⟨plen, ⟨pblk, hpb_m, hpk_m, hpp_m, _, _⟩, hplen_m, hpath_f⟩, hmsg_m,
    mode, _, size, want, _, _, past, _, _, skip, err, xHave, xPos, f1, _, f3, f4, _, _, f7, _, _, f10, f11, f12, f13,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, _, hsz0, hread0, hwrite0⟩
  have hm31 : mode = 31153 := Option.some.inj (f1.symm.trans hmode)
  have hgz_ne_err : gw.gzBid ≠ os.errnoBlk := by
    rw [hlib.2.2.errnoBlkEq]; exact (hfresh gw.gzBid (by simp [GzWitness.ownedList])).2
  have hpath_ne_gz : gw.pathBid ≠ gw.gzBid := fun heq => by
    dsimp only [GzWitness.ownedList] at hnd; exact (List.nodup_cons.mp hnd).1 (by simp [heq])
  have hmb_ne : ∀ mb, gw.msg? = some mb → mb ≠ gw.gzBid ∧ mb ≠ gw.pathBid := fun mb hmb => by
    dsimp only [GzWitness.ownedList] at hnd; rw [hmb] at hnd; simp only [Option.toList_some, List.cons_append] at hnd
    have ⟨h1, h2⟩ := List.nodup_cons.mp hnd; have ⟨h3, _⟩ := List.nodup_cons.mp h2
    exact ⟨fun he => h1 (by simp [he]), fun he => h3 (by simp [he])⟩
  rw [vcStmtListGen_cons_mk]; unfold vcStmtGen; unfold vcExprDiscard; unfold vcExprR; unfold vcExprR
  dsimp only [RegEnv.lookup, List.lookup, CTy.unqual, String.reduceBEq, ↓reduceIte]
  refine vcVarCont_fnProto h (by decide) (by decide) h.prog_fnProtos_gz_error ?_; (try dsimp only [CTy.unqual]); rw [hlu_e]
  refine ⟨(gz_errorCoreSpec h userExt).sym_eq, (gz_errorCoreSpec h userExt).retTy_eq.symm,
    by rw [(gz_errorCoreSpec h userExt).paramTys_eq], (gz_errorCoreSpec h userExt).variadic_eq.symm, ?_⟩
  (try dsimp only); rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  dsimp only [RegEnv.lookup, String.reduceBEq, ite_bool_true, ite_bool_false, ↓reduceIte]; rw [vcVarCont_some]
  refine ⟨rfl, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_cons_mk, vcExprR_lit_mk, vcCallArgs_nil_mk]
  change match Sem.coerceCallArgs m (gz_errorCoreSpec h userExt).spec.paramTys (gz_errorCoreSpec h userExt).spec.variadic
      [(.ptr gw.gzBid 0, .ptr gzStateAnonTy), (.int .i32 0, .int .i32), (.int .i32 0, .int .i32)] with
    | some coerced => _ | none => False
  rw [coerceCallArgs_gz_error_ok_null h userExt gw.gzBid, (gz_errorCoreSpec h userExt).pre_eq,
    (gz_errorCoreSpec h userExt).post_eq]
  refine ⟨⟨hlib, .ptr gw.gzBid 0, 0, .null, gw.gzBid, gw.pathBid, gw.msg?, rfl, rfl, hgz_blk,
    fun b hb => hfresh b (by
      simp only [List.mem_cons, List.mem_append, GzWitness.ownedList] at hb ⊢
      rcases hb with rfl | rfl | hm
      · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hm))))),
    hpath_f, ⟨pblk, hpb_m, hpk_m, hpp_m, plen, hplen_m⟩, ⟨err, f11, ?_⟩, hpath_ne_gz, hmb_ne, Or.inl rfl,
    fun _ hc => by cases hc⟩, ?_⟩
  · cases hmg : gw.msg? with
    | none => rw [hmg] at hmsg_m; exact Or.inl hmsg_m
    | some mb =>
      rw [hmg] at hmsg_m; obtain ⟨ml, ⟨mblk, hmb, hmk, hmp, _, _⟩, hml, hmf⟩ := hmsg_m
      exact ⟨b2.1 (by simp [hmg]), hmf, mblk, hmb, hmk, hmp, ml, hml⟩
  · rintro _ m3 os3 ⟨rfl, hos3, _, _, _, gbe, _, mbe?, mbe'?, hargs_e, hst_e, _, heff_e, hnull_e, hmn_e, hfr_e, _, herr_e⟩
    subst os3; injection hargs_e with h1 hr1; subst h1; injection hst_e with hgb; subst hgb
    injection hr1 with h2 hr2; cases h2; injection hr2 with h3 _; subst h3
    obtain ⟨hmbe'_none, _⟩ := hnull_e rfl; subst hmbe'_none
    have hmbe_eq : mbe? = gw.msg? := by
      cases hme : mbe? with
      | none =>
        cases hmg : gw.msg? with
        | none => rfl
        | some mb0 =>
          exfalso; rw [hmg] at hmsg_m
          exact (hmn_e hme).elim (fun hn => by rw [hmsg_m.choose_spec.2.2] at hn; cases hn)
            (fun hm4 => by rw [f11] at hm4; cases hm4; exact b2.1 (by simp [hmg]) rfl)
      | some mb =>
        obtain ⟨hmf2, _, _⟩ := hfr_e mb hme
        cases hmg : gw.msg? with
        | none => exfalso; rw [hmg] at hmsg_m; rw [hmsg_m] at hmf2; cases hmf2
        | some mb0 => rw [hmg] at hmsg_m; rw [hmsg_m.choose_spec.2.2] at hmf2; cases hmf2; rfl
    subst hmbe_eq
    have heff3 : OSLocalEffect m m3 os os [(gw.gzBid, 120, 136)] (fun _ => False) (fun _ => False)
        (fun b => gw.msg? = some b) :=
      heff_e.mono (fun _ _ hc => hc) (fun _ hc => hc) (fun _ hc => hc) (fun _ hc => by cases hc)
    obtain ⟨e3, he3, _, _, hne3, hmsg3⟩ := herr_e; have he3_0 : e3 = 0 := hne3 rfl; subst he3_0
    have hgz_not_msg : ¬ (gw.msg? = some gw.gzBid) := fun hm => (hmb_ne gw.gzBid hm).1 rfl
    have hpr_e := fun (fld : String) (fd : FieldDesc) (hf : gzStateSchema.field? fld = some fd)
        (hd : 136 ≤ fd.off ∨ fd.off + fd.sz ≤ 120) =>
      readField?_gz_of_osLocalEffect h heff3 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl) hf
        (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; exact hd)
    have hmode3 : readIntField? prog.tags m3 (.ptr gw.gzBid 0) "gz_state" "mode" = some 31153 := by
      unfold readIntField?; rw [hpr_e "mode" _ (by gz_schema_field_tac) (by decide)]; exact hmode
    have hdisj : ∀ r ∈ [(gw.gzBid, 120, 136)], (r.2.2 ≤ 24 ∨ 44 ≤ r.2.1) ∧ (r.2.2 ≤ 48 ∨ 88 ≤ r.2.1) ∧
        (r.2.2 ≤ 96 ∨ 112 ≤ r.2.1) ∧ (r.2.2 ≤ 136 ∨ 144 ≤ r.2.1) ∧ (r.2.2 ≤ 148 ∨ 248 ≤ r.2.1) := by
      intro r hr; simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide
    have hgz_inv3 : GzStateInv prog.tags gEnv m3 { gw with msg? := none } := by
      refine gzStateInv_of_gz_mut (clearMsg := true) (wantN := want) (past' := past) (skip' := skip) (err' := 0)
        (xHaveN := xHave) (xPos' := xPos)
        h hlib hinv0 hfresh (heff3.congr_freed fun _ => by simp) rfl
        (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rfl) hdisj
        (by unfold readNatField?; rw [hpr_e "want" _ (by gz_schema_field_tac) (by decide)]; exact f4)
        (by unfold readIntField?; rw [hpr_e "past" _ (by gz_schema_field_tac) (by decide)]; exact f7)
        (by unfold readIntField?; rw [hpr_e "skip" _ (by gz_schema_field_tac) (by decide)]; exact f10)
        he3
        (by unfold readNatField?; rw [readField?_eq_of_osLocalEffect_ranges heff3 hgz_blk.choose_spec.1 hgz_ne_err
              hgz_not_msg (fun _ => rfl) (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_have) (by decide)
              (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; rw [sizeofTy_int]; dsimp only; decide)]
            exact f12)
        (by unfold readIntField?; rw [readField?_eq_of_osLocalEffect_ranges heff3 hgz_blk.choose_spec.1 hgz_ne_err
              hgz_not_msg (fun _ => rfl) (h.base.prog_tags_eq ▸ fieldLayout_gzFile_s_pos) (by decide)
              (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; rw [sizeofTy_typedef, sizeofTy_int]; dsimp only; decide)]
            exact f13)
        (fun hm => by rw [hmode] at hm; cases hm)
        hmsg3 b3 b4 (fun sz0 hs0 => by rw [f3] at hs0; cases hs0; exact b5) ⟨b6, b7, b8, b9, fun _ => b10 hm31⟩
        (fun hs0 => by
          rw [f3] at hs0; cases hs0
          exact ⟨(hsz0 rfl).2.2.2.1, by
            unfold readNatField?
            rw [readField?_strm_of_osLocalEffect h heff3 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl)
              (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
              (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide)]
            exact (hsz0 rfl).2.2.2.2.2.1⟩)
        (fun _ _ _ hmr0 => by rw [hmode] at hmr0; cases hmr0)
        (fun sz0 hs0 hpos hmw0 => by
          rw [f3] at hs0; cases hs0
          exact ⟨(hwrite0 ⟨hpos, hm31⟩).2.1, fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide,
            fun r hr => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide⟩)
    have hlib3 : LibGlobalsOk prog gEnv m0 os0 m3 os :=
      OSLocalEffect.to_libGlobalsOk hlib heff3 (fun b hm0b _ => ⟨fun ht => by
          obtain ⟨r, hr, hrx⟩ := ht; simp only [List.mem_singleton] at hr; subst hr
          have hn0 := (hfresh gw.gzBid (by simp [GzWitness.ownedList])).1
          rw [← hrx] at hm0b; cases hm0 : m0.blocks gw.gzBid <;> simp [hm0] at hm0b hn0,
        id, fun hf => by
          have hn0 := (hfresh b (by simp [GzWitness.ownedList, hf])).1
          cases hm0 : m0.blocks b <;> simp [hm0] at hm0b hn0, fun _ => rfl⟩) (fun _ => rfl)
    have hrest3 : GzwaRest prog.tags m3 gw.gzBid := GzwaRest.of_fields
      (fun fld hfld => by
        rcases hfld with rfl | rfl | rfl
        · exact hpr_e "size" _ (by gz_schema_field_tac) (by decide)
        · exact hpr_e "mode" _ (by gz_schema_field_tac) (by decide)
        · exact hpr_e "in" _ (by gz_schema_field_tac) (by decide))
      (fun fld hfld => by
        rcases hfld with rfl | rfl
        · exact readField?_strm_of_osLocalEffect h heff3 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl)
            (by gz_schema_field_tac : zStreamSchema.field? "next_in" = some _)
            (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide)
        · exact readField?_strm_of_osLocalEffect h heff3 hgz_blk.choose_spec.1 hgz_ne_err hgz_not_msg (fun _ => rfl)
            (by gz_schema_field_tac : zStreamSchema.field? "avail_in" = some _)
            (fun r hr _ => by simp only [List.mem_singleton] at hr; subst hr; dsimp only; decide)) hrest
    exact HT2 m os gw fl k m3 hlib hinv0 hfresh hstrv hmode hlib3 hgz_inv3 heff3 hmode3 he3 hrest3 hk

end Zlib.Proof.GzwriteApi
