import Zlib.Proof.DeflateResetKeepInv
import Zlib.Proof.DeflateInitEndSafe

/-!
# `deflateReset`: `NULL`-aware core specs and public API safety (`Zlib.Proof.DeflateResetSafe`)

`DeflateResetKeepPre` / `DeflateResetPre` exclude `strm == Z_NULL`, but the contract's
`stream_alive` admits it (`deflateStateCheck` then makes both functions return `Z_STREAM_ERROR`).
The `*Core*` predicates add that case.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

local macro "lk_simp_r" : tactic => `(tactic|
  simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "set_simp_r" : tactic => `(tactic|
  simp only [RegEnv.set_cons, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "rd_arrow_r " hs:term " , " hv:term : tactic => `(tactic| (
  apply sh1_vcExprR_arrow $hs
  focus reg_lookup_tac
  focus decide
  focus str_not_mem_tac
  focus rfl
  focus rfl
  focus deflate_schema_field_tac
  focus decide
  focus (intro _p _hp; cases _hp)
  focus exact $hv))

local macro "rl_simp_r" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

def DeflateResetKeepCorePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  (LibGlobalsOk prog gEnv m0 os0 m os ∧ args = [.null]) ∨ DeflateResetKeepPre prog gEnv m0 os0 m os args

def DeflateResetKeepCorePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  (args = [.null] ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
    (∃ r, ret = .int .i32 r ∧ r.toInt = -2) ∧ MemBlocksUnchanged m m') ∨
  FrozenDeflateResetKeepPost prog gEnv m0 os0 m os args ret m' os'

def DeflateResetCorePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  (LibGlobalsOk prog gEnv m0 os0 m os ∧ args = [.null]) ∨ DeflateResetPre prog gEnv m0 os0 m os args

def DeflateResetCorePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  (args = [.null] ∧ os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
    (∃ r, ret = .int .i32 r ∧ r.toInt = -2) ∧ MemBlocksUnchanged m m') ∨
  FrozenDeflateResetPost prog gEnv m0 os0 m os args ret m' os'

theorem deflateResetKeepCore_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (deflateResetKeepSpecs h userExt)
      deflateTU_fn_deflateResetKeep deflateResetKeepAnn
      (DeflateResetKeepCorePre prog gEnv m0 os0) (DeflateResetKeepCorePost prog gEnv m0 os0) := by
  have hmain := deflateResetKeep_vcFn_of h userExt
    (rkSeg2_of_seg3 h userExt (rkSeg3_of_seg4 h userExt
      (rkSeg4_of h userExt (rkSeg5_holds h userExt)
        (rkSeg6_of h userExt (rkAsm_of h (rkReadyObl_holds h) (rkInvObl_holds h))))))
  rw [vcFn_nonVoid rfl rfl rfl] at hmain ⊢
  intro m os args hty hlen hpre
  rcases hpre with ⟨hlib, rfl⟩ | hpre
  rotate_left
  · refine vcStmtGen_mono ?_ (hmain m os _ hty hlen hpre)
    exact ⟨fun _ hj => Or.inr hj, fun _ h => h, fun _ h => h, fun _ _ _ h => Or.inr h, fun _ _ h => h⟩
  let fchk := deflateStateCheckSpec h userExt
  have hsym_chk : fchk.spec.sym = "deflateStateCheck" := fchk.sym_eq
  have hsym_tr : (Zlib.Proof.TreesBuild.trInitSpec h userExt).spec.sym = "_tr_init" :=
    (Zlib.Proof.TreesBuild.trInitSpec h userExt).sym_eq
  have hsym_ad : (adler32_vcTermSpec (ext := zlibExt userExt) h.base).sym = "adler32" := rfl
  have hsym_cr : (crc32ProtoCallSpec (ext := zlibExt userExt) h.base).sym = "crc32" := rfl
  have hctr_chk : (deflateResetKeepSpecs h userExt).toContracts "deflateStateCheck" =
      some fchk.spec.toCallContract := by
    dsimp only [deflateResetKeepSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_tr]; decide),
      Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_cr]; decide), Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_ad]; decide),
      ← hsym_chk, Zlib.Proof.SpecEnv.insert_self]; rfl
  dsimp only [deflateTU_fn_deflateResetKeep, deflateResetKeepAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [h.prog_fnStatics_deflateResetKeep, List.nil_append, h.globalEnv_eq]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl (by decide) (by decide)
    h.prog_fnProtos_deflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [hctr_chk]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym_chk, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
  vc_steps
  have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
      [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
    rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
  rw [hco]; dsimp only; rw [fchk.pre_eq]
  refine ⟨⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
  intro rv_chk m_chk os_chk hpo_chk
  rw [fchk.post_eq] at hpo_chk
  rcases hpo_chk with ⟨hmu, rfl, hlib', _, hargs', hdisj⟩
  injection hargs' with hp'; subst hp'
  have hrv1 : rv_chk = .int .i32 1 := by
    rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
    · exact hr
    · simp [DeflateStateCheckReady, readField?] at hbad
  subst hrv1
  vc_steps
  exact ⟨fun _ => ⟨⟨by decide, by decide⟩, Or.inl ⟨rfl, rfl, hlib', ⟨_, rfl, by decide⟩, hmu⟩⟩,
    fun hc => False.elim (hc (by decide))⟩

noncomputable def deflateResetKeepCoreSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateResetKeep
      (DeflateResetKeepCorePre prog gEnv m0 os0) (DeflateResetKeepCorePost prog gEnv m0 os0) := by
  refine FrozenCallSpec.of_vcFn_localEffect (deflateResetKeepSpecs h userExt)
    deflateTU_fn_deflateResetKeep deflateResetKeepAnn
    (DeflateResetKeepCorePre prog gEnv m0 os0) (DeflateResetKeepCorePost prog gEnv m0 os0)
    h.prog_fns_deflateResetKeep deflateResetKeepAnn_erase
    (fun p hp => by simp [deflateTU_fn_deflateResetKeep] at hp; subst hp; rfl)
    (Or.inl rfl) ?heff ?ext ?mono ?drop (deflateResetKeepCore_vcFn h userExt)
  case heff =>
    rintro m_clean m m' os os' args rv bs hslot hpre hpost
    rcases hpost with ⟨rfl, rfl, _, _, hmu⟩ | hpost
    · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
        LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
    rcases hpre with ⟨_, rfl⟩ | ⟨_, _, sb_c, soff_c, _, rfl, rfl, htc, _, _, _⟩
    · rcases hpost with ⟨_, _, _, _, hargF, _⟩; cases hargF
    rcases hpost with ⟨_, sb, soff, dwF, hargF, hallocF, heff⟩
    injection hargF with e2; injection e2 with e2a e2b; subst sb_c soff_c
    rcases htc with ⟨_, _, sblk0, hps, hsblk0, _⟩; cases hps
    refine ⟨_, _, _, _, heff, fun x hx => ⟨fun ht => ?_, fun hm => ?_⟩⟩
    · rcases ht with ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr
      dsimp only at hrb; subst hrb; exact hslot.not_mem_of_some hsblk0 hx
    · obtain ⟨b0, hb0, hk0, _⟩ := DeflateAllocInv.owned_heap hallocF x hm
      obtain ⟨sbk, hsbk, hsk⟩ := hslot.is_stack _ hx
      rw [hb0] at hsbk; cases hsbk; rw [hk0] at hsk; cases hsk
  case ext =>
    rintro m0' m1 m2 os0' os' args rv hle hblks hpo
    rcases hpo with ⟨ha, hos, hlib, hr, hmu⟩ | hpo
    · exact Or.inl ⟨ha, hos, LibGlobalsOk.congr_blocks hblks hlib, hr,
        ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩⟩
    · exact Or.inr (deflateResetKeep_post_ext hle hblks hpo)
  case mono =>
    rintro m_clean m os args bs hslot (⟨hlib, rfl⟩ | hp)
    · exact Or.inl ⟨hslot.libGlobalsOk hlib, rfl⟩
    · exact Or.inr (deflateResetPre_mono hslot hp)
  case drop =>
    rintro m_clean m m_after os os' args rv bs hslot hstk hp hpo
    rcases hpo with ⟨rfl, hos, hlib_a, hr, hmu⟩ | hpo
    · rcases hp with ⟨hlib_c, _⟩ | ⟨_, _, _, _, _, hba, hbad, _⟩
      · exact Or.inl ⟨rfl, hos, hslot.drop_libGlobalsOk hlib_c (hos ▸ hlib_a), hr,
          hslot.drop_memBlocksUnchanged hmu⟩
      · injection hba with hba'; subst hba'; cases hbad
    · rcases hp with ⟨_, rfl⟩ | hp
      · rcases hpo with ⟨_, _, _, _, hargF, _⟩; cases hargF
      · exact Or.inr (deflateResetKeep_post_drop h hslot hstk hp hpo)

noncomputable def deflateResetCoreSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fk : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateResetKeep
      (DeflateResetKeepCorePre prog gEnv m0 os0) (DeflateResetKeepCorePost prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      (lmInitSpec h userExt).spec)
    fk.spec

theorem deflateResetCoreNN_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fk : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateResetKeep
      (DeflateResetKeepCorePre prog gEnv m0 os0) (DeflateResetKeepCorePost prog gEnv m0 os0)) :
    vcFn prog zlibPointerConfig (deflateResetCoreSpecs h userExt fk)
      deflateTU_fn_deflateReset deflateResetAnn
      (DeflateResetPre prog gEnv m0 os0) (FrozenDeflateResetPost prog gEnv m0 os0) := by
  let fl := lmInitSpec h userExt
  have hsym_k : fk.spec.sym = "deflateResetKeep" := fk.sym_eq
  have hsym_l : fl.spec.sym = "lm_init" := fl.sym_eq
  have hctr_k : (deflateResetCoreSpecs h userExt fk).toContracts "deflateResetKeep" = some fk.spec.toCallContract := by
    dsimp only [deflateResetCoreSpecs]
    rw [SpecEnv.toContracts_apply, ← hsym_k, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_l : (deflateResetCoreSpecs h userExt fk).toContracts "lm_init" = some fl.spec.toCallContract := by
    dsimp only [deflateResetCoreSpecs]
    rw [SpecEnv.toContracts_apply, Zlib.Proof.SpecEnv.insert_ne _ _ (by rw [hsym_k]; decide),
      ← hsym_l, Zlib.Proof.SpecEnv.insert_self]; rfl
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ hpre
  have hpre' := hpre
  rcases hpre with ⟨hlib, strmPtr, sb, soff, dw, rfl, rfl, htc, halloc, hsb, hfresh⟩
  dsimp only [deflateTU_fn_deflateReset, deflateResetAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  rw [h.prog_fnStatics_deflateReset, List.nil_append, h.globalEnv_eq]
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_int, alignofTy_int, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk, vcExprDiscard_assign_var_mk]
  rl_simp_r
  rw [vcDiscardAssignVarCont_some, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl (by decide) (by decide)
    h.prog_fnProtos_deflateResetKeep ?_
  dsimp only [CTy.unqual]; rw [hctr_k]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym_k, fk.retTy_eq.symm, by rw [fk.paramTys_eq], fk.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  rl_simp_r
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  have hco : Sem.coerceCallArgs m fk.spec.paramTys fk.spec.variadic
      [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] =
      some [.ptr sb soff] := by
    rw [fk.paramTys_eq, fk.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
  rw [hco]; dsimp only; rw [fk.pre_eq]
  refine ⟨Or.inr hpre', ?_⟩
  intro rv1 m1 os1 hpo1
  rw [fk.post_eq] at hpo1
  rcases hpo1 with ⟨hbad, _⟩ | hpo1
  · simp at hbad
  have hrv1 : rv1 = .int .i32 0 := hpo1.1.1
  have hos1 : os1 = os := hpo1.1.2.1
  subst hrv1 hos1
  have hpo1' := hpo1
  rcases hpo1 with ⟨⟨_, _, hlib1, strmPtr1, sb1, soff1, dw1, harg1, hsp1, halloc0, hready1, _, _, _, _, _, _, _, _,
    hpres1, _, _, _⟩, _⟩
  injection harg1 with e1; rw [hsp1] at e1; injection e1 with e1a e1b; subst sb1 soff1
  subst hsp1
  have hdw : dw1 = dw := DeflateWitness.unique_of_alloc
    (Val.ptr.inj (Option.some.inj (halloc0.2.1.1.symm.trans halloc.2.1.1))).1 halloc0 halloc
  subst hdw
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, Sem.assignOpToBin?]
  lk_simp_r
  refine ⟨trivial, ?_⟩
  refine vcCast_of_pure (rv := .int .i32 0)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
  refine ⟨⟨_, rfl⟩, fun bv' hbv' => ?_⟩
  subst hbv'
  set_simp_r
  -- `if (ret == Z_OK) lm_init(strm->state);`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  rl_simp_r
  rw [vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  refine ⟨trivial, ?_⟩
  unfold vcBranch vcTruthy
  dsimp only
  refine ⟨fun _ => ?_, fun hc => False.elim (hc (by decide))⟩
  have htc1 := typedCell_of_meta_dr hpres1.1 htc
  have hok_s := zStreamLayoutOK_of_init h
  have hst_rv := readVal_of_readField?_schema hok_s rfl (by deflate_schema_field_tac) hready1.1.2.1.1
  have hs1 := (typedCell_to_structAt_zStream h htc1).withField (fld := "state") (by deflate_schema_field_tac)
    (by exact hst_rv)
  rw [vcStmtGen_expr_mk, vcExprDiscard_call_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl (by decide) (by decide) h.prog_fnProtos_lm_init ?_
  dsimp only [CTy.unqual]; rw [hctr_l]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym_l, fl.retTy_eq.symm, by rw [fl.paramTys_eq], fl.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk]
  rd_arrow_r hs1 , (FieldVals.set_self _ _ _)
  rw [vcCallArgs_nil_mk]
  dsimp only [List.nil_append, CTy.decay]
  have hco2 : Sem.coerceCallArgs m1 fl.spec.paramTys fl.spec.variadic
      [(.ptr dw1.stBid 0, .ptr (.structTy "internal_state"))] = some [.ptr dw1.stBid 0] := by
    rw [fl.paramTys_eq, fl.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inr ⟨_, _, rfl⟩)
  rw [hco2]; dsimp only; rw [fl.pre_eq]
  refine ⟨⟨hlib1, .ptr dw1.stBid 0, .ptr sb soff, sb, soff, dw1, rfl, rfl, rfl, hready1, hsb⟩, ?_⟩
  intro rv2 m2 os2 hpo2
  rw [fl.post_eq] at hpo2
  have hrv2 : rv2 = .void := hpo2.1.1
  have hos2 : os2 = os1 := hpo2.1.2.1
  subst hrv2 hos2
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  unfold vcExprR
  rl_simp_r
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isVoid]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine vcCast_of_pure (rv := .int .i32 0)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
  dsimp only [SymState.exitFn, freeStack_nil]
  exact deflateReset_post h halloc hsb hpo1' hpo2


end Zlib.Proof
