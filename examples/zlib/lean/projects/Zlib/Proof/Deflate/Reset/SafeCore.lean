import Zlib.Proof.Deflate.Reset.Safe

/-!
# `deflateReset`: `NULL`-aware core spec (`Zlib.Proof.DeflateResetSafeCore`)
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


theorem deflateResetCore_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fk : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateResetKeep
      (DeflateResetKeepCorePre prog gEnv m0 os0) (DeflateResetKeepCorePost prog gEnv m0 os0)) :
    vcFn prog zlibPointerConfig (deflateResetCoreSpecs h userExt fk)
      deflateTU_fn_deflateReset deflateResetAnn
      (DeflateResetCorePre prog gEnv m0 os0) (DeflateResetCorePost prog gEnv m0 os0) := by
  have hmain := deflateResetCoreNN_vcFn h userExt fk
  rw [vcFn_nonVoid rfl rfl rfl] at hmain ⊢
  intro m os args hty hlen hpre
  rcases hpre with ⟨hlib, rfl⟩ | hpre
  rotate_left
  · refine vcStmtGen_mono ?_ (hmain m os _ hty hlen hpre)
    exact ⟨fun _ hj => Or.inr hj, fun _ h => h, fun _ h => h, fun _ _ _ h => Or.inr h, fun _ _ h => h⟩
  have hsym_k : fk.spec.sym = "deflateResetKeep" := fk.sym_eq
  have hctr_k : (deflateResetCoreSpecs h userExt fk).toContracts "deflateResetKeep" = some fk.spec.toCallContract := by
    dsimp only [deflateResetCoreSpecs]
    rw [SpecEnv.toContracts_apply, ← hsym_k, Zlib.Proof.SpecEnv.insert_self]; rfl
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
      [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
    rw [fk.paramTys_eq, fk.variadic_eq]
    exact coerceCallArgs_singleton_scalar (Or.inl rfl)
  rw [hco]; dsimp only; rw [fk.pre_eq]
  refine ⟨Or.inl ⟨hlib, rfl⟩, ?_⟩
  intro rv1 m1 os1 hpo1
  rw [fk.post_eq] at hpo1
  rcases hpo1 with ⟨_, rfl, hlib1, ⟨r, rfl, hr⟩, hmu⟩ | ⟨⟨_, _, _, _, _, _, _, harg, hsp, _⟩, _⟩
  rotate_left
  · subst hsp; simp at harg
  have hr' : r = BitVec.ofInt 32 (-2) :=
    BitVec.eq_of_toInt_eq (by dsimp only [IntKind.bits] at *; rw [hr]; decide)
  subst hr'
  refine ⟨List.not_mem_nil, rfl, ?_⟩
  dsimp only [vcDiscardAssignStepCont, RegEnv.lookup, Sem.assignOpToBin?]
  lk_simp_r
  refine ⟨trivial, ?_⟩
  refine vcCast_of_pure (rv := .int .i32 (BitVec.ofInt 32 (-2)))
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]; rfl) ?_
  refine ⟨⟨_, rfl⟩, fun bv' hbv' => ?_⟩
  subst hbv'
  set_simp_r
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
  refine ⟨fun hc => False.elim (hc (by decide)), fun _ => ?_⟩
  rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
  unfold vcExprR
  rl_simp_r
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isVoid]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine vcCast_of_pure (rv := .int .i32 (BitVec.ofInt 32 (-2)))
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]; rfl) ?_
  dsimp only [SymState.exitFn, freeStack_nil]
  exact Or.inl ⟨rfl, rfl, hlib1, ⟨_, rfl, by decide⟩, hmu⟩

noncomputable def deflateResetCoreSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateReset
      (DeflateResetCorePre prog gEnv m0 os0) (DeflateResetCorePost prog gEnv m0 os0) := by
  refine FrozenCallSpec.of_vcFn_localEffect (deflateResetCoreSpecs h userExt (deflateResetKeepCoreSpec h userExt))
    deflateTU_fn_deflateReset deflateResetAnn
    (DeflateResetCorePre prog gEnv m0 os0) (DeflateResetCorePost prog gEnv m0 os0)
    h.prog_fns_deflateReset deflateResetAnn_erase
    (fun p hp => by simp [deflateTU_fn_deflateReset] at hp; subst hp; rfl)
    (Or.inl rfl) ?heff ?ext ?mono ?drop (deflateResetCore_vcFn h userExt _)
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
    · exact Or.inr (deflateReset_post_ext hle hblks hpo)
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
      · exact Or.inr (deflateReset_post_drop hslot hstk hp hpo)

end Zlib.Proof
