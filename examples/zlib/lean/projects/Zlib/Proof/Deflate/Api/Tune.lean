import Zlib.Proof.Deflate.Api.Inv

/-!
# `deflateTune` (`ContractSafe`) (`Zlib.Proof.DeflateApiTune`)
-/

namespace Zlib.Proof.DeflateApi

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

set_option hygiene false in
macro "shb_eq_step' " shb:ident " , " fld:term : tactic => `(tactic| (
  apply shb_vc_assign_eq $shb $fld
  focus deflate_schema_field_tac
  focus rfl
  focus (first | rfl | (simp only [bv_toInt_zero, Int.zero_add]; rfl))
  focus decide
  focus (first | symheap_mh_tac | (intro _p _hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at _hp; rcases _hp with rfl; right; decide))
  focus (simp only [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast,
      IntKind.signed, IntKind.bits, valIntNum, BitVec.ofInt_ofNat,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl)
  focus (simp only [ValScalarTyped, CTy.unqual]; first | exact ⟨_, rfl⟩ | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩ | exact True.intro)
  clear $shb; intro m_cur $shb
  try dsimp only [symState_regs_mk, symState_stack_mk, symState_mem_mk, symState_os_mk]))

/-- `DeflateStateInv` is preserved by dropping stack blocks disjoint from the stream. -/
theorem DeflateStateInv.drop {tags : TypeEnv} {gEnv : Env} {m_after : Mem} {bs : List BlockId}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hown : ∀ b ∈ dw.ownedList, b ∉ bs) (hsb : sb ∉ bs)
    (h : DeflateStateInv tags gEnv m_after (.ptr sb soff) dw) :
    DeflateStateInv tags gEnv (dropBlks m_after bs) (.ptr sb soff) dw := by
  have hsb_drop := dropBlks_blocks_not_mem m_after bs hsb
  exact DeflateStateInv'.congr_blocks (fun b hb => dropBlks_blocks_not_mem m_after bs (hown b hb))
    ⟨readField?_congr_block tags hsb_drop, readField?_congr_block tags hsb_drop,
     readField?_congr_block tags hsb_drop, readField?_congr_block tags hsb_drop,
     readNatField?_congr_block tags hsb_drop⟩ h

/-- `DeflateStateInv` congruence when all blocks agree. -/
theorem DeflateStateInv.congr_all {tags : TypeEnv} {gEnv : Env} {m1 m2 : Mem}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (h : DeflateStateInv tags gEnv m1 (.ptr sb soff) dw) :
    DeflateStateInv tags gEnv m2 (.ptr sb soff) dw :=
  DeflateStateInv'.congr_blocks (fun b _ => hblks b)
    ⟨readField?_congr_block tags (hblks sb), readField?_congr_block tags (hblks sb),
     readField?_congr_block tags (hblks sb), readField?_congr_block tags (hblks sb),
     readNatField?_congr_block tags (hblks sb)⟩ h

/-- Post-state shape shared by `deflateTune` / `deflateSetHeader`. -/
def StMutPost (prog : Prog) (gEnv : Env) (m : Mem) (os : OSState) (strmPtr : Val) (m' : Mem) : Prop :=
  MemBlocksUnchanged m m' ∨
  ∃ sb soff dw, strmPtr = .ptr sb soff ∧
    DeflateStateInv prog.tags gEnv m strmPtr dw ∧
    DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
    LocalEffect m m' os os [] (fun b => b = dw.stBid) (fun _ => False) (fun _ => False) ∧
    (DeflateRestSlack prog.tags m dw → DeflateRestSlack prog.tags m' dw)

theorem StMutPost.ext {prog : Prog} {gEnv : Env} {m m1 m2 : Mem} {os : OSState} {strmPtr : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (h : StMutPost prog gEnv m os strmPtr m1) : StMutPost prog gEnv m os strmPtr m2 := by
  rcases h with hmu | ⟨sb, so, dw, rfl, hdw, hdw', heff, hslk⟩
  · exact Or.inl ⟨Nat.le_trans hmu.1 hle, fun b => (hblks b).trans (hmu.2 b)⟩
  · exact Or.inr ⟨sb, so, dw, rfl, hdw, DeflateStateInv.congr_all hblks hdw', heff.post_ext hle hblks,
      fun hs => (hslk hs).congr_block (hblks _)⟩

theorem StMutPost.effect {prog : Prog} {gEnv : Env} {m_clean m m' : Mem} {os : OSState}
    {strmPtr : Val} {bs : List BlockId} (hslot : StackSlotExt bs m_clean m)
    (hpre : ∃ dw, DeflateStateInv prog.tags gEnv m_clean strmPtr dw ∧
      ∃ sb soff, strmPtr = .ptr sb soff ∧ ∃ sblk, m_clean.blocks sb = some sblk)
    (h : StMutPost prog gEnv m os strmPtr m') :
    ∃ mr mb a f, LocalEffect m m' os os mr mb a f ∧ (∀ x ∈ bs, ¬ TouchesBlock mr x ∧ ¬ mb x) := by
  rcases h with hmu | ⟨sb, so, dw, rfl, hdw, _, heff, _⟩
  · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
      LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
  · obtain ⟨dw0, hdw0, sb0, so0, hpt, hsblk⟩ := hpre
    injection hpt with h1 h2; subst h1 h2
    have hdw0m := DeflateStateInv.slot hslot hsblk hdw0
    have hst_eq : dw0.stBid = dw.stBid := by
      have e := hdw0m.1.2.2.1.symm.trans hdw.1.2.2.1
      injection e with e1; injection e1
    have := DeflateWitness.unique_of_alloc hst_eq hdw0m.1.toAllocInv hdw.1.toAllocInv; subst this
    obtain ⟨stblk, hstb, _⟩ := DeflateStateInv.owned_heap hdw0 dw0.stBid (by simp [DeflateWitness.ownedList])
    exact ⟨[], (fun b => b = dw0.stBid), (fun _ => False), (fun _ => False), heff,
      fun x hx => ⟨touchesBlock_nil x, fun heq => hslot.not_mem_of_some hstb (heq ▸ hx)⟩⟩

theorem StMutPost.drop {prog : Prog} {gEnv : Env} {m_clean m m_after : Mem} {os : OSState}
    {strmPtr : Val} {bs : List BlockId} (hslot : StackSlotExt bs m_clean m)
    (hpre : ∃ dw, DeflateStateInv prog.tags gEnv m_clean strmPtr dw ∧
      ∃ sb soff, strmPtr = .ptr sb soff ∧ ∃ sblk, m_clean.blocks sb = some sblk)
    (h : StMutPost prog gEnv m os strmPtr m_after) :
    StMutPost prog gEnv m_clean os strmPtr (dropBlks m_after bs) := by
  rcases h with hmu | ⟨sb, so, dw, rfl, hdw, hdw', heff, hslk⟩
  · exact Or.inl (hslot.drop_memBlocksUnchanged hmu)
  · obtain ⟨dw0, hdw0, sb0, so0, hpt, hsblk⟩ := hpre
    injection hpt with h1 h2; subst h1 h2
    have hdw0m := DeflateStateInv.slot hslot hsblk hdw0
    have hst_eq : dw0.stBid = dw.stBid := by
      have e := hdw0m.1.2.2.1.symm.trans hdw.1.2.2.1
      injection e with e1; injection e1
    have := DeflateWitness.unique_of_alloc hst_eq hdw0m.1.toAllocInv hdw.1.toAllocInv; subst this
    obtain ⟨sblk, hsb⟩ := hsblk
    obtain ⟨stb0, hstb0, _⟩ := DeflateStateInv.owned_heap hdw0 dw0.stBid (by simp [DeflateWitness.ownedList])
    have hst_nm : dw0.stBid ∉ bs := hslot.not_mem_of_some hstb0
    refine Or.inr ⟨sb, so, dw0, rfl, hdw0, DeflateStateInv.drop (fun b hb => ?_) (hslot.not_mem_of_some hsb) hdw',
      heff.post_drop hslot (fun _ _ h => False.elim h), fun hs => ?_⟩
    · obtain ⟨blk, hbm, _⟩ := DeflateStateInv.owned_heap hdw0 b hb
      exact hslot.not_mem_of_some hbm
    · exact (hslk (hs.congr_block (hslot.agree _ hst_nm))).congr_block
        (dropBlks_blocks_not_mem _ _ hst_nm)

/-! ## `deflateTune` -/

def DeflateTunePre (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) : Prop :=
  LibGlobalsOk prog gEnv m0 os0 m os ∧
  ∃ (strmPtr : Val) (a b c d : BitVec 32), args = [strmPtr, .int .i32 a, .int .i32 b, .int .i32 c, .int .i32 d] ∧
    (strmPtr = .null ∨
     ∃ sb soff dw, strmPtr = .ptr sb soff ∧
       TypedCell prog.tags m strmPtr (.structTy "z_stream_s") ∧
       DeflateStateInv prog.tags gEnv m strmPtr dw ∧ sb ∉ dw.ownedList)

def DeflateTunePost (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ (strmPtr : Val) (a b c d : BitVec 32) (r : BitVec 32), args = [strmPtr, .int .i32 a, .int .i32 b, .int .i32 c, .int .i32 d] ∧
    ret = .int .i32 r ∧ StMutPost prog gEnv m os strmPtr m'

def deflateTuneAnn : AnnStmt :=
  annotateCStmt {} deflateTU_fn_deflateTune.body

theorem deflateTuneAnn_erase :
    deflateTuneAnn.erase = deflateTU_fn_deflateTune.body :=
  erase_annotateCStmt {} deflateTU_fn_deflateTune.body

theorem deflateTune_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    vcFn prog zlibPointerConfig (chkSpecs h userExt)
      deflateTU_fn_deflateTune deflateTuneAnn
      (DeflateTunePre prog gEnv m0 os0) (DeflateTunePost prog gEnv m0 os0) := by
  let fchk := deflateStateCheckSpec h userExt
  rw [vcFn_nonVoid rfl rfl rfl]
  rintro m os _ _ _ ⟨hlib, strmPtr, a, b, c, d, rfl, hst_or⟩
  dsimp only [deflateTU_fn_deflateTune, deflateTuneAnn, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, fnEntryState, fnEntryPost,
    List.zip, List.zipWith, List.reverse, List.reverseAux, List.map]
  vc_zlib_env h
  rw [vcStmt_eq_vcStmtGen, vcStmtGen_block_cons_mk, vcStmtListGen_cons_mk]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]
  simp only [sizeofTy_ptr, alignofTy_ptr, ptrDiffLimit_val]
  refine ⟨by decide, by decide, rfl, ?_⟩
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base rfl rfl (by decide) (by decide) h.prog_fnProtos_deflateStateCheck ?_
  dsimp only [CTy.unqual]; rw [chkSpecs_ctr h userExt]; dsimp only [CallSpec.toCallContract]
  refine ⟨fchk.sym_eq.symm, fchk.retTy_eq.symm, by rw [fchk.paramTys_eq], fchk.variadic_eq.symm, ?_⟩
  dapi_steps
  rcases hst_or with rfl | ⟨sb, soff, dw, rfl, htc, hdw, hsb_not⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.null, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.null] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inl rfl)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨by decide, ⟨hlib, .null, rfl, Or.inl rfl⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, rfl, hlib', _, hargs', hdisj⟩
    injection hargs' with hp'; subst hp'
    have hrv1 : rv_chk = .int .i32 1 := by
      rcases hdisj with ⟨_, hr⟩ | ⟨⟨_, hbad⟩, _⟩
      · exact hr
      · simp [DeflateStateCheckReady, readField?] at hbad
    subst hrv1
    exact ⟨fun _ => ⟨⟨by decide, by decide⟩, rfl, hlib', .null, a, b, c, d, _, rfl, rfl, Or.inl hmu⟩,
      fun hc => False.elim (hc (by decide))⟩
  · have hco : Sem.coerceCallArgs m fchk.spec.paramTys fchk.spec.variadic
        [(.ptr sb soff, .ptr (.typedef "z_stream" (.structTy "z_stream_s")))] = some [.ptr sb soff] := by
      rw [fchk.paramTys_eq, fchk.variadic_eq]; exact coerceCallArgs_singleton_scalar (Or.inr ⟨sb, soff, rfl⟩)
    rw [hco]; dsimp only; rw [fchk.pre_eq]
    refine ⟨(fun hbad => by cases hbad),
      ⟨hlib, .ptr sb soff, rfl, Or.inr ⟨sb, soff, rfl, htc, Or.inr ⟨dw.stBid, hdw.1.toStateCheckReady⟩⟩⟩, ?_⟩
    intro rv_chk m_chk os_chk hpo_chk
    rw [fchk.post_eq] at hpo_chk
    rcases hpo_chk with ⟨hmu, hos_chk, hlib', _, hargs', hdisj⟩
    subst os_chk; injection hargs' with hp'; subst hp'
    have hrv0 : rv_chk = .int .i32 0 := by
      rcases hdisj with ⟨hbad, _⟩ | ⟨_, hr⟩
      · rcases hbad with hbad | hbad | hbad | hbad
        · cases hbad
        · rw [hdw.1.2.2.2.1] at hbad; cases hbad
        · rw [hdw.1.2.2.2.2.1] at hbad; cases hbad
        · rw [hdw.1.2.2.1] at hbad; cases hbad
      · exact hr
    subst hrv0
    refine ⟨fun hc => False.elim (hc rfl), fun _ => ?_⟩
    have hok_s := zStreamLayoutOK_of_init h
    have hok_d := internalStateLayoutOK_of_init h
    have hcomp := internalStateSchemaComplete_of_init h
    have hdw_c : DeflateStateInv prog.tags gEnv m_chk (.ptr sb soff) dw := DeflateStateInv.congr_all hmu.2 hdw
    have hst_f := hdw_c.1.2.2.1
    -- `s = strm->state;`
    refine vcExprR_arrow_readField?_schema hok_s
      (pty := .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))))
      (sty := .typedef "z_stream" (.structTy "z_stream_s"))
      (fd := (zStreamSchema.field? "state").getD ⟨"", 0, .void, 0, 0⟩)
      rfl (by decide) (by decide) rfl rfl rfl (by deflate_schema_field_tac) (by decide) hst_f ?_
    dsimp only [vcCast, Sem.castVal, CTy.isVoid, CTy.unqual, CTy.intKind?,
      vcDiscardAssignStepCont, RegEnv.lookup, RegEnv.set, beq_self_eq_true, ↓reduceIte, Sem.assignOpToBin?, vcBindVal]
    refine ⟨by decide, rfl, Or.inr ⟨dw.stBid, 0, rfl⟩, ?_⟩; rintro _ rfl
    have shb0 : SymHeap1B prog.tags m_chk os m_chk os dw.stBid 0 internalStateSchema FieldVals.empty [] :=
      SymHeap1B.init (DeflateStateInvCore.to_structAt_empty h hdw_c.1)
    -- `s->good_match = (uInt)good_length;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    shb_write_lhs shb0
    rw [vcExprR_cast_mk, vcExprR_var_mk]
    dapi_steps
    refine ⟨nofun, vcCast_of_pure (rv := .int .u32 (BitVec.ofInt IntKind.u32.bits a.toInt)) (by rfl) ?_⟩
    shb_eq_step' shb0 , "good_match"
    -- `s->max_lazy_match = (uInt)max_lazy;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    shb_write_lhs shb0
    rw [vcExprR_cast_mk, vcExprR_var_mk]
    dapi_steps
    refine ⟨nofun, vcCast_of_pure (rv := .int .u32 (BitVec.ofInt IntKind.u32.bits b.toInt)) (by rfl) ?_⟩
    shb_eq_step' shb0 , "max_lazy_match"
    -- `s->nice_match = nice_length;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    shb_write_lhs shb0
    rw [vcExprR_var_mk]
    dapi_steps
    refine ⟨nofun, ?_⟩
    shb_eq_step' shb0 , "nice_match"
    -- `s->max_chain_length = (uInt)max_chain;`
    rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]
    shb_write_lhs shb0
    rw [vcExprR_cast_mk, vcExprR_var_mk]
    dapi_steps
    refine ⟨nofun, vcCast_of_pure (rv := .int .u32 (BitVec.ofInt IntKind.u32.bits d.toInt)) (by rfl) ?_⟩
    shb_eq_step' shb0 , "max_chain_length"
    -- `return Z_OK;`
    dapi_steps
    obtain ⟨sblk, hsblk⟩ : ∃ sblk, m.blocks sb = some sblk := by
      rcases htc with ⟨_, _, sblk, hpt, hsb, _⟩; cases hpt; exact ⟨sblk, hsb⟩
    have hsb_ne : sb ≠ dw.stBid := fun heq => hsb_not (heq ▸ by simp [DeflateWitness.ownedList])
    have heff1 := shb0.sh.eff_block
    have heff : LocalEffect m m_cur os os [] (fun x => x = dw.stBid) (fun _ => False) (fun _ => False) :=
      LocalEffect.step_roExt_left (MemUnchanged.roExt hmu) heff1
    have hnd' : [dw.stBid, dw.winBid, dw.prevBid, dw.headBid, dw.pbufBid].Nodup := hdw.1.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
    have hkeep : ∀ x, x ≠ dw.stBid → x ∈ dw.ownedList → m_cur.blocks x = m_chk.blocks x := by
      intro x hne hx
      obtain ⟨blk, hbm, _⟩ := DeflateStateInv.owned_heap hdw_c x hx
      exact heff1.2.2.1 x (by simp [hbm]) (touchesBlock_nil x) hne id
    have hsb_eq : m_cur.blocks sb = m_chk.blocks sb :=
      heff1.2.2.1 sb (by simp [(hmu.2 sb).trans hsblk]) (touchesBlock_nil sb) hsb_ne id
    rcases hdw_c with ⟨hcore_c, hbase_c, _⟩
    rcases hcore_c with ⟨_, hhst_c, _, _, _, _, _, _, _, _, hgz0, _⟩
    have hgz_eq : readField? prog.tags m_cur (.ptr dw.stBid 0) "internal_state" "gzhead" =
        readField? prog.tags m_chk (.ptr dw.stBid 0) "internal_state" "gzhead" :=
      shb0.sh.readField?_unchanged hcomp rfl (by simp)
    have hheap : HeapRwBlock m_cur dw.stBid 5968 8 := by
      obtain ⟨blk, hblk⟩ := shb0.sh.sAt.blk_some
      obtain ⟨blk0, hb0, hk, hp, hsz, hal⟩ := hhst_c
      obtain ⟨hmeta, _⟩ := shb0.bytesOut blk0 blk hb0 hblk
      exact ⟨blk, hblk, hmeta.2.2.2.1.trans hk, hmeta.2.2.1.trans hp,
        by rw [hmeta.1]; exact hsz, by rw [hmeta.2.1]; exact hal⟩
    have hdw' : DeflateStateInv prog.tags gEnv m_cur (.ptr sb soff) dw :=
      DeflateStateInv.preserve_lo (DeflateStateInv.congr_all hmu.2 hdw)
        (hkeep _ (Ne.symm hnd'.1.1) (by simp [DeflateWitness.ownedList]))
        (hkeep _ (Ne.symm hnd'.1.2.1) (by simp [DeflateWitness.ownedList]))
        (hkeep _ (Ne.symm hnd'.1.2.2.1) (by simp [DeflateWitness.ownedList]))
        (hkeep _ (Ne.symm hnd'.1.2.2.2) (by simp [DeflateWitness.ownedList]))
        ⟨readField?_congr_block prog.tags hsb_eq, readField?_congr_block prog.tags hsb_eq,
         readField?_congr_block prog.tags hsb_eq, readField?_congr_block prog.tags hsb_eq,
         readNatField?_congr_block prog.tags hsb_eq⟩
        hheap
        (stBytesOutside_hi hok_d shb0.bytesOut
          (by intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl | rfl <;> simp [loFields])
          (fun _ _ => shb0.sh.sAt.blk_some))
        (fun fld hf => shb0.sh.readField?_unchanged hcomp rfl (fun hm => hf (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl <;> simp [loFields])))
        (by rw [hgz_eq]; exact hgz0)
        (fun hnull st h1 => hbase_c.2.1 (by rw [← hgz_eq]; exact hnull) st h1)
        ⟨_, shb0.sh.sAt.readNatField?_u32 (fld := "max_chain_length") (hf := by deflate_schema_field_tac) (hn := rfl)⟩
        ⟨_, shb0.sh.sAt.readNatField?_u32 (fld := "max_lazy_match") (hf := by deflate_schema_field_tac) (hn := rfl)⟩
        ⟨_, shb0.sh.sAt.readNatField?_u32 (fld := "good_match") (hf := by deflate_schema_field_tac) (hn := rfl)⟩
        ⟨_, shb0.sh.sAt.readIntField?_i32 (fld := "nice_match") (hf := by deflate_schema_field_tac) (hz := rfl)⟩
    have hslk : DeflateRestSlack prog.tags m dw → DeflateRestSlack prog.tags m_cur dw := fun hs =>
      DeflateRestSlack.of_fields (fun fld hf => (shb0.sh.readField?_unchanged hcomp rfl (fun hm => by
          simp only [restSlackFields, List.mem_cons, List.not_mem_nil, or_false] at hf hm
          rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hm)).trans
        (readField?_congr_block prog.tags (hmu.2 _))) hs
    exact ⟨rfl, shb0.sh.libGlobalsOk hlib', .ptr sb soff, a, b, c, d, 0, rfl, rfl,
      Or.inr ⟨sb, soff, dw, rfl, hdw, hdw', heff, hslk⟩⟩

/-- The `internal_state` block of a live deflate stream is library-owned. -/
theorem ZlibInv.deflate_st_owned {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {v : ClientView} {owned : BlockSet} {m : Mem} {os : OSState}
    (hInv : ZlibInv prog gEnv m0 os0 v owned m os) {sb : BlockId} {dw : DeflateWitness}
    (hhas : (sb, .deflate) ∈ v.streams)
    (hdw : DeflateStateInv prog.tags gEnv m (.ptr sb 0) dw) :
    owned dw.stBid := by
  obtain ⟨dw0, hdw0, _, hown0, _⟩ := ZlibInv.lookup_deflate hInv hhas
  have hst_eq : dw0.stBid = dw.stBid := by
    have e := hdw0.1.2.2.1.symm.trans hdw.1.2.2.1
    injection e with e1; injection e1
  have := DeflateWitness.unique_of_alloc hst_eq hdw0.1.toAllocInv hdw.1.toAllocInv; subst this
  exact hown0 dw0.stBid (by simp [DeflateWitness.ownedList])

noncomputable def deflateTuneSpec {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt)
      deflateTU_fn_deflateTune
      (DeflateTunePre prog gEnv m0 os0) (DeflateTunePost prog gEnv m0 os0) :=
  FrozenCallSpec.of_vcFn_localEffect (chkSpecs h userExt)
    deflateTU_fn_deflateTune deflateTuneAnn
    (DeflateTunePre prog gEnv m0 os0) (DeflateTunePost prog gEnv m0 os0)
    h.prog_fns_deflateTune deflateTuneAnn_erase
    (fun p hp => by simp [deflateTU_fn_deflateTune] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> rfl)
    (Or.inl rfl)
    (by
      rintro m_clean m m' os os' args rv bs hslot
        ⟨_, sp0, a0, b0, c0, d0, rfl, hpre_or⟩ ⟨hos, _, sp1, a1, b1, c1, d1, r, hargs1, _, hpost⟩
      injection hargs1 with ha1 _; subst ha1 hos
      rcases hpost with hmu | ⟨sb, so, dw, rfl, hdw, hdw', heff, hslk⟩
      · exact ⟨[], (fun _ => False), (fun _ => False), (fun _ => False),
          LocalEffect.of_roExt (MemUnchanged.roExt hmu), fun x _ => ⟨touchesBlock_nil x, id⟩⟩
      · rcases hpre_or with hbad | ⟨sb0, so0, dw0, hpt, htc, hdw0, _⟩
        · cases hbad
        refine StMutPost.effect hslot ⟨dw0, hdw0, sb0, so0, hpt, ?_⟩ (Or.inr ⟨sb, so, dw, rfl, hdw, hdw', heff, hslk⟩)
        rcases htc with ⟨_, _, sblk, hpt', hsb, _⟩; rw [hpt] at hpt'; cases hpt'; exact ⟨sblk, hsb⟩)
    (by
      rintro m0' m1 m2 os0' os' args rv hle hblks ⟨hos, hlib, sp, a, b, c, d, r, hargs, hret, hpost⟩
      exact ⟨hos, LibGlobalsOk.congr_blocks hblks hlib, sp, a, b, c, d, r, hargs, hret, hpost.ext hle hblks⟩)
    (by
      rintro m_clean m os args bs hslot ⟨hlib, sp, a, b, c, d, rfl, hor⟩
      refine ⟨hslot.libGlobalsOk hlib, sp, a, b, c, d, rfl, hor.imp id fun ⟨sb, so, dw, h1, htc, hdw, hn⟩ => ?_⟩
      subst h1
      have hsb : ∃ sblk, m_clean.blocks sb = some sblk := by
        rcases htc with ⟨_, _, sblk, hpt, hsb, _⟩; cases hpt; exact ⟨sblk, hsb⟩
      exact ⟨sb, so, dw, rfl, TypedCell.slot hslot htc, DeflateStateInv.slot hslot hsb hdw, hn⟩)
    (by
      rintro m_clean m m_after os os' args rv bs hslot _
        ⟨hlib_c, sp0, a0, b0, c0, d0, rfl, hpre_or⟩ ⟨rfl, hlib_a, sp1, a1, b1, c1, d1, r, hargs1, hret, hpost⟩
      injection hargs1 with ha1 hrest; injection hrest with ha2 hrest; injection hrest with ha3 hrest
      injection hrest with ha4 hrest; injection hrest with ha5
      injection ha2 with _ e2; injection ha3 with _ e3; injection ha4 with _ e4; injection ha5 with _ e5
      subst ha1 e2 e3 e4 e5
      refine ⟨rfl, hslot.drop_libGlobalsOk hlib_c hlib_a, sp0, a0, b0, c0, d0, r, rfl, hret, ?_⟩
      rcases hpost with hmu | hmut
      · exact Or.inl (hslot.drop_memBlocksUnchanged hmu)
      · rcases hpre_or with rfl | ⟨sb0, so0, dw0, hpt, htc, hdw0, _⟩
        · rcases hmut with ⟨_, _, _, hbad, _⟩; cases hbad
        refine StMutPost.drop hslot ⟨dw0, hdw0, sb0, so0, hpt, ?_⟩ (Or.inr hmut)
        rcases htc with ⟨_, _, sblk, hpt', hsb, _⟩; rw [hpt] at hpt'; cases hpt'; exact ⟨sblk, hsb⟩)
    (deflateTune_vcFn h userExt)

/-- End-to-end public API safety (`ContractSafe`) for `Zlib.Deflate.deflateTune_contract`. -/
theorem deflateTune_safe {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {userWrite : BlockSet} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) :
    Zlib.Spec.ContractSafe prog gEnv (Zlib.Spec.zlibExt userExt)
      (ZlibInv prog gEnv m0 os0) userWrite Zlib.Deflate.deflateTune_contract := by
  refine (deflateTuneSpec h userExt).to_contractSafe_inv
    rfl ⟨rfl, rfl⟩ h.prog_fnProtos_deflateTune rfl
    (fun p hp => by simp [deflateTU_fn_deflateTune] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [IsSimpleParamTy, CTy.unqual])
    (fun _ _ _ _ hInv hv => hInv.empty_owned hv)
    (fun v owned m os args hInv hcp hawt => by
      obtain ⟨strm, a1, a2, a3, a4, rfl, _, ⟨b1, rfl⟩, ⟨b2, rfl⟩, ⟨b3, rfl⟩, ⟨b4, rfl⟩⟩ := argsWellTyped_5 hawt
      refine ⟨hInv.toLibGlobalsOk, strm, b1, b2, b3, b4, rfl, ?_⟩
      rcases hcp with rfl | ⟨⟨sb, rfl⟩, ⟨sb', hpb, hhas⟩, htc, _⟩
      · exact Or.inl rfl
      · simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
        obtain ⟨dw, hdw, hnot_sb, hown, _⟩ := ZlibInv.lookup_deflate hInv hhas
        exact Or.inr ⟨sb, 0, dw, rfl, htc, hdw, fun hm => hnot_sb (hown sb hm)⟩)
    (fun v owned m os args ret m' os' hInv hcp hawt hpo => ?_)
  obtain ⟨strm, a1, a2, a3, a4, rfl, _, ⟨b1, rfl⟩, ⟨b2, rfl⟩, ⟨b3, rfl⟩, ⟨b4, rfl⟩⟩ := argsWellTyped_5 hawt
  rcases hpo with ⟨hos, _, strm1, c1, c2, c3, c4, r, hargs1, rfl, hpost⟩
  subst os'; injection hargs1 with ha1 _; subst ha1
  rcases hpost with hmu | ⟨sb, so, dw, rfl, hdw, hdw', heff, hslk⟩
  · refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun _ => False), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect (LocalEffect.of_roExt (MemUnchanged.roExt hmu)),
      (fun b _ htm => by rcases htm with h | h | h; exact False.elim (touchesBlock_nil b h); exact False.elim h; exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
      by dsimp only [Zlib.Deflate.deflateTune_contract]; try simp,
      hInv.roExt (MemUnchanged.roExt hmu)⟩
  · rcases hcp with hbad | ⟨⟨sb', hzp⟩, ⟨sb'', hpb, hhas⟩, _, _⟩
    · cases hbad
    injection hzp with h1 h2; subst h1 h2; simp only [PtrBlock, Option.some.injEq] at hpb; subst hpb
    have hInv' := ZlibInv.mut_deflate_state hInv hhas hdw hdw' hslk heff
    have hst_own := ZlibInv.deflate_st_owned hInv hhas hdw
    refine ⟨.int .i32 r, C99.Proof.castVal_int_self m' .i32 r,
      [], (fun b => b = dw.stBid), (fun _ => False), (fun _ => False), owned, v,
      LocalEffect.to_osLocalEffect heff,
      (fun b _ htm => by
        rcases htm with h | rfl | h
        · exact False.elim (touchesBlock_nil b h)
        · exact Or.inl hst_own
        · exact False.elim h),
      (fun _ h => False.elim h), (fun _ ho => Or.inl ho),
      by dsimp only [Zlib.Deflate.deflateTune_contract]; try simp, hInv'⟩

end Zlib.Proof.DeflateApi
