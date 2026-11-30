import Zlib.Proof.Deflate.Reset.Flush

/-!
# `deflateReset` from a `deflateResetKeep` spec and `lmInitSpec` (`Zlib.Proof.DeflateResetSpec`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

local macro "rl_simp" : tactic => `(tactic|
  simp only [RegEnv.lookup_cons, string_beq_eq_decide, String.reduceEq,
     decide_true, decide_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "rd_arrow " hs:term " , " hv:term : tactic => `(tactic| (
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

theorem typedCell_of_meta_dr {tags : TypeEnv} {m m' : Mem} {b : BlockId} {off : Int64} {ty : CTy}
    (hmeta : PreservesBlockMeta m m' b) (htc : TypedCell tags m (.ptr b off) ty) :
    TypedCell tags m' (.ptr b off) ty := by
  rcases htc with ⟨_, _, blk, hp, hb, hperm, hin, hal⟩; cases hp
  obtain ⟨blk', hb', hsz, hal', hperm', _, hbase⟩ := hmeta blk hb
  refine ⟨b, off, blk', rfl, hb', hperm'.trans hperm, ?_, ?_⟩
  · simp only [Mem.inBounds, hsz] at hin ⊢; exact hin
  · simp only [Mem.isAligned, hbase] at hal ⊢; exact hal

/-- Assemble `FrozenDeflateResetLivePost` from the `deflateResetKeep` and `lm_init` postconditions. -/
theorem deflateReset_post {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem} {os0 os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    (h : InitLibzAllProps prog gEnv m0 os0)
    (halloc : DeflateAllocInv prog.tags m (.ptr sb soff) dw) (hsb : sb ∉ dw.ownedList)
    (hpo1 : FrozenDeflateResetKeepLivePost prog gEnv m0 os0 m os [.ptr sb soff] (.int .i32 0) m1 os)
    (hpo2 : FrozenLmInitPost prog gEnv m0 os0 m1 os [.ptr dw.stBid 0] .void m2 os) :
    FrozenDeflateResetLivePost prog gEnv m0 os0 m os [.ptr sb soff] (.int .i32 0) m2 os := by
  rcases hpo1 with ⟨⟨_, _, hlib1, strmPtr, sb1, soff1, dw1, harg, hsp, halloc0, hready1, _, hacc1, hti, hto,
    hgz, hwrap, hstrm, hmsg, hpres1, _, _, _, hslk1, hlf1⟩, sbF, soffF, dwF, hargF, hallocF, heff1⟩
  subst hsp
  injection harg with e1; injection e1 with e1a e1b; subst sb1 soff1
  have hdw1 : dw1 = dw := DeflateWitness.unique_of_alloc
    (Val.ptr.inj (Option.some.inj (halloc0.2.1.1.symm.trans halloc.2.1.1))).1 halloc0 halloc
  subst hdw1
  injection hargF with eF; injection eF with eFa eFb; subst sbF soffF
  have hdwF : dwF = dw1 := DeflateWitness.unique_of_alloc
    (Val.ptr.inj (Option.some.inj (hallocF.2.1.1.symm.trans halloc.2.1.1))).1 hallocF halloc
  subst hdwF
  rcases hpo2 with ⟨⟨_, _, hlib2, sPtr, strmPtr2, dw2, harg2, hsp2, hready2, hinv2, hun2, hma2, hpl2, hml2, hfp2, _, _⟩,
    dwL, hargL, hhdL, heff2⟩
  subst hsp2
  injection harg2 with e2; injection e2 with e2a _
  have hdw2 : dw2 = dwF := DeflateWitness.unique_of_alloc e2a.symm hready2.1 hready1.1
  subst hdw2
  have hstrm2 : strmPtr2 = .ptr sb soff :=
    Option.some.inj (hready2.1.2.1.2.2.2.2.1.symm.trans hready1.1.2.1.2.2.2.2.1)
  subst hstrm2
  injection hargL with eL; injection eL with eLa _
  have hhd : dwL.headBid = dw2.headBid := by
    rcases hready1.1 with ⟨_, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r_hd0, _⟩, _⟩, _⟩
    rw [← eLa] at hhdL
    exact (Val.ptr.inj (Option.some.inj (hhdL.symm.trans r_hd0))).1
  have hsb' : sb ≠ dw2.stBid ∧ sb ≠ dw2.winBid ∧ sb ≠ dw2.prevBid ∧ sb ≠ dw2.headBid ∧ sb ≠ dw2.pbufBid := by
    simp only [DeflateWitness.ownedList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsb
    exact hsb
  have hsb_some : (m1.blocks sb).isSome = true := by
    obtain ⟨sblk, hsblk⟩ := strm_blk_some_of_state_field h hready1.1.2.1.1
    simp [hsblk]
  have hsb2 : m2.blocks sb = m1.blocks sb := hfp2.1 sb hsb_some (fun hc => hc.elim hsb'.1 (fun h' => hsb'.2.2.2.1 h'))
  have heffAll : LocalEffect m m2 os os [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)]
      (fun b => b ∈ dw2.ownedList) (fun _ => False) (fun _ => False) :=
    LocalEffect.trans_noAlloc heff1 heff2 (fun _ _ h => h) (fun _ _ h => False.elim (inMutRanges_nil _ _ h))
      (fun _ h => h) (fun _ h => False.elim (touchesBlock_nil _ h)) (fun _ h => h)
      (fun b hb => by
        rcases hb with rfl | rfl
        · rw [← eLa]; simp [DeflateWitness.ownedList]
        · rw [hhd]; simp [DeflateWitness.ownedList])
  have hheap := DeflateAllocInv.owned_heap halloc
  have hslk2 : DeflateRestSlack prog.tags m2 dw2 := by
    have hun2' : ∀ fld, fld ∈ (["level", "last_flush", "sym_next", "sym_end", "bi_valid"] : List String) →
        readField? prog.tags m2 (.ptr dw2.stBid 0) "internal_state" fld =
          readField? prog.tags m1 (.ptr dw2.stBid 0) "internal_state" fld := fun fld hf =>
      hun2 fld (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
                   rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp)
    rcases hinv2.1.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, lf2, lv2, _, _, _, _, r_lf, r_lv, _⟩
    rcases hinv2.1.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨bsS, _, _, _, ssS, _, lkS, _, _, _, _, _, _, _, _, _, q1, _, _, _, q5, _, q7, _⟩⟩
    have hlf2 : lf2 = -2 := by
      have : readIntField? prog.tags m2 (.ptr dw2.stBid 0) "internal_state" "last_flush" = some (-2) := by
        unfold readIntField?; rw [hun2' "last_flush" (by simp)]; unfold readIntField? at hlf1; exact hlf1
      exact Option.some.inj (r_lf.symm.trans this)
    have hbsS : bsS = (ssS : Int) := ((hinv2.2.2.2 lkS lv2 lf2 bsS ssS q7 r_lv r_lf q1 q5).2 hlf2).2
    obtain ⟨_, _, _, _, _, _, _, ⟨lb, _, _, _, _, _, _, _, _, r5, _, k1, k2, _, _, _⟩, _⟩ :=
      hready1.1
    intro a b c d e f g k l n o g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
    obtain rfl := Option.some.inj (g3.symm.trans q5)
    obtain rfl := Option.some.inj (g4.symm.trans q1)
    obtain rfl := Option.some.inj (g11.symm.trans r_lf)
    obtain rfl := Option.some.inj (g7.symm.trans hma2)
    obtain rfl := Option.some.inj (g8.symm.trans hpl2)
    have tN : ∀ fld, fld ∈ (["level", "last_flush", "sym_next", "sym_end", "bi_valid"] : List String) →
        readNatField? prog.tags m2 (.ptr dw2.stBid 0) "internal_state" fld =
          readNatField? prog.tags m1 (.ptr dw2.stBid 0) "internal_state" fld := fun fld hf => by
      unfold readNatField?; rw [hun2' fld hf]
    have tI : ∀ fld, fld ∈ (["level", "last_flush", "sym_next", "sym_end", "bi_valid"] : List String) →
        readIntField? prog.tags m2 (.ptr dw2.stBid 0) "internal_state" fld =
          readIntField? prog.tags m1 (.ptr dw2.stBid 0) "internal_state" fld := fun fld hf => by
      unfold readIntField?; rw [hun2' fld hf]
    rw [tN "sym_next" (by simp)] at g1; rw [tN "sym_end" (by simp)] at g2
    rw [tI "bi_valid" (by simp)] at g6
    obtain rfl := Option.some.inj (g1.symm.trans hslk1.1)
    have hb : b = (lb - 1) * 3 := by
      have := Option.some.inj (g2.symm.trans r5); omega
    have i4 := hslk1.2 f g6
    refine ⟨by omega, by rw [hbsS]; omega, fun _ => rfl, i4, fun h => absurd rfl h, fun h => by omega,
      fun _ => rfl, fun _ => by omega, fun h _ => by omega, by rw [hlf2]; decide,
      fun _ => ⟨rfl, hbsS, rfl⟩,
      fun _ => by rw [q7, ((hinv2.2.2.2 _ _ _ _ _ q7 r_lv r_lf q1 q5).2 hlf2).1]⟩
  refine ⟨⟨rfl, rfl, hlib2, .ptr sb soff, sb, soff, dw2, rfl, rfl, halloc, hinv2,
    hacc1.congr_block hsb2,
    (readNatField?_congr_block prog.tags hsb2).trans hti,
    (readNatField?_congr_block prog.tags hsb2).trans hto,
    (hun2 "gzhead" (by simp)).trans hgz,
    fun w0 hw0 => by unfold readIntField?; rw [hun2 "wrap" (by simp)]; exact hwrap w0 hw0,
    fun fld hm => (readField?_congr_block prog.tags hsb2).trans (hstrm fld hm),
    (readField?_congr_block prog.tags hsb2).trans hmsg,
    hpres1.trans (PreservesOutsideRange.of_blocks_eq hsb2),
    LocalEffect.to_framePreserved heffAll
      (fun b _ hna => ⟨fun ht => hna (Or.inl (by
        rcases ht with ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr; exact hrb.symm)),
        fun hm => hna (Or.inr hm), id⟩) (fun _ _ _ => id),
    ?_, LocalEffect.to_noHeapLeak heffAll (fun _ h => h.elim), hslk2⟩,
    sb, soff, dw2, rfl, halloc, heffAll⟩
  refine ⟨heffAll.1, fun b blk hb hk => ?_⟩
  by_cases hT : TouchesBlock [(sb, soff.toInt.toNat, soff.toInt.toNat + 112)] b ∨ b ∈ dw2.ownedList
  · obtain ⟨blk', hb', hmeta, _⟩ := heffAll.2.2.2.1 b blk hb hT id
    refine ⟨fun hn => ?_, blk', hb', hmeta.2.2.2.1.trans hk⟩
    exfalso
    rcases hT with ⟨r, hr, hrb⟩ | hown
    · simp only [List.mem_singleton] at hr; subst hr; exact hn (by dsimp only at hrb; subst hrb; rfl)
    · obtain ⟨b0, hb0, hk0, _⟩ := hheap b hown
      rw [hb0] at hb; cases hb; rw [hk] at hk0; cases hk0
  · have := heffAll.2.2.1 b (by simp [hb]) (fun h => hT (Or.inl h)) (fun h => hT (Or.inr h)) id
    exact ⟨fun _ => this.trans hb, blk, this.trans hb, hk⟩

local macro "lk_simp" : tactic => `(tactic|
  simp only [List.lookup, string_beq_eq_decide, String.reduceEq, decide_true, decide_false,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])

local macro "set_simp" : tactic => `(tactic|
  simp only [RegEnv.set_cons, string_beq_eq_decide, decide_true, ↓reduceIte])

def deflateResetAnn : AnnStmt := annotateCStmt {} deflateTU_fn_deflateReset.body

theorem deflateResetAnn_erase : deflateResetAnn.erase = deflateTU_fn_deflateReset.body :=
  erase_annotateCStmt {} deflateTU_fn_deflateReset.body

noncomputable def deflateResetSpecs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fk : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateResetKeep
      (DeflateResetKeepLivePre prog gEnv m0 os0) (FrozenDeflateResetKeepLivePost prog gEnv m0 os0)) :
    SpecEnv prog zlibPointerConfig (zlibExt userExt) :=
  Zlib.Proof.SpecEnv.insert
    (Zlib.Proof.SpecEnv.insert (SpecEnv.empty prog zlibPointerConfig (zlibExt userExt))
      (lmInitSpec h userExt).spec)
    fk.spec

theorem deflateReset_vcFn {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fk : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateResetKeep
      (DeflateResetKeepLivePre prog gEnv m0 os0) (FrozenDeflateResetKeepLivePost prog gEnv m0 os0)) :
    vcFn prog zlibPointerConfig (deflateResetSpecs h userExt fk)
      deflateTU_fn_deflateReset deflateResetAnn
      (DeflateResetLivePre prog gEnv m0 os0) (FrozenDeflateResetLivePost prog gEnv m0 os0) := by
  let fl := lmInitSpec h userExt
  have hsym_k : fk.spec.sym = "deflateResetKeep" := fk.sym_eq
  have hsym_l : fl.spec.sym = "lm_init" := fl.sym_eq
  have hctr_k : (deflateResetSpecs h userExt fk).toContracts "deflateResetKeep" = some fk.spec.toCallContract := by
    dsimp only [deflateResetSpecs]
    rw [SpecEnv.toContracts_apply, ← hsym_k, Zlib.Proof.SpecEnv.insert_self]; rfl
  have hctr_l : (deflateResetSpecs h userExt fk).toContracts "lm_init" = some fl.spec.toCallContract := by
    dsimp only [deflateResetSpecs]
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
  rl_simp
  rw [vcDiscardAssignVarCont_some, vcExprR_call_mk]
  refine vcExprR_var_fnProto h.base (by reg_lookup_tac) rfl (by decide) (by decide)
    h.prog_fnProtos_deflateResetKeep ?_
  dsimp only [CTy.unqual]; rw [hctr_k]; dsimp only [CallSpec.toCallContract]
  refine ⟨hsym_k, fk.retTy_eq.symm, by rw [fk.paramTys_eq], fk.variadic_eq.symm, ?_⟩
  rw [vcCallArgs_cons_mk, vcExprR_var_mk]
  rl_simp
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
  refine ⟨hpre', ?_⟩
  intro rv1 m1 os1 hpo1
  rw [fk.post_eq] at hpo1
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
  lk_simp
  refine ⟨trivial, ?_⟩
  refine vcCast_of_pure (rv := .int .i32 0)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
  refine ⟨⟨_, rfl⟩, fun bv' hbv' => ?_⟩
  subst hbv'
  set_simp
  -- `if (ret == Z_OK) lm_init(strm->state);`
  rw [vcStmtListGen_cons_mk, vcStmtGen_ifStmt_none_mk, vcExprR_binary_mk, vcExprR_var_mk]
  rl_simp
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
  rd_arrow hs1 , (FieldVals.set_self _ _ _)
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
  rl_simp
  dsimp only [isScalarPlaceTy, CTy.unqual, CTy.decay, CTy.isVoid]
  refine ⟨rfl, by decide, Val.noConfusion, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine vcCast_of_pure (rv := .int .i32 0)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
  dsimp only [SymState.exitFn, freeStack_nil]
  exact deflateReset_post h halloc hsb hpo1' hpo2

/-! ## `FrozenCallSpec` wrapper for `deflateReset` (given a `deflateResetKeep` spec) -/

theorem allocInv_back_dr {tags : TypeEnv} {m_clean m : Mem} {sb : BlockId} {soff : Int64}
    {dw : DeflateWitness} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m) (hsb_not : sb ∉ bs)
    (h : DeflateAllocInv tags m (.ptr sb soff) dw) : DeflateAllocInv tags m_clean (.ptr sb soff) dw := by
  refine DeflateAllocInv.congr_blocks (hslot.agree sb hsb_not).symm (fun b hb => ?_) h
  obtain ⟨blk, hbm, hbk, _⟩ := DeflateAllocInv.owned_heap h b hb
  have hb_not : b ∉ bs := fun hm => by
    obtain ⟨sblk, hsblk, hsk⟩ := hslot.is_stack b hm
    rw [hbm] at hsblk; cases hsblk; rw [hbk] at hsk; cases hsk
  exact (hslot.agree b hb_not).symm

theorem deflateReset_post_ext {prog : Prog} {gEnv : Env} {m0 m m1 m2 : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val}
    (hle : m1.nextBlock ≤ m2.nextBlock) (hblks : ∀ b, m2.blocks b = m1.blocks b)
    (hpo : FrozenDeflateResetLivePost prog gEnv m0 os0 m os args rv m1 os') :
    FrozenDeflateResetLivePost prog gEnv m0 os0 m os args rv m2 os' := by
  rcases hpo with ⟨⟨hrv, hos, hlib, strmPtr, sb, soff, dw, harg, hsp, halloc, hinv, hacc, hti, hto, hgz, hwrap,
    hstrm, hmsg, hpres, hfp, hspp, hnhl, hslk⟩, sbF, soffF, dwF, hargF, hallocF, heff⟩
  subst hsp
  exact ⟨⟨hrv, hos, LibGlobalsOk.congr_blocks hblks hlib, .ptr sb soff, sb, soff, dw, harg, rfl, halloc,
    Zlib.Proof.TreesCore.deflateStateInv_congr_all hblks hinv, hacc.congr_block (hblks sb),
    (readNatField?_congr_block prog.tags (hblks sb)).trans hti,
    (readNatField?_congr_block prog.tags (hblks sb)).trans hto,
    (readField?_congr_block prog.tags (hblks dw.stBid)).trans hgz,
    fun w h0 => (readIntField?_congr_block prog.tags (hblks dw.stBid)).trans (hwrap w h0),
    fun fld hm => (readField?_congr_block prog.tags (hblks sb)).trans (hstrm fld hm),
    (readField?_congr_block prog.tags (hblks sb)).trans hmsg,
    PreservesOutsideRange.congr_blocks_right hblks hpres,
    FramePreserved.congr_blocks_right hblks hfp, StackPostPreserved.congr_blocks_right hle hblks hspp,
    NoHeapLeak.congr_blocks_right hblks hnhl, hslk.congr_block (hblks dw.stBid)⟩,
    sbF, soffF, dwF, hargF, hallocF, heff.post_ext hle hblks⟩

theorem deflateResetPre_mono {prog : Prog} {gEnv : Env} {m0 m_clean m : Mem}
    {os0 os : OSState} {args : List Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hp : DeflateResetLivePre prog gEnv m0 os0 m_clean os args) :
    DeflateResetLivePre prog gEnv m0 os0 m os args := by
  rcases hp with ⟨hlib, strmPtr, sb, soff, dw, rfl, rfl, htc, halloc, hsb, hfresh⟩
  rcases htc with ⟨_, _, sblk, hpeq, hsblk, hsperm, hsin, hsal⟩; cases hpeq
  have hsb_eq := hslot.agree sb (hslot.not_mem_of_some hsblk)
  refine ⟨hslot.libGlobalsOk hlib, _, sb, soff, dw, rfl, rfl,
    ⟨sb, soff, sblk, rfl, hsb_eq.trans hsblk, hsperm, hsin, hsal⟩,
    DeflateAllocInv.congr_blocks hsb_eq (fun b hb => ?_) halloc, hsb, hfresh⟩
  obtain ⟨blk, hbm, _⟩ := DeflateAllocInv.owned_heap halloc b hb
  exact hslot.agree b (hslot.not_mem_of_some hbm)

theorem deflateReset_post_drop {prog : Prog} {gEnv : Env} {m0 m_clean m m_after : Mem}
    {os0 os os' : OSState} {args : List Val} {rv : Val} {bs : List BlockId}
    (hslot : StackSlotExt bs m_clean m)
    (hstk : ∀ x ∈ bs, ∀ b0, m.blocks x = some b0 → b0.kind = .stack → m_after.blocks x = some b0)
    (hp : DeflateResetLivePre prog gEnv m0 os0 m_clean os args)
    (hpo : FrozenDeflateResetLivePost prog gEnv m0 os0 m os args rv m_after os') :
    FrozenDeflateResetLivePost prog gEnv m0 os0 m_clean os args rv (dropBlks m_after bs) os' := by
  rcases hp with ⟨hlib_c, _, sb_c, soff_c, dw_c, rfl, rfl, htc, _, _, _⟩
  rcases hpo with ⟨⟨hrv, hos, hlib_a, strmPtr, sb, soff, dw, harg, hsp, halloc, hinv, hacc, hti, hto, hgz, hwrap,
    hstrm, hmsg, hpres, hfp, hspp, hnhl, hslk⟩, sbF, soffF, dwF, hargF, hallocF, heff⟩
  subst hsp
  injection harg with e1; injection e1 with e1a e1b; subst sb_c soff_c
  injection hargF with e2; injection e2 with e2a e2b; subst sbF soffF
  rcases htc with ⟨_, _, sblk0, hps, hsblk0, _⟩; cases hps
  have hsb_not : sb ∉ bs := hslot.not_mem_of_some hsblk0
  have hsb_c : m.blocks sb = m_clean.blocks sb := hslot.agree sb hsb_not
  have hsb_d : (dropBlks m_after bs).blocks sb = m_after.blocks sb := dropBlks_blocks_not_mem m_after bs hsb_not
  have hst_not : dw.stBid ∉ bs := by
    obtain ⟨b0, hb0, hk0, _⟩ := DeflateAllocInv.owned_heap halloc dw.stBid (by simp [DeflateWitness.ownedList])
    intro hm; obtain ⟨sbk, hsbk, hsk⟩ := hslot.is_stack _ hm
    rw [hb0] at hsbk; cases hsbk; rw [hk0] at hsk; cases hsk
  have hst_c : m.blocks dw.stBid = m_clean.blocks dw.stBid := hslot.agree dw.stBid hst_not
  have hst_d : (dropBlks m_after bs).blocks dw.stBid = m_after.blocks dw.stBid :=
    dropBlks_blocks_not_mem m_after bs hst_not
  exact ⟨⟨hrv, hos, hslot.drop_libGlobalsOk hlib_c (hos ▸ hlib_a), .ptr sb soff, sb, soff, dw, rfl, rfl,
    allocInv_back_dr hslot hsb_not halloc,
    Zlib.Proof.TreesCore.stackSlotExt_drop_deflateStateInv hslot hstk hsb_not hinv,
    hacc.congr_block hsb_d,
    (readNatField?_congr_block prog.tags hsb_d).trans hti,
    (readNatField?_congr_block prog.tags hsb_d).trans hto,
    (readField?_congr_block prog.tags hst_d).trans hgz,
    fun w h0 => (readIntField?_congr_block prog.tags hst_d).trans
      (hwrap w ((readIntField?_congr_block prog.tags hst_c).trans h0)),
    fun fld hm => (readField?_congr_block prog.tags hsb_d).trans
      ((hstrm fld hm).trans (readField?_congr_block prog.tags hsb_c)),
    (readField?_congr_block prog.tags hsb_d).trans hmsg,
    hslot.drop_preservesOutsideRange hsb_not hpres,
    Zlib.Proof.TreesCore.FramePreserved.dropBlks_step hslot hfp, sppDrop_dr hslot hspp,
    hslot.drop_noHeapLeak hnhl, hslk.congr_block hst_d⟩,
    sb, soff, dwF, rfl, allocInv_back_dr hslot hsb_not hallocF,
    LocalEffect.post_drop hslot heff (fun _ _ hf => False.elim hf)⟩

/-- `FrozenCallSpec` for `deflateReset` built from any `deflateResetKeep` spec (and `lmInitSpec`). -/
noncomputable def deflateResetSpecOf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (fk : FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateResetKeep
      (DeflateResetKeepLivePre prog gEnv m0 os0) (FrozenDeflateResetKeepLivePost prog gEnv m0 os0)) :
    FrozenCallSpec prog zlibPointerConfig (zlibExt userExt) deflateTU_fn_deflateReset
      (DeflateResetLivePre prog gEnv m0 os0) (FrozenDeflateResetLivePost prog gEnv m0 os0) := by
  refine FrozenCallSpec.of_vcFn_localEffect (deflateResetSpecs h userExt fk)
    deflateTU_fn_deflateReset deflateResetAnn
    (DeflateResetLivePre prog gEnv m0 os0) (FrozenDeflateResetLivePost prog gEnv m0 os0)
    h.prog_fns_deflateReset deflateResetAnn_erase
    (fun p hp => by simp [deflateTU_fn_deflateReset] at hp; subst hp; rfl)
    (Or.inl rfl) ?heff deflateReset_post_ext deflateResetPre_mono deflateReset_post_drop
    (deflateReset_vcFn h userExt fk)
  rintro m_clean m m' os os' args rv bs hslot
    ⟨_, _, sb_c, soff_c, _, rfl, rfl, htc, _, _, _⟩
    ⟨_, sb, soff, dwF, hargF, hallocF, heff⟩
  injection hargF with e2; injection e2 with e2a e2b; subst sb_c soff_c
  rcases htc with ⟨_, _, sblk0, hps, hsblk0, _⟩; cases hps
  refine ⟨_, _, _, _, heff, fun x hx => ⟨fun ht => ?_, fun hm => ?_⟩⟩
  · rcases ht with ⟨r, hr, hrb⟩; simp only [List.mem_singleton] at hr; subst hr
    dsimp only at hrb; subst hrb; exact hslot.not_mem_of_some hsblk0 hx
  · obtain ⟨b0, hb0, hk0, _⟩ := DeflateAllocInv.owned_heap hallocF x hm
    obtain ⟨sbk, hsbk, hsk⟩ := hslot.is_stack _ hx
    rw [hb0] at hsbk; cases hsbk; rw [hk0] at hsk; cases hsk

end Zlib.Proof
