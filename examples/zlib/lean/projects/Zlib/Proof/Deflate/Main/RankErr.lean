import Zlib.Proof.Deflate.Main.LeadRank
import Zlib.Proof.Deflate.Main.ErrBody

/-!
# `deflate()` segment 2b-rank-err (`Zlib.Proof.DeflateMainRankErr`): `ERR_RETURN(strm, Z_BUF_ERROR)` at the
post-`last_flush` memory, via `dm_pre_congr` and the frozen-pre `frozenDeflatePost_err`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem dm_lf_rf {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) {mc m3 : Mem} {os : OSState} {st : BlockId} {stblk : Block}
    (hmut : MemMutRange mc m3 st 76 80) (hstc : mc.blocks st = some stblk) (hne : st ≠ os.errnoBlk) :
    ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr st 0) "internal_state" fld =
      readField? prog.tags mc (.ptr st 0) "internal_state" fld := by
  have hok := internalStateLayoutOK_of_init h
  have hcomp := internalStateSchemaComplete_of_init h
  intro fld hfld
  unfold readField?
  cases hfl : fieldLayout? prog.tags (.structTy "internal_state") fld with
  | none => rfl
  | some p =>
    obtain ⟨foff, fty⟩ := p
    simp only [bind, Option.bind]
    obtain ⟨fd, hmem, hname, hoff, hty⟩ := hcomp fld foff fty hfl
    have hlf_mem := (StructSchema.field?_mem (fld := "last_flush") (s := internalStateSchema)
      (fd := ⟨"last_flush", 76, .int .i32, 4, 4⟩) (by deflate_schema_field_tac)).1
    have hdisj := hok.pairwise_disjoint hmem hlf_mem (by rw [hname]; exact hfld)
    have hsz := (hok.fieldSizesAligns fd hmem).1
    have hlt := (hok.fieldMeta hmem).2.1
    have hsize : internalStateSchema.size = 5968 := rfl
    subst hoff hty
    refine GzlibCore.readVal_eq_of_memMutRange hmut hstc hne (d7_off_nonneg _ (by omega)) ?_
    rw [d7_off _ (by omega), hsz]
    dsimp only at hdisj
    omega

theorem dmRankErr_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : DMRankErr h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 hp0 hai
  subst hdw
  have hz := hx.zErrmsg
  have hpre0 := hpre
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd, hpt, htc, hinv0, _, _, _, _, _, _, _, hsbo,
    hfr, hm0sb, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
  have hstO : dw0.stBid ∈ dw0.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, _⟩ := hinv.owned_heap dw0.stBid hstO
  have hstc : mc.blocks dw0.stBid = some stblk := (hmu.2 _).trans hstb
  have hne_st : dw0.stBid ≠ os.errnoBlk := by
    rw [hlibc.2.2.errnoBlkEq]; exact (hfr dw0.stBid hstO).2
  have hob : ∀ x, x ≠ dw0.stBid → m3.blocks x = m.blocks x := fun x hxn => (hmut.2.1 x hxn).trans (hmu.2 x)
  have hsbne : sb ≠ dw0.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hS := hob sb hsbne
  have hle3 := LocalEffect.of_memMutRange (os := os) hmut (by simp [hstc])
  have hlib3 := LocalEffect.to_libGlobalsOk hlibc hle3 (fun b hb _ => ⟨fun ht => (by
      rcases ht with ⟨r, hr, h1⟩
      simp only [List.mem_singleton] at hr; subst hr; dsimp only at h1; subst h1
      rw [Option.isNone_iff_eq_none.mp (hfr dw0.stBid hstO).1] at hb; simp at hb),
    id, id⟩)
  have hT := dm_lf_rf h hmut hstc hne_st
  have hTm : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw0.stBid 0) "internal_state" fld :=
    fun fld hf => (hT fld hf).trans (readField?_congr_block _ (hmu.2 _))
  have hpre3 : DeflatePre prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] :=
    dm_pre_congr hpre0 hinv hinv3 (fun x hx' => hob x (fun e => hx' (e ▸ hstO))) hlib3
      (hTm _ (by decide)) (by unfold readIntField?; rw [hTm _ (by decide)])
      (by unfold readNatField?; rw [hTm _ (by decide)])
      (dm_slack_lf hinv hTm (dm_lf_new hrd f1 f2) (dm_pre_slack hpre0 hinv))
  have hai3 : readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some 0 :=
    (readNatField?_congr_block _ hS).trans hai
  have hok_s := zStreamLayoutOK_of_init h
  have hcomp := zStreamSchemaComplete_of_init h
  have htc_c : TypedCell prog.tags m3 (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases htc with ⟨b, o, blk, hp, hb, h1, h2, h3⟩; injection hp with e1 e2; subst e1 e2
    exact ⟨_, _, blk, rfl, hS.trans hb, h1, h2, h3⟩
  have sh0 := SymHeap1.init (os := os) (typedCell_to_structAt_zStream h htc_c)
  obtain ⟨b_tab, blk_tab, hlu, hm0_tab, hp_tab, hk_tab, hsz_tab, _, hent⟩ := hz
  have hne_tab : b_tab ≠ os0.errnoBlk := by
    intro heq
    obtain ⟨eblk, he, hesz, _⟩ := h.base.errno_blk
    subst heq; rw [hm0_tab] at he; cases he; rw [hsz_tab] at hesz; exact absurd hesz (by decide)
  have hm_tab : m3.blocks b_tab = m0.blocks b_tab :=
    hlib3.2.2.roGlobals b_tab (by simp [hm0_tab]) hne_tab
  have hfl : fieldLayout? prog.tags (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) "msg" =
      some (48, .ptr (.const_ (.int .i8))) := by
    rw [← fieldLayout?_unqual]
    exact hok_s.fieldLayoutSome ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩
      (StructSchema.field?_mem (fld := "msg") (by deflate_schema_field_tac)).1
  dsimp only [dmErrExpr]
  unfold vcExprDiscard
  simp only [dmRegs3]
  vc_steps
  rw [hfl]
  dsimp only [CTy.unqual]
  rw [hlu]
  dsimp only [vcReadHeapPlace, zErrmsgElemTy, CTy.unqual]
  vc_steps
  simp (config := { decide := true }) only [true_implies, false_implies, true_and, and_true]
  obtain ⟨sbe, sblk, len, hrv_e, hsbe, hpe, hke, hstr_e⟩ := hent 7 (by decide)
  rw [dm_idx5, dm_padd7 (hm_tab.trans hm0_tab) hsz_tab]
  dsimp only
  refine ⟨⟨_, hm_tab.trans hm0_tab⟩, ?_⟩
  rw [dm_rv7 hm_tab hrv_e]
  dsimp only
  refine SymHeap1.vc_assign_eq_by_mem (fd := ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩) (cv := .ptr sbe 0) sh0
    (StructSchema.field?_mem (fld := "msg") (by deflate_schema_field_tac)).1 rfl rfl (by decide)
    (fun _ hp => by cases hp) (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?])
    (by simp only [ValScalarTyped, CTy.unqual]; exact Or.inr ⟨_, _, rfl⟩) ?_
  intro m1 sh1
  have hlib1 := LocalEffect.to_libGlobalsOk hlib3 sh1.eff (fun b hb _ => ⟨fun ht => (by
    rcases ht with ⟨r, hr, h1⟩
    simp only [List.mem_singleton] at hr; subst hr; dsimp only at h1; subst h1
    rw [Option.isNone_iff_eq_none.mp hm0sb] at hb; simp at hb), id, id⟩)
  have hne_e : sbe ≠ os0.errnoBlk := by
    intro heq
    obtain ⟨eblk, he, _, _, hep, _⟩ := h.base.errno_blk
    subst heq; rw [hsbe] at he; cases he; rw [hpe] at hep; cases hep
  have hsbe1 : m1.blocks sbe = m0.blocks sbe := hlib1.2.2.roGlobals sbe (by simp [hsbe]) hne_e
  have hmsgv : readField? prog.tags m1 (.ptr sb soff) "z_stream_s" "msg" = some (.ptr sbe 0) :=
    structAt_readField?_eq sh1.sAt rfl (by deflate_schema_field_tac) (by simp [FieldVals.set])
  have hmsgok : ∃ mb mblk, Val.ptr sbe 0 = .ptr mb 0 ∧ m1.blocks mb = some mblk ∧ mblk.kind = .global ∧
      mblk.perm = .ro ∧ CString m1 (.ptr sbe 0) :=
    ⟨sbe, sblk, rfl, hsbe1.trans hsbe, hke, hpe, sbe, 0, len, rfl, by
      unfold Mem.strlenAt at hstr_e ⊢; rw [hsbe1]; exact hstr_e⟩
  vc_steps
  first
    | exact ⟨⟨by decide, by decide⟩, ⟨(FrozenDeflatePostC.toC <| frozenDeflatePost_err hpre3 (MemBlocksUnchanged.refl m3) sh1 hcomp hmsgv hmsgok hlib1 (Or.inr (by decide)) (fun _ ai _ hai' _ _ _ _ => by rw [hai3] at hai'; injection hai' with e; omega)), dmXCL_noOut rfl rfl (by decide) (dm_msgw_nat (MemBlocksUnchanged.refl m3) sh1 hcomp _ (by decide)) (fun _ _ _ aI' _ h1 _ _ => by rw [dm_msgw_nat (MemBlocksUnchanged.refl m3) sh1 hcomp _ (by decide), hai3] at h1; injection h1 with e; exact e.symm) (fun _ dw' _ p' hi' _ _ h4 => by have e := deflateStateInv_unique_de hinv3 hi'; subst e; obtain ⟨b3, hb3, _⟩ := hinv3.owned_heap dw0.stBid (by simp [DeflateWitness.ownedList]); rw [readNatField?_congr_block _ (dm_msgw_blk sh1 (Ne.symm hsbne) (by simp [hb3])), hp0] at h4; injection h4 with e; exact e.symm)⟩, dmXEC_stEq (fun _ _ _ dw' ha hi => by obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha; have e := deflateStateInv_unique_de hinv3 hi; subst e; obtain ⟨b3, hb3, _⟩ := hinv3.owned_heap dw0.stBid (by simp [DeflateWitness.ownedList]); exact dm_msgw_blk sh1 (Ne.symm hsbne) (by simp [hb3])) (fun _ _ _ r dw' aO' ha _ _ hi _ _ => by obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha; have e := deflateStateInv_unique_de hinv3 hi; subst e; obtain ⟨b3, hb3, _⟩ := hinv3.owned_heap dw0.stBid (by simp [DeflateWitness.ownedList]); rw [readIntField?_congr_block _ (dm_msgw_blk sh1 (Ne.symm hsbne) (by simp [hb3]))]; unfold readIntField?; rw [hrd]; simp; omega), fun he => he.congr (dm_msgw_blk sh1 (dm_errno_ne_fresh h hlib3 hm0sb) (by obtain ⟨b, hb, _⟩ := he; simp [hb]))⟩
    | exact ⟨⟨(FrozenDeflatePostC.toC <| frozenDeflatePost_err hpre3 (MemBlocksUnchanged.refl m3) sh1 hcomp hmsgv hmsgok hlib1 (Or.inr (by decide)) (fun _ ai _ hai' _ _ _ _ => by rw [hai3] at hai'; injection hai' with e; omega)), dmXCL_noOut rfl rfl (by decide) (dm_msgw_nat (MemBlocksUnchanged.refl m3) sh1 hcomp _ (by decide)) (fun _ _ _ aI' _ h1 _ _ => by rw [dm_msgw_nat (MemBlocksUnchanged.refl m3) sh1 hcomp _ (by decide), hai3] at h1; injection h1 with e; exact e.symm) (fun _ dw' _ p' hi' _ _ h4 => by have e := deflateStateInv_unique_de hinv3 hi'; subst e; obtain ⟨b3, hb3, _⟩ := hinv3.owned_heap dw0.stBid (by simp [DeflateWitness.ownedList]); rw [readNatField?_congr_block _ (dm_msgw_blk sh1 (Ne.symm hsbne) (by simp [hb3])), hp0] at h4; injection h4 with e; exact e.symm)⟩, dmXEC_stEq (fun _ _ _ dw' ha hi => by obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha; have e := deflateStateInv_unique_de hinv3 hi; subst e; obtain ⟨b3, hb3, _⟩ := hinv3.owned_heap dw0.stBid (by simp [DeflateWitness.ownedList]); exact dm_msgw_blk sh1 (Ne.symm hsbne) (by simp [hb3])) (fun _ _ _ r dw' aO' ha _ _ hi _ _ => by obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha; have e := deflateStateInv_unique_de hinv3 hi; subst e; obtain ⟨b3, hb3, _⟩ := hinv3.owned_heap dw0.stBid (by simp [DeflateWitness.ownedList]); rw [readIntField?_congr_block _ (dm_msgw_blk sh1 (Ne.symm hsbne) (by simp [hb3]))]; unfold readIntField?; rw [hrd]; simp; omega), fun he => he.congr (dm_msgw_blk sh1 (dm_errno_ne_fresh h hlib3 hm0sb) (by obtain ⟨b, hb, _⟩ := he; simp [hb]))⟩



end Zlib.Proof
