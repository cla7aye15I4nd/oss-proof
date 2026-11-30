import Zlib.Proof.Deflate.Main.Finish
import Zlib.Proof.Deflate.Main.RankErr
import Zlib.Proof.Deflate.Main.ErrC

/-!
# `deflate()` segment 2c-err (`Zlib.Proof.DeflateMainFinishErr`): the FINISH check's
`ERR_RETURN(strm, Z_BUF_ERROR)` against the corrected post (correction 12).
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

/-- The FINISH check's `ERR_RETURN` when nothing was pending (`m4 = m3`). -/
def DMFinErr3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf →
    MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    ∀ dw, dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some 0 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "status" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) →
    vcExprDiscard prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv
      { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m3, os := os }
      [] [] (dmErrExpr 5)
      (fun s1 _ _ => vcExprR prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv s1 [] []
        (CExpr.unary .neg (CExpr.lit 5)).paren.paren fun rv _ s1 _ _ =>
          vcCast s1.mem (.int .i32) rv fun cv _ =>
            (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn cv s1.exitFn s1.os)


/-- Named hypothesis: the FINISH check's `ERR_RETURN` after the leading `flush_pending` wrote output
(post = `flush_pending` post composed with the `msg` write; pure memory-level assembly as in `DeflateMainRetPost`). -/
def DMFinErrFlushed {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ (m mc m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits)
    (st : BlockId) (lf : Int),
    DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] →
    DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] →
    0 ≤ flush.toInt → flush.toInt ≤ 5 →
    MemBlocksUnchanged m mc → LibGlobalsOk prog gEnv m0 os0 mc os →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) →
    readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null →
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf →
    MemMutRange mc m3 st 76 80 →
    readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) →
    ∀ dw, dw.stBid = st → DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw →
    DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw →
    ∀ m4 p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p → p ≠ 0 →
    FrozenFlushPendingPost prog gEnv m0 os0 m3 os [.ptr sb soff] .void m4 os →
    readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 →
    readField? prog.tags m4 (.ptr st 0) "internal_state" "status" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) →
    (∃ ai, readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some ai ∧ ai ≠ 0) →
    vcExprDiscard prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv
      { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m4, os := os }
      [] [] (dmErrExpr 5)
      (fun s1 _ _ => vcExprR prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv s1 [] []
        (CExpr.unary .neg (CExpr.lit 5)).paren.paren fun rv _ s1 _ _ =>
          vcCast s1.mem (.int .i32) rv fun cv _ =>
            (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf).onReturn cv s1.exitFn s1.os)


theorem dmFinErr3_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : DMFinErr3 h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 hp0 hst6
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
  have hst6I : readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "status" = some 666 := by
    unfold readIntField?; rw [hst6]; decide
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
    | exact ⟨⟨by decide, by decide⟩, ⟨(frozenDeflatePostC_err hpre3 (MemBlocksUnchanged.refl m3) sh1 hcomp hmsgv hmsgok hlib1 (Or.inr (by decide)) (fun _ _ _ _ _ _ dw' hi' hs' => by have e := deflateStateInv_unique_de hinv3 hi'; subst e; exact absurd hst6I hs')), dmXCL_noOut rfl rfl (by decide) (dm_msgw_nat (MemBlocksUnchanged.refl m3) sh1 hcomp _ (by decide)) (fun _ _ hst _ _ _ _ _ => absurd hst6I (hst _ hinv3)) (fun _ dw' _ p' hi' _ _ h4 => by have e := deflateStateInv_unique_de hinv3 hi'; subst e; obtain ⟨b3, hb3, _⟩ := hinv3.owned_heap dw0.stBid (by simp [DeflateWitness.ownedList]); rw [readNatField?_congr_block _ (dm_msgw_blk sh1 (Ne.symm hsbne) (by simp [hb3])), hp0] at h4; injection h4 with e; exact e.symm)⟩, dmXEC_stEq (fun _ _ _ dw' ha hi => by obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha; have e := deflateStateInv_unique_de hinv3 hi; subst e; obtain ⟨b3, hb3, _⟩ := hinv3.owned_heap dw0.stBid (by simp [DeflateWitness.ownedList]); exact dm_msgw_blk sh1 (Ne.symm hsbne) (by simp [hb3])) (fun _ _ _ r dw' aO' ha _ _ hi _ _ => by obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha; have e := deflateStateInv_unique_de hinv3 hi; subst e; obtain ⟨b3, hb3, _⟩ := hinv3.owned_heap dw0.stBid (by simp [DeflateWitness.ownedList]); rw [readIntField?_congr_block _ (dm_msgw_blk sh1 (Ne.symm hsbne) (by simp [hb3]))]; unfold readIntField?; rw [hrd]; simp; omega), fun he => he.congr (dm_msgw_blk sh1 (dm_errno_ne_fresh h hlib3 hm0sb) (by obtain ⟨b, hb, _⟩ := he; simp [hb]))⟩
    | exact ⟨⟨(frozenDeflatePostC_err hpre3 (MemBlocksUnchanged.refl m3) sh1 hcomp hmsgv hmsgok hlib1 (Or.inr (by decide)) (fun _ _ _ _ _ _ dw' hi' hs' => by have e := deflateStateInv_unique_de hinv3 hi'; subst e; exact absurd hst6I hs')), dmXCL_noOut rfl rfl (by decide) (dm_msgw_nat (MemBlocksUnchanged.refl m3) sh1 hcomp _ (by decide)) (fun _ _ hst _ _ _ _ _ => absurd hst6I (hst _ hinv3)) (fun _ dw' _ p' hi' _ _ h4 => by have e := deflateStateInv_unique_de hinv3 hi'; subst e; obtain ⟨b3, hb3, _⟩ := hinv3.owned_heap dw0.stBid (by simp [DeflateWitness.ownedList]); rw [readNatField?_congr_block _ (dm_msgw_blk sh1 (Ne.symm hsbne) (by simp [hb3])), hp0] at h4; injection h4 with e; exact e.symm)⟩, dmXEC_stEq (fun _ _ _ dw' ha hi => by obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha; have e := deflateStateInv_unique_de hinv3 hi; subst e; obtain ⟨b3, hb3, _⟩ := hinv3.owned_heap dw0.stBid (by simp [DeflateWitness.ownedList]); exact dm_msgw_blk sh1 (Ne.symm hsbne) (by simp [hb3])) (fun _ _ _ r dw' aO' ha _ _ hi _ _ => by obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha; have e := deflateStateInv_unique_de hinv3 hi; subst e; obtain ⟨b3, hb3, _⟩ := hinv3.owned_heap dw0.stBid (by simp [DeflateWitness.ownedList]); rw [readIntField?_congr_block _ (dm_msgw_blk sh1 (Ne.symm hsbne) (by simp [hb3]))]; unfold readIntField?; rw [hrd]; simp; omega), fun he => he.congr (dm_msgw_blk sh1 (dm_errno_ne_fresh h hlib3 hm0sb) (by obtain ⟨b, hb, _⟩ := he; simp [hb]))⟩



theorem dmFinishErr_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hfl : DMFinErrFlushed h userExt B) :
    DMFinishErr h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 h4
    hst4 hai4
  have h3 := dmFinErr3_of h userExt B m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut
    hrd dw hdw hinv hinv3
  have hfl' := hfl m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
  dsimp only [dmFinThen, dmFinIf, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  vc_steps
  rcases h4 with ⟨rfl, hpz, _⟩ | ⟨p, hp, hp0, hfp, hao4⟩
  · exact h3 hpz hst4
  · exact hfl' m4 p hp hp0 hfp hao4 hst4 hai4

end Zlib.Proof
