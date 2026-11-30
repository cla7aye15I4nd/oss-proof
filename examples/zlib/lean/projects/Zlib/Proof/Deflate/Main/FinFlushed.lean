import Zlib.Proof.Deflate.Main.FinishErr
import Zlib.Proof.Deflate.Main.FinPost

/-!
# `deflate()` segment 2c-err, flushed case (`Zlib.Proof.DeflateMainFinFlushed`): the FINISH check's
`ERR_RETURN` after the leading `flush_pending` produced output.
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

theorem dmFinErrFlushed_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : DMFinErrFlushed h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 p hp hp0 hfp hao4 hst4 hai4
  subst hdw
  have hfp0 := hfp
  obtain ⟨⟨_, _, hlib4, _, _, _, _, _, _, _, _, _, _, _, _, hargs4, hpt4, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpor4, _, _, _⟩, _⟩ := hfp
  injection hargs4 with e3 _; subst e3; injection hpt4 with e3 e4; subst e3 e4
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
  have hst4I : readIntField? prog.tags m4 (.ptr dw0.stBid 0) "internal_state" "status" = some 666 := by
    unfold readIntField?; rw [hst4]; decide
  have hok_s := zStreamLayoutOK_of_init h
  have hcomp := zStreamSchemaComplete_of_init h
  have htc3 : TypedCell prog.tags m3 (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases htc with ⟨b, o, blk, hp, hb, h1, h2, h3⟩; injection hp with e1 e2; subst e1 e2
    exact ⟨_, _, blk, rfl, hS.trans hb, h1, h2, h3⟩
  have htc_c : TypedCell prog.tags m4 (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases htc3 with ⟨_, _, blk, hp, hb, hperm, hin, hal⟩; injection hp with e1 e2; subst e1 e2
    obtain ⟨blk', hb', hsz, hal', hperm', _, hbase⟩ := hpor4.1 blk hb
    refine ⟨_, _, blk', rfl, hb', hperm'.trans hperm, ?_, ?_⟩
    · simp only [Mem.inBounds, hsz] at hin ⊢; exact hin
    · simp only [Mem.isAligned, hbase, hal'] at hal ⊢; exact hal
  have sh0 := SymHeap1.init (os := os) (typedCell_to_structAt_zStream h htc_c)
  obtain ⟨b_tab, blk_tab, hlu, hm0_tab, hp_tab, hk_tab, hsz_tab, _, hent⟩ := hz
  have hne_tab : b_tab ≠ os0.errnoBlk := by
    intro heq
    obtain ⟨eblk, he, hesz, _⟩ := h.base.errno_blk
    subst heq; rw [hm0_tab] at he; cases he; rw [hsz_tab] at hesz; exact absurd hesz (by decide)
  have hm_tab : m4.blocks b_tab = m0.blocks b_tab :=
    hlib4.2.2.roGlobals b_tab (by simp [hm0_tab]) hne_tab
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
  have hlib1 := LocalEffect.to_libGlobalsOk hlib4 sh1.eff (fun b hb _ => ⟨fun ht => (by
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
  have hP := dmFinFlushPost h m mc m3 m4 os sb soff flush dw0.stBid lf dw0 hpre0 hx f1 f2 hao hmu hlibc hmut hrd rfl
    hinv hinv3 ⟨p, hp, hp0⟩ hob hfp0 m1 _ _ sh1 hcomp hmsgv hmsgok hlib1 hst4I
  have hlf3' : ∀ dw', DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw' →
      readIntField? prog.tags m3 (.ptr dw'.stBid 0) "internal_state" "last_flush" = some flush.toInt :=
    fun dw' hi => by
      have e := deflateStateInv_unique_de hinv3 hi; subst e; unfold readIntField?; rw [hrd]; simp
  obtain ⟨⟨_, _, _, sp9, sb9, soff9, dw9, _, _, _, _, _, _, _, _, ha9, hp9, hiA9, hiB9, _, _, hfldFP, _⟩, _⟩ := id hfp0
  injection ha9 with e9 _; subst e9; injection hp9 with e9 e10; subst e9 e10
  have e11 := deflateStateInv_unique_de hinv3 hiA9; subst e11
  obtain ⟨b4, hb4, _⟩ := hiB9.owned_heap dw0.stBid hstO
  have hS14 : m1.blocks dw0.stBid = m4.blocks dw0.stBid := dm_msgw_blk sh1 (Ne.symm hsbne) (by simp [hb4])
  have hX := dmXEC_fld (prog := prog) (gEnv := gEnv) (m := m3) (m' := m1)
    (args := [.ptr sb soff, .int .i32 flush]) (ret := .int .i32 (BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 5).toInt)))
    (fun sb' soff' fl' dw' ha hi fld hfld => by
      obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv3 hi; subst e
      rw [readField?_congr_block _ hS14]
      exact hfldFP fld (by simp at hfld ⊢; rcases hfld with rfl | rfl | rfl | rfl <;> decide))
    (fun _ _ _ r dw' aO' ha _ _ hi _ _ => by
      obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
      have e := deflateStateInv_unique_de hinv3 hi; subst e
      have e2 : readIntField? prog.tags m1 (.ptr dw0.stBid 0) "internal_state" "last_flush" =
          readIntField? prog.tags m3 (.ptr dw0.stBid 0) "internal_state" "last_flush" := by
        unfold readIntField?; rw [readField?_congr_block _ hS14, hfldFP _ (by decide)]
      rw [e2, hlf3' dw0 hinv3]; simp; omega)
  first
    | exact ⟨⟨by decide, by decide⟩, ⟨hP.1, DeflateXCL0.toL f1 hlf3' hP.2⟩, hX,
      (fun he => by
      have h4 := dm_fp_errno hfp0 he
      exact h4.congr (dm_msgw_blk sh1 (dm_errno_ne_fresh h hlibc hm0sb) (by obtain ⟨b, hb, _⟩ := h4; simp [hb])))⟩
    | exact ⟨⟨hP.1, DeflateXCL0.toL f1 hlf3' hP.2⟩, hX,
      (fun he => by
      have h4 := dm_fp_errno hfp0 he
      exact h4.congr (dm_msgw_blk sh1 (dm_errno_ne_fresh h hlibc hm0sb) (by obtain ⟨b, hb, _⟩ := h4; simp [hb])))⟩

end Zlib.Proof
