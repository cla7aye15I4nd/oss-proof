import Zlib.Proof.Deflate.Main.Entry2
import Zlib.Proof.Inffast.Ctx
import Zlib.Proof.Zutil.Alloc

/-!
# `deflate()` — the `ERR_RETURN` bodies (`Zlib.Proof.DeflateMainErrBody`)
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

theorem dm_errno_ne_fresh {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m : Mem} {os : OSState}
    {b : BlockId} (h : InitLibzAllProps prog gEnv m0 os0) (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (hm0 : (m0.blocks b).isNone = true) : os.errnoBlk ≠ b := by
  rw [hlib.2.2.errnoBlkEq]; intro e; subst e
  obtain ⟨eblk, he, _⟩ := h.base.errno_blk
  rw [he] at hm0; cases hm0

theorem dm_padd4 {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (hsz : blk.size = 80) :
    evalPtrAdd zlibPointerConfig tags m (.ptr b 0) (CTy.int IntKind.i8).const_.ptr.const_ 4 =
      some (.ptr b (Int64.ofInt 32)) := by
  unfold evalPtrAdd
  have h8 : sizeofTy tags (CTy.int IntKind.i8).const_.ptr.const_ = 8 := by simp [sizeofTy]
  have hg : ((0 : Int) ≤ 4 * max 1 8 ∧ (4 : Int) * max 1 8 ≤ 80) := by decide
  have h48 : (4 : Int64) * Int64.ofInt (max 1 8) = 32 := by decide
  simp [hb, hsz, h8, hg, h48]

theorem dm_rv4 {tags : TypeEnv} {m m0 : Mem} {b sb : BlockId}
    (hm : m.blocks b = m0.blocks b)
    (hrv : Sem.readVal tags m0 b (Int64.ofNat (8 * 4)) (.ptr (.const_ (.int .i8))) = some (.ptr sb 0)) :
    readVal tags m b (Int64.ofInt 32) (CTy.int IntKind.i8).const_.ptr.const_ = some (.ptr sb 0) := by
  rw [readVal_eq_of_blocks_eq tags hm]
  have h48 : (Int64.ofInt 32) = Int64.ofNat (8 * 4) := by decide
  rw [h48]
  unfold Sem.readVal at hrv ⊢
  simpa [CTy.unqual] using hrv

theorem dm_padd7 {tags : TypeEnv} {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (hsz : blk.size = 80) :
    evalPtrAdd zlibPointerConfig tags m (.ptr b 0) (CTy.int IntKind.i8).const_.ptr.const_ 7 =
      some (.ptr b (Int64.ofInt 56)) := by
  unfold evalPtrAdd
  have h8 : sizeofTy tags (CTy.int IntKind.i8).const_.ptr.const_ = 8 := by simp [sizeofTy]
  have hg : ((0 : Int) ≤ 7 * max 1 8 ∧ (7 : Int) * max 1 8 ≤ 80) := by decide
  have h48 : (7 : Int64) * Int64.ofInt (max 1 8) = 56 := by decide
  simp [hb, hsz, h8, hg, h48]

theorem dm_rv7 {tags : TypeEnv} {m m0 : Mem} {b sb : BlockId}
    (hm : m.blocks b = m0.blocks b)
    (hrv : Sem.readVal tags m0 b (Int64.ofNat (8 * 7)) (.ptr (.const_ (.int .i8))) = some (.ptr sb 0)) :
    readVal tags m b (Int64.ofInt 56) (CTy.int IntKind.i8).const_.ptr.const_ = some (.ptr sb 0) := by
  rw [readVal_eq_of_blocks_eq tags hm]
  have h48 : (Int64.ofInt 56) = Int64.ofNat (8 * 7) := by decide
  rw [h48]
  unfold Sem.readVal at hrv ⊢
  simpa [CTy.unqual] using hrv

theorem dm_idx2 : (BitVec.ofInt IntKind.i32.bits 2 -
    BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 2).toInt)).toInt = 4 := by decide

theorem dm_idx5 : (BitVec.ofInt IntKind.i32.bits 2 -
    BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 5).toInt)).toInt = 7 := by decide

theorem dmErr_of_zErrmsg {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) :
    DMErr h userExt B := by
  intro m mc os sb soff flush st n hpre hx hmu hlibc hn hfin5
  have hz := hx.zErrmsg
  have hpre0 := hpre
  obtain ⟨_, sp, fl, hargs, hst⟩ := hpre
  injection hargs with e1 _
  rcases hst with hbad | ⟨sb', soff', dw, nI, nO, aI, aO, owned, hd, hpt, htc, hinv, _, _, _, _, _, _, _, _, _,
    hm0sb, _, _, _, hao, _, _, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hok_s := zStreamLayoutOK_of_init h
  have hcomp := zStreamSchemaComplete_of_init h
  have htc_c : TypedCell prog.tags mc (.ptr sb soff) (.structTy "z_stream_s") := by
    rcases htc with ⟨b, o, blk, hp, hb, h1, h2, h3⟩; exact ⟨b, o, blk, hp, (hmu.2 b).trans hb, h1, h2, h3⟩
  have sh0 := SymHeap1.init (os := os) (typedCell_to_structAt_zStream h htc_c)
  obtain ⟨b_tab, blk_tab, hlu, hm0_tab, hp_tab, hk_tab, hsz_tab, _, hent⟩ := hz
  have hne_tab : b_tab ≠ os0.errnoBlk := by
    intro heq
    obtain ⟨eblk, he, hesz, _⟩ := h.base.errno_blk
    subst heq; rw [hm0_tab] at he; cases he; rw [hsz_tab] at hesz; exact absurd hesz (by decide)
  have hm_tab : mc.blocks b_tab = m0.blocks b_tab :=
    hlibc.2.2.roGlobals b_tab (by simp [hm0_tab]) hne_tab
  have hfl : fieldLayout? prog.tags (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) "msg" =
      some (48, .ptr (.const_ (.int .i8))) := by
    rw [← fieldLayout?_unqual]
    exact hok_s.fieldLayoutSome ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩
      (StructSchema.field?_mem (fld := "msg") (by deflate_schema_field_tac)).1
  dsimp only [dmErrExpr]
  unfold vcExprDiscard
  simp only [dmRegs2]
  vc_steps
  rw [hfl]
  dsimp only [CTy.unqual]
  rw [hlu]
  dsimp only [vcReadHeapPlace, zErrmsgElemTy, CTy.unqual]
  rcases hn with rfl | ⟨rfl, hao0⟩
  · vc_steps
    simp (config := { decide := true }) only [true_implies, false_implies, true_and, and_true]
    obtain ⟨sbe, sblk, len, hrv_e, hsbe, hpe, hke, hstr_e⟩ := hent 4 (by decide)
    rw [dm_idx2, dm_padd4 (hm_tab.trans hm0_tab) hsz_tab]
    dsimp only
    refine ⟨⟨_, hm_tab.trans hm0_tab⟩, ?_⟩
    rw [dm_rv4 hm_tab hrv_e]
    dsimp only
    refine SymHeap1.vc_assign_eq_by_mem (fd := ⟨"msg", 48, .ptr (.const_ (.int .i8)), 8, 8⟩) (cv := .ptr sbe 0) sh0
      (StructSchema.field?_mem (fld := "msg") (by deflate_schema_field_tac)).1 rfl rfl (by decide)
      (fun _ hp => by cases hp) (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?])
      (by simp only [ValScalarTyped, CTy.unqual]; exact Or.inr ⟨_, _, rfl⟩) ?_
    intro m1 sh1
    have hlib1 := LocalEffect.to_libGlobalsOk hlibc sh1.eff (fun b hb _ => ⟨fun ht => (by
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
      | exact ⟨⟨by decide, by decide⟩, ⟨(frozenDeflatePost_err hpre0 hmu sh1 hcomp hmsgv hmsgok hlib1 (Or.inl (by decide)) (fun hne => absurd (by decide) hne)).toC, dmX_noOut rfl rfl (by decide) (dm_msgw_nat hmu sh1 hcomp _ (by decide)) (fun _ h => absurd (by decide) h) (fun h => absurd (by decide) h)⟩, dmXET_r2 (by decide), fun he => he.congr ((dm_msgw_blk sh1 (dm_errno_ne_fresh h hlibc hm0sb) (by rw [hmu.2]; obtain ⟨b, hb, _⟩ := he; simp [hb])).trans (hmu.2 _))⟩
      | exact ⟨⟨(frozenDeflatePost_err hpre0 hmu sh1 hcomp hmsgv hmsgok hlib1 (Or.inl (by decide)) (fun hne => absurd (by decide) hne)).toC, dmX_noOut rfl rfl (by decide) (dm_msgw_nat hmu sh1 hcomp _ (by decide)) (fun _ h => absurd (by decide) h) (fun h => absurd (by decide) h)⟩, dmXET_r2 (by decide), fun he => he.congr ((dm_msgw_blk sh1 (dm_errno_ne_fresh h hlibc hm0sb) (by rw [hmu.2]; obtain ⟨b, hb, _⟩ := he; simp [hb])).trans (hmu.2 _))⟩
  · vc_steps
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
    have hlib1 := LocalEffect.to_libGlobalsOk hlibc sh1.eff (fun b hb _ => ⟨fun ht => (by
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
      | exact ⟨⟨by decide, by decide⟩, ⟨(frozenDeflatePost_err hpre0 hmu sh1 hcomp hmsgv hmsgok hlib1 (Or.inr (by decide)) (fun _ _ _ _ hao' hpos => by rw [hao0] at hao'; cases hao'; omega)).toC, dmX_noOut rfl rfl (by decide) (dm_msgw_nat hmu sh1 hcomp _ (by decide)) (fun _ _ _ aO' _ h2 h3 => by rw [dm_msgw_nat hmu sh1 hcomp _ (by decide), hao0] at h2; injection h2 with e; exact absurd e.symm h3) (fun _ _ aO' _ _ h2 h3 _ => by rw [dm_msgw_nat hmu sh1 hcomp _ (by decide), hao0] at h2; injection h2 with e; exact absurd e.symm h3)⟩, dmXET_stEq (fun sb' soff' fl' dw' ha hi => by
          obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
          have hsbo := dm_pre_sbo hpre0 hi
          have hne : dw'.stBid ≠ sb := fun e => hsbo (e ▸ by simp [DeflateWitness.ownedList])
          obtain ⟨blk, hb, _⟩ := hi.owned_heap dw'.stBid (by simp [DeflateWitness.ownedList])
          exact (dm_msgw_blk sh1 hne (by rw [hmu.2]; simp [hb])).trans (hmu.2 _)) (hfin5 rfl)
          (fun _ _ _ r dw' aO' ha _ _ _ h1 h2 => by
            obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
            rw [dm_msgw_nat hmu sh1 hcomp _ (by decide), hao0] at h1; injection h1 with e; exact absurd e.symm h2), fun he => he.congr ((dm_msgw_blk sh1 (dm_errno_ne_fresh h hlibc hm0sb) (by rw [hmu.2]; obtain ⟨b, hb, _⟩ := he; simp [hb])).trans (hmu.2 _))⟩
      | exact ⟨⟨(frozenDeflatePost_err hpre0 hmu sh1 hcomp hmsgv hmsgok hlib1 (Or.inr (by decide)) (fun _ _ _ _ hao' hpos => by rw [hao0] at hao'; cases hao'; omega)).toC, dmX_noOut rfl rfl (by decide) (dm_msgw_nat hmu sh1 hcomp _ (by decide)) (fun _ _ _ aO' _ h2 h3 => by rw [dm_msgw_nat hmu sh1 hcomp _ (by decide), hao0] at h2; injection h2 with e; exact absurd e.symm h3) (fun _ _ aO' _ _ h2 h3 _ => by rw [dm_msgw_nat hmu sh1 hcomp _ (by decide), hao0] at h2; injection h2 with e; exact absurd e.symm h3)⟩, dmXET_stEq (fun sb' soff' fl' dw' ha hi => by
          obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
          have hsbo := dm_pre_sbo hpre0 hi
          have hne : dw'.stBid ≠ sb := fun e => hsbo (e ▸ by simp [DeflateWitness.ownedList])
          obtain ⟨blk, hb, _⟩ := hi.owned_heap dw'.stBid (by simp [DeflateWitness.ownedList])
          exact (dm_msgw_blk sh1 hne (by rw [hmu.2]; simp [hb])).trans (hmu.2 _)) (hfin5 rfl)
          (fun _ _ _ r dw' aO' ha _ _ _ h1 h2 => by
            obtain ⟨rfl, rfl, rfl⟩ := dm_args_inj ha
            rw [dm_msgw_nat hmu sh1 hcomp _ (by decide), hao0] at h1; injection h1 with e; exact absurd e.symm h2), fun he => he.congr ((dm_msgw_blk sh1 (dm_errno_ne_fresh h hlibc hm0sb) (by rw [hmu.2]; obtain ⟨b, hb, _⟩ := he; simp [hb])).trans (hmu.2 _))⟩


end Zlib.Proof
