import Zlib.Proof.Deflate.Main.Sem
import Zlib.Proof.Deflate.Main.Mid
import Zlib.Proof.Deflate.Main.Rebase

/-!
# `deflate()` — the segment chain at the operational level (`Zlib.Proof.DeflateMainSemChain`)

Each `DMkTailS` is `DMkTail` with its conclusion `vcStmtListGen … (dmStmts.drop n)` replaced by the operational
`DMSemL … (AnnStmt.eraseList (dmStmts.drop n))`; each step theorem is the old one with its final combinator
replaced by the operational one (`dmSemL_ifjoin`, `dmSemL_append`, `dmSemL_mono`). The head VCs are unchanged.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof.DeflateMain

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

def DM7TailS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    ∀ m4, DM4St prog gEnv m0 os0 m3 m4 os sb soff st flush lf →
    (readField? prog.tags m4 (.ptr st 0) "internal_state" "status" ≠ some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) ∨
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    ∀ m5, DM6St prog m4 m5 st → DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw →
    ∀ m6, DMGzPre prog gEnv m0 os0 m3 m6 os sb soff flush dw lf → DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw →
    DMSemL (deflateMainSpecs h userExt B) gEnv (.int .i32)
      (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m6, os := os } (AnnStmt.eraseList (dmStmts.drop 12))

def DM6TailS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    ∀ m4, DM4St prog gEnv m0 os0 m3 m4 os sb soff st flush lf →
    (readField? prog.tags m4 (.ptr st 0) "internal_state" "status" ≠ some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) ∨
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    ∀ m5, DM6St prog m4 m5 st → DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw →
    DMSemL (deflateMainSpecs h userExt B) gEnv (.int .i32)
      (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m5, os := os } (AnnStmt.eraseList (dmStmts.drop 11))

theorem dm6TailS_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hm5 : DMMidOf5 prog gEnv m0 os0) (hib : DMInitBlk h userExt B)
    (ht7 : DM7TailS h userExt B) : DM6TailS h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 h4 hfc
    m5 h6 hinv5
  have hib' := hib m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
    m4 h4 hfc m5 h6 hinv5
  have ht7' := ht7 m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
    m4 h4 hfc m5 h6 hinv5
  have hm5' := hm5 m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
    m4 h4 hfc m5 h6 hinv5
  subst hdw
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨sv, hsv, hsvm⟩ := hinv5.1.2.2.2.2.2.2.2.2.1
  have rST : readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits sv)) := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hsv
  have hsplit : dmStmts.drop 11 = dmInitIf :: dmStmts.drop 12 := by rfl
  have hif : dmInitIf = .ifStmt dmInitCond dmInitThen none := by rfl
  rw [hsplit, AnnStmt.eraseList_cons, hif]
  refine dmSemL_ifjoin _ (dmNoLbl_of_ann (fun _ => rfl)) (fun s' => ∃ m6, DMGzPre prog gEnv m0 os0 m3 m6 os sb soff flush dw lf ∧ DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw ∧ s' = { regs := dmRegs3 sb soff flush dw.stBid (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m6, os := os }) ?_ ?_
  rotate_left
  · rintro s' ⟨m6, h7, hi6, rfl⟩; exact ht7' m6 h7 hi6
  dsimp only [dmInitCond, dmInitIf, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "status")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rST
  rw [vcExprR_lit_mk]
  refine dm_eqi ?_
  have hs42 : (BitVec.ofInt IntKind.i32.bits sv).toInt = (BitVec.ofInt IntKind.i32.bits 42).toInt ↔ sv = 42 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsvm
    rcases hsvm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  by_cases hc : (BitVec.ofInt IntKind.i32.bits sv).toInt = (BitVec.ofInt IntKind.i32.bits 42).toInt
  · simp only [hc, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      not_false_eq_true, true_implies]
    have e := hs42.mp hc; subst e
    exact hib' hsv
  · simp only [hc, ↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and,
      not_false_eq_true, true_implies]
    have hne : readIntField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "status" ≠ some 42 := by
      rw [hsv]; intro e; exact hc (hs42.mpr (Option.some.inj e))
    first | exact ⟨m5, hm5' hne, hinv5, rfl⟩ | exact ⟨m5, hm5' hne, hinv5⟩

def DM5TailS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    ∀ m4, DM4St prog gEnv m0 os0 m3 m4 os sb soff st flush lf →
    (readField? prog.tags m4 (.ptr st 0) "internal_state" "status" ≠ some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) ∨
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some 0) →
    DMSemL (deflateMainSpecs h userExt B) gEnv (.int .i32)
      (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m4, os := os } (AnnStmt.eraseList (dmStmts.drop 10))

theorem dm5TailS_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht6 : DM6TailS h userExt B) : DM5TailS h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 h4 hfc
  have ht6' := ht6 m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
    m4 h4 hfc
  subst hdw
  have hok_d := internalStateLayoutOK_of_init h
  have hinv4 := dm4St_inv h4 hinv3
  obtain ⟨sv, hsv, hsvm⟩ := hinv4.1.2.2.2.2.2.2.2.2.1
  obtain ⟨wv, hwv, hw1, hw2⟩ := hinv4.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hlib, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, hinv0, _, _, _, _, _, _, _, hsbo, hfr, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv hinv0; subst hdw0
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  have hne : dw.stBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfr dw.stBid hstO).2
  have hsa : StructAt prog.tags m4 dw.stBid 0 internalStateSchema true FieldVals.empty := by
    obtain ⟨blk, hb, hk, hp, hsz, hal⟩ := hinv4.1.2.1
    refine HeapRwBlock.to_structAt_of_aligned hok_d ⟨blk, hb, hk, hp, by exact hsz, by exact hal⟩ ?_
    intro blk' hb'
    have rStrm : readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "strm" = some (.ptr sb soff) :=
      hinv4.1.2.2.2.2.2.2.2.1
    have hrs := readVal_of_readField?_schema hok_d rfl (by deflate_schema_field_tac) rStrm
    have h0 : Int64.ofInt ((0 : Int64).toInt + ((0 : Nat) : Int)) = 0 := by decide
    rw [h0] at hrs
    exact isAligned_8_of_readVal_ptr (tags := prog.tags) (el := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) hb' hrs
  have rST : readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits sv)) := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hsv
  have rWR : readField? prog.tags m4 (.ptr dw.stBid 0) "internal_state" "wrap" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits wv)) := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hwv
  have hsplit : dmStmts.drop 10 = dmBusyIf :: dmStmts.drop 11 := by rfl
  have hif : dmBusyIf = .ifStmt dmBusyCond dmBusyThen none := by rfl
  rw [hsplit, AnnStmt.eraseList_cons, hif]
  refine dmSemL_ifjoin _ (dmNoLbl_of_ann (fun _ => rfl)) (fun s' => ∃ m5, DM6St prog m4 m5 dw.stBid ∧
      DeflateStateInv prog.tags gEnv m5 (.ptr sb soff) dw ∧ s' = { regs := dmRegs3 sb soff flush dw.stBid (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m5, os := os }) ?_ ?_
  rotate_left
  · rintro s' ⟨m5, h6, hi5, rfl⟩; exact ht6' m5 h6 hi5
  dsimp only [dmBusyCond, dmBusyThen, dmBusyIf, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "status")
    (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rST
  rw [vcExprR_lit_mk]
  refine dm_eqi ?_
  by_cases hc : (BitVec.ofInt IntKind.i32.bits sv).toInt = (BitVec.ofInt IntKind.i32.bits 42).toInt
  · simp only [hc, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      not_false_eq_true, true_implies]
    vc_steps
    apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "wrap")
      (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
      (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
    · exact rWR
    rw [vcExprR_lit_mk]
    refine dm_eqi ?_
    by_cases hw : (BitVec.ofInt IntKind.i32.bits wv).toInt = (BitVec.ofInt IntKind.i32.bits 0).toInt
    · simp only [hw, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
        not_false_eq_true, true_implies]
      vc_steps
      have hs42 : sv = 42 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsvm
        rcases hsvm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hc (by decide)
      have hw0 : wv = 0 := by
        have : wv = -2 ∨ wv = -1 ∨ wv = 0 ∨ wv = 1 ∨ wv = 2 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hw (by decide)
      subst hs42 hw0
      apply sh1_vcExprDiscard_assign_arrow hsa
      focus reg_lookup_tac
      focus decide
      focus str_not_mem_tac
      focus rfl
      focus rfl
      focus deflate_schema_field_tac
      focus decide
      vc_steps
      refine StructAt.vc_write_match_at (fd := ⟨"status", 8, .int .i32, 4, 4⟩) (fld := "status") hsa
        (by deflate_schema_field_tac) rfl (by decide) (fun _ hp => by cases hp) ?_
      refine vcCast_of_pure (rv := .int .i32 113)
        (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
      refine ⟨⟨_, rfl⟩, fun m5 _ hs5 hmut5 => ?_⟩
      have hm5 : MemMutRange m4 m5 dw.stBid 8 12 := by
        have h0 : (0 : Int64).toInt.toNat = 0 := by decide
        simpa only [h0, Nat.zero_add] using hmut5
      have hrd5 := structAt_readField?_eq hs5 rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
      have hst5 : readIntField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "status" = some 113 := by
        unfold readIntField?; rw [hrd5]; decide
      exact ⟨m5, Or.inr ⟨hsv, hwv, hm5, hst5⟩, dm_inv_after_status h hinv4 hsbo hne hm5 hst5 (by rw [hsv]; simp), by
        simp [SymState.exitBlock, freeStack_nil, dmRegs3]⟩
    · simp only [hw, ↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and,
        not_false_eq_true, true_implies]
      first | exact ⟨m4, Or.inl rfl, hinv4, rfl⟩ | exact ⟨m4, Or.inl rfl, hinv4⟩
  · simp only [hc, ↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and,
      not_false_eq_true, true_implies]
    first | exact ⟨m4, Or.inl rfl, hinv4, rfl⟩ | exact ⟨m4, Or.inl rfl, hinv4⟩

def DM4TailS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    ∀ m4, DM4St prog gEnv m0 os0 m3 m4 os sb soff st flush lf →
    DMSemL (deflateMainSpecs h userExt B) gEnv (.int .i32)
      (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf)
      { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m4, os := os }
      (AnnStmt.eraseList (dmStmts.drop 9))

theorem dm4TailS_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hfe : DMFinishErr h userExt B) (ht5 : DM5TailS h userExt B) : DM4TailS h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 h4
  have hfe' := hfe m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 h4
  have ht5' := ht5 m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 h4
  subst hdw
  have hok_d := internalStateLayoutOK_of_init h
  have hok_s := zStreamLayoutOK_of_init h
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, nI, nO, aI, aO, owned, hd, hpt, htc, hinv0, _, _, _, _, _, _,
    _, hsbo, _, _, _, _, hai0, _, _, _, _, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv0 hinv; subst hdw0
  have hsbne : sb ≠ dw0.stBid := fun e => hsbo (by rw [e]; simp [DeflateWitness.ownedList])
  have hS3 : m3.blocks sb = m.blocks sb := (hmut.2.1 sb hsbne).trans (hmu.2 sb)
  have key : DeflateStateInv prog.tags gEnv m4 (.ptr sb soff) dw0 ∧
      readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some aI := by
    rcases h4 with ⟨rfl, _⟩ | ⟨p, _, _, hfpp, _⟩
    · exact ⟨hinv3, (readNatField?_congr_block _ hS3).trans hai0⟩
    · obtain ⟨⟨_, _, _, sp4, sb4, soff4, dw4, _, _, _, _, _, _, _, _, hargs4, hpt4, hinvA, hinv4, _, hsf, _⟩, _⟩ :=
        hfpp
      injection hargs4 with e3 _; subst e3; injection hpt4 with e3 e4; subst e3 e4
      have e5 := deflateStateInv_unique_de hinv3 hinvA; subst e5
      refine ⟨hinv4, ?_⟩
      unfold readNatField?; rw [hsf "avail_in" (by simp), readField?_congr_block _ hS3]
      have := hai0; unfold readNatField? at this; exact this
  obtain ⟨hinv4, hai4⟩ := key
  obtain ⟨sv, hsv, _⟩ := hinv4.1.2.2.2.2.2.2.2.2.1
  have rST : readField? prog.tags m4 (.ptr dw0.stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits sv)) := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hsv
  obtain ⟨hlt, _⟩ := readVal_u32_of_readNatField?_schema hok_s rfl (by deflate_schema_field_tac) rfl hai4
  have rAI : readField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" =
      some (.int .u32 (BitVec.ofNat 32 aI)) := dm_rf_u32 hok_s rfl (by deflate_schema_field_tac) rfl hai4
  have hsplit : dmStmts.drop 9 = dmFinIf :: dmStmts.drop 10 := by rfl
  have hif : dmFinIf = .ifStmt dmFinCond dmFinThen none := by rfl
  rw [hsplit, AnnStmt.eraseList_cons, hif]
  refine dmSemL_ifjoin _ (dmNoLbl_of_ann (fun _ => rfl)) (fun s' => s' = { regs := dmRegs3 sb soff flush dw0.stBid (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m4, os := os } ∧ (readField? prog.tags m4 (.ptr dw0.stBid 0) "internal_state" "status" ≠ some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) ∨ readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some 0)) ?_ ?_
  rotate_left
  · rintro s' ⟨rfl, hc⟩; exact ht5' hc
  dsimp only [dmFinCond, dmFinIf, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  vc_steps
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "status")
    (b := dw0.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rST
  rw [vcExprR_lit_mk]
  refine dm_eqi ?_
  by_cases hc : (BitVec.ofInt IntKind.i32.bits sv).toInt = (BitVec.ofInt IntKind.i32.bits 666).toInt
  · have e666 : BitVec.ofInt IntKind.i32.bits sv = BitVec.ofInt IntKind.i32.bits 666 := by
      first | exact BitVec.eq_of_toInt_eq hc | exact BitVec.toInt_inj.mp hc
    simp only [hc, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      not_false_eq_true, true_implies]
    vc_steps
    apply vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "avail_in") (b := sb)
      (off := soff) (pty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)
      (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := []) hok_s rfl
    · exact rAI
    rw [vcExprR_lit_mk]
    refine dm_ne0 hlt ?_
    by_cases hz : aI = 0
    · subst hz
      simp only [↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and,
        not_false_eq_true, true_implies]
      first | exact ⟨rfl, Or.inr hai4⟩ | exact Or.inr hai4
    · simp only [hz, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
        not_false_eq_true, true_implies]
      exact hfe' (by rw [rST, e666]) ⟨aI, hai4, hz⟩
  · simp only [hc, ↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and,
      not_false_eq_true, true_implies]
    have hne666 : readField? prog.tags m4 (.ptr dw0.stBid 0) "internal_state" "status" ≠
        some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) := fun hh => hc (by
      rw [rST] at hh; injection hh with hh; injection hh with _ hh; rw [hh])
    first | exact ⟨rfl, Or.inl hne666⟩ | exact Or.inl hne666

def DM3Tail3S {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    DMSemL (deflateMainSpecs h userExt B) gEnv (.int .i32)
      (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf)
      { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m3, os := os }
      (AnnStmt.eraseList (dmStmts.drop 8))

theorem dm3Tail'S_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hth : DMLeadThen h userExt B) (hel : DMLeadElse h userExt B) (ht4 : DM4TailS h userExt B) :
    DM3Tail3S h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨_, _, _, pend, _, _, _, _, _, _, _, _, _, _, _, _, _, hpend, _⟩ := hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hdw] at hpend
  obtain ⟨hp64, _⟩ := readVal_u64_of_readNatField?_dw hok_d rfl (by deflate_schema_field_tac) rfl hpend
  have rP : readField? prog.tags m3 (.ptr st 0) "internal_state" "pending" =
      some (.int .u64 (BitVec.ofNat 64 pend)) := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hpend
  have hsplit : dmStmts.drop 8 = dmLeadIf :: dmStmts.drop 9 := by rfl
  have hif : dmLeadIf = .ifStmt dmLeadCond dmLeadThen (some dmLeadElse) := by rfl
  rw [hsplit, AnnStmt.eraseList_cons, hif]
  refine dmSemL_ifjoin _ (dmNoLbl_of_ann (fun _ => rfl)) (fun s' => ∃ m4, DM4St prog gEnv m0 os0 m3 m4 os sb soff st flush lf ∧
        s' = { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m4, os := os }) ?_ ?_
  rotate_left
  · rintro s' ⟨m4, h4, rfl⟩
    exact ht4 m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 h4
  have hcond : dmLeadCond = CExpr.binary BinOp.ne ((CExpr.var "s").arrow "pending") (CExpr.lit 0) := by rfl
  rw [hcond, vcExprR_binary_mk]
  apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "pending")
    (b := st) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
    (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
  · exact rP
  rw [vcExprR_lit_mk]
  refine dm_ne0_64 hp64 ?_
  by_cases hz : pend = 0
  · subst hz
    simp only [↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and,
      not_false_eq_true, true_implies]
    exact hel m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 hpend
  · simp only [hz, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      not_false_eq_true, true_implies]
    exact hth m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 pend
      hpend hz

def DM3Tail'S {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    DMSemL (deflateMainSpecs h userExt B) gEnv (.int .i32)
      (dmKBC prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
      { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m3, os := os }
      (AnnStmt.eraseList (dmStmts.drop 8))

theorem dm3Tail'S_of_rebase {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht : DM3Tail3S h userExt B) : DM3Tail'S h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
  subst hdw
  have hpre0 := hpre
  obtain ⟨hlib, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, hinv0, _, _, _, _, _, _, _, hsbo, hfr, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have hdw0 := deflateStateInv_unique_de hinv hinv0; subst hdw0
  have hstO : dw.stBid ∈ dw.ownedList := by simp [DeflateWitness.ownedList]
  obtain ⟨stblk, hstb, _⟩ := hinv.owned_heap dw.stBid hstO
  have hstc : mc.blocks dw.stBid = some stblk := (hmu.2 _).trans hstb
  have hne : dw.stBid ≠ os.errnoBlk := by rw [hlib.2.2.errnoBlkEq]; exact (hfr dw.stBid hstO).2
  have hsbne : sb ≠ dw.stBid := fun e => hsbo (by rw [e]; exact hstO)
  have hS : m3.blocks sb = m.blocks sb := (hmut.2.1 sb hsbne).trans (hmu.2 sb)
  have hTF : ∀ fld, fld ≠ "last_flush" → readField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" fld =
      readField? prog.tags m (.ptr dw.stBid 0) "internal_state" fld :=
    fun fld hf => (dm_lf_rf h hmut hstc hne fld hf).trans (readField?_congr_block _ (hmu.2 _))
  have hlf3 : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField?; rw [hrd]; simp
  refine dmSemL_mono ?_
    (ht m mc m3 os sb soff flush dw.stBid lf hpre0 hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw rfl hinv hinv3)
  refine ⟨fun s hs => ?_, fun _ hs => hs, fun _ hs => hs, fun v m' os' hs => ?_, fun _ _ hs => hs⟩
  · exact ⟨⟨frozenDeflatePost_lift_lf h hpre0 hmu hmut hinv hinv3 hrd hs.1.1,
      dmXC_lift_lf f1 hinv hinv3 hS hTF hlf3 hlf hs.1.2⟩, dmXEC_lift hinv hinv3 hTF hs.2.1,
      fun he => hs.2.2 (he.congr ((hmut.2.1 _ (Ne.symm hne)).trans (hmu.2 _)))⟩
  · exact ⟨⟨frozenDeflatePost_lift_lf h hpre0 hmu hmut hinv hinv3 hrd hs.1.1,
      dmXC_lift_lf f1 hinv hinv3 hS hTF hlf3 hlf hs.1.2⟩, dmXEC_lift hinv hinv3 hTF hs.2.1,
      fun he => hs.2.2 (he.congr ((hmut.2.1 _ (Ne.symm hne)).trans (hmu.2 _)))⟩

def DM3TailS {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    DMSemL (deflateMainSpecs h userExt B) gEnv (.int .i32)
      (dmKBC prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush])
      { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m3, os := os }
      (AnnStmt.eraseList (dmStmts.drop 8))

theorem dm3TailS_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht : DM3Tail'S h userExt B) : DM3TailS h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd
  have hpre0 := hpre
  obtain ⟨_, sp, fl, hargs, hstx⟩ := hpre
  injection hargs with e1 _
  rcases hstx with hbad | ⟨sb', soff', dw, nI, nO, aI, aO, owned, hd, hpt, htc, hinv, _, _, _, _, _, _, _,
    hsbo, hfr, _⟩
  · subst hbad; cases e1
  subst hpt; injection e1 with e1 e2; subst e1 e2
  have est : dw.stBid = st := by
    have := hinv.1.2.2.1; rw [hst] at this; injection this with this; injection this with this; exact this.symm
  subst est
  have hinvc := Zlib.Proof.TreesCore.deflateStateInv_congr_all hmu.2 hinv
  have hne : dw.stBid ≠ os.errnoBlk := by
    rw [hlibc.2.2.errnoBlkEq]; exact (hfr dw.stBid (by simp [DeflateWitness.ownedList])).2
  have hrd' : readIntField? prog.tags m3 (.ptr dw.stBid 0) "internal_state" "last_flush" = some flush.toInt := by
    unfold readIntField?; rw [hrd]; rfl
  have hfl2 : flush.toInt ≠ -2 := by omega
  exact ht m mc m3 os sb soff flush dw.stBid lf hpre0 hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw rfl hinv
    (dm_inv_after_lastFlush h hinvc hsbo hne hmut hrd' hfl2)

end Zlib.Proof
