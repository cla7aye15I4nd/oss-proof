import Zlib.Proof.Deflate.Main.Finish
import Zlib.Proof.Deflate.Main.StatusInv

/-!
# `deflate()` segment 3a (`Zlib.Proof.DeflateMainBusy`):
`if (s->status == INIT_STATE && s->wrap == 0) s->status = BUSY_STATE;`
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

def dmBusyIf : AnnStmt := match dmStmts.drop 10 with | s :: _ => s | [] => .block []
def dmBusyCond : CExpr := match dmBusyIf with | .ifStmt c _ _ => c | _ => .lit 0
def dmBusyThen : AnnStmt := match dmBusyIf with | .ifStmt _ t _ => t | x => x

/-- Memory after segment 3a: unchanged, or `status` rewritten `INIT_STATE → BUSY_STATE` for a raw stream. -/
def DM6St (prog : Prog) (m4 m5 : Mem) (st : BlockId) : Prop :=
  m5 = m4 ∨
  (readIntField? prog.tags m4 (.ptr st 0) "internal_state" "status" = some 42 ∧
    readIntField? prog.tags m4 (.ptr st 0) "internal_state" "wrap" = some 0 ∧
    MemMutRange m4 m5 st 8 12 ∧
    readIntField? prog.tags m5 (.ptr st 0) "internal_state" "status" = some 113)

/-- `DM4St` keeps the invariant. -/
theorem dm4St_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {m3 m4 : Mem} {os : OSState}
    {sb : BlockId} {soff : Int64} {dw : DeflateWitness} {flush : BitVec IntKind.i32.bits} {lf : Int}
    (h4 : DM4St prog gEnv m0 os0 m3 m4 os sb soff dw.stBid flush lf)
    (hinv3 : DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw) :
    DeflateStateInv prog.tags gEnv m4 (.ptr sb soff) dw := by
  rcases h4 with ⟨rfl, _⟩ | ⟨p, _, _, hfpp, _⟩
  · exact hinv3
  · obtain ⟨⟨_, _, _, sp4, sb4, soff4, dw4, _, _, _, _, _, _, _, _, hargs4, hpt4, hinvA, hinv4, _⟩, _⟩ := hfpp
    injection hargs4 with e3 _; subst e3; injection hpt4 with e3 e4; subst e3 e4
    have e5 := deflateStateInv_unique_de hinv3 hinvA; subst e5
    exact hinv4

/-- Named hypothesis (segments 3b–5): the body after segment 3a (`dmStmts.drop 11`). -/
def DM6Tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m5, os := os } (dmStmts.drop 11)

theorem dm5Tail_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (ht6 : DM6Tail h userExt B) : DM5Tail h userExt B := by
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
  rw [hsplit, hif]
  refine vcStmtListGen_if_join (fun s' => ∃ m5, DM6St prog m4 m5 dw.stBid ∧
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

end Zlib.Proof
