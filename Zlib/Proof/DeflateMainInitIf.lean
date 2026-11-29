import Zlib.Proof.DeflateMainBusy

/-!
# `deflate()` segment 3b (`Zlib.Proof.DeflateMainInitIf`): the `if (s->status == INIT_STATE) { … }` split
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

def dmInitIf : AnnStmt := match dmStmts.drop 11 with | s :: _ => s | [] => .block []
def dmInitCond : CExpr := match dmInitIf with | .ifStmt c _ _ => c | _ => .lit 0
def dmInitThen : AnnStmt := match dmInitIf with | .ifStmt _ t _ => t | x => x

/-- Memory after the INIT_STATE block when it falls through: unchanged (status was not `INIT_STATE`), or
the zlib header was emitted and flushed completely (`pending = 0`, `status = BUSY_STATE`). -/
def DM7St (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m5 m6 : Mem) (os : OSState)
    (sb : BlockId) (soff : Int64) (st : BlockId) : Prop :=
  (m6 = m5 ∧ readIntField? prog.tags m5 (.ptr st 0) "internal_state" "status" ≠ some 42) ∨
  (readIntField? prog.tags m5 (.ptr st 0) "internal_state" "status" = some 42 ∧
    readIntField? prog.tags m6 (.ptr st 0) "internal_state" "status" = some 113 ∧
    readNatField? prog.tags m6 (.ptr st 0) "internal_state" "pending" = some 0 ∧
    ∃ mh, FrozenFlushPendingPost prog gEnv m0 os0 mh os [.ptr sb soff] .void m6 os)

/-- Named hypothesis (segment 3b body): the INIT_STATE zlib-header block, entered with `status == INIT_STATE`. -/
def DMInitBlk {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    readIntField? prog.tags m5 (.ptr st 0) "internal_state" "status" = some 42 →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (kJoinOf (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) (fun s' => ∃ m6, DM7St prog gEnv m0 os0 m5 m6 os sb soff st ∧ DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw ∧ s' = { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m6, os := os })) { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m5, os := os } dmInitThen

/-- Named hypothesis (segments 3c–5): the body after the INIT_STATE block (`dmStmts.drop 12`). -/
def DM7Tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    ∀ m6, DM7St prog gEnv m0 os0 m5 m6 os sb soff st → DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m6, os := os } (dmStmts.drop 12)

theorem dm6Tail_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hib : DMInitBlk h userExt B) (ht7 : DM7Tail h userExt B) :
    DM6Tail h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 m4 h4 hfc
    m5 h6 hinv5
  have hib' := hib m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
    m4 h4 hfc m5 h6 hinv5
  have ht7' := ht7 m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
    m4 h4 hfc m5 h6 hinv5
  subst hdw
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨sv, hsv, hsvm⟩ := hinv5.1.2.2.2.2.2.2.2.2.1
  have rST : readField? prog.tags m5 (.ptr dw.stBid 0) "internal_state" "status" =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits sv)) := dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hsv
  have hsplit : dmStmts.drop 11 = dmInitIf :: dmStmts.drop 12 := by rfl
  have hif : dmInitIf = .ifStmt dmInitCond dmInitThen none := by rfl
  rw [hsplit, hif]
  refine vcStmtListGen_if_join (fun s' => ∃ m6, DM7St prog gEnv m0 os0 m5 m6 os sb soff dw.stBid ∧ DeflateStateInv prog.tags gEnv m6 (.ptr sb soff) dw ∧ s' = { regs := dmRegs3 sb soff flush dw.stBid (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m6, os := os }) ?_ ?_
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
    first | exact ⟨m5, Or.inl ⟨rfl, hne⟩, hinv5, rfl⟩ | exact ⟨m5, Or.inl ⟨rfl, hne⟩, hinv5⟩

end Zlib.Proof
