import Zlib.Proof.Deflate.Main.Pending
import Zlib.Proof.Deflate.Init.EndSafe

/-!
# `deflate()` segment 2c (`Zlib.Proof.DeflateMainFinish`):
`if (s->status == FINISH_STATE && strm->avail_in != 0) ERR_RETURN(strm, Z_BUF_ERROR);`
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

def dmFinIf : AnnStmt := match dmStmts.drop 9 with | s :: _ => s | [] => .block []
def dmFinCond : CExpr := match dmFinIf with | .ifStmt c _ _ => c | _ => .lit 0
def dmFinThen : AnnStmt := match dmFinIf with | .ifStmt _ t _ => t | x => x

/-- Named hypothesis: the `ERR_RETURN(strm, Z_BUF_ERROR)` of the FINISH check (open: correction 12). -/
def DMFinishErr {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    readField? prog.tags m4 (.ptr st 0) "internal_state" "status" = some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) →
    (∃ ai, readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some ai ∧ ai ≠ 0) →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (kJoinOf (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) (fun s' => s' = { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m4, os := os } ∧ (readField? prog.tags m4 (.ptr st 0) "internal_state" "status" ≠ some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) ∨ readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some 0)))
      { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m4, os := os } dmFinThen

/-- Named hypothesis (segments 3–5): the body after the FINISH check (`dmStmts.drop 10`). -/
def DM5Tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m4, os := os } (dmStmts.drop 10)

theorem dm4Tail_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hfe : DMFinishErr h userExt B) (ht5 : DM5Tail h userExt B) : DM4Tail h userExt B := by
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
  rw [hsplit, hif]
  refine vcStmtListGen_if_join (fun s' => s' = { regs := dmRegs3 sb soff flush dw0.stBid (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m4, os := os } ∧ (readField? prog.tags m4 (.ptr dw0.stBid 0) "internal_state" "status" ≠ some (.int .i32 (BitVec.ofInt IntKind.i32.bits 666)) ∨ readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_in" = some 0)) ?_ ?_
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

end Zlib.Proof
