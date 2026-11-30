import Zlib.Proof.Deflate.Main.DoneCH

/-!
# `deflate()` — the `block_done` branch split (`Zlib.Proof.DeflateMainDoneSplit`)

`dmDBDoneH_of`: `DMDBDoneH` (the re-annotated `block_done` branch) from `DMDBDoneParts`, which leaves per call
context an out-relation `Out` after the first `if` and `TSOut` after `_tr_stored_block`, and asks for
the `_tr_align` / `_tr_stored_block` calls, the facts linking them, and the tail
(`flush_pending(strm); if (strm->avail_out == 0) { s->last_flush = -1; return Z_OK; }`).
`CLEAR_HASH` + the `lookahead == 0` reset are proved here (`dm_full_flush_vc`), so the `flush == Z_FULL_FLUSH`
branch only asks that `Out` hold after them.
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
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- The `block_done` branch statements (`dmDBDoneBlkH = .block dmDoneL`). -/
def dmDoneL : List AnnStmt := match dmDBDoneBlkH with | .block l => l | _ => []

/-- The parts of the `block_done` branch, for one call context and the relations `Out` (after the first `if`)
and `TSOut` (after `_tr_stored_block`). -/
def DMDBDoneP {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (m3 : Mem) (os : OSState) (sb : BlockId) (soff : Int64)
    (flush : BitVec IntKind.i32.bits) (st : BlockId) (lf : Int) (dw : DeflateWitness) (m2 : Mem) (os1 : OSState)
    (bs : BitVec IntKind.u32.bits) (Out TSOut : Mem → OSState → Prop) : Prop :=
  (flush.toInt = 1 → ∀ K : ContPost,
    (∀ m' os', Out m' os' → K.normal { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m', os := os' }) →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 }
      (.expr ((CExpr.var "_tr_align").call [CExpr.var "s"]))) ∧
  (flush.toInt ≠ 1 → flush.toInt ≠ 5 → ∀ K : ContPost,
    (∀ m' os', TSOut m' os' → K.normal { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m', os := os' }) →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 }
      (.expr ((CExpr.var "_tr_stored_block").call
        [CExpr.var "s", CExpr.cast (CTy.int IntKind.i8).ptr (CExpr.lit 0), CExpr.lit 0 IntKind.i64 LitSuffix.L,
         CExpr.lit 0]))) ∧
  (∀ m' os', TSOut m' os' → flush.toInt = 3 → ∃ la,
    DeflateStateInv prog.tags gEnv m' (.ptr sb soff) dw ∧
    readNatField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "lookahead" = some la) ∧
  (∀ m' os', TSOut m' os' → flush.toInt ≠ 3 → Out m' os') ∧
  (∀ m' os' m4, TSOut m' os' → flush.toInt = 3 → DMCHOut prog.tags m' m4 os' dw → Out m4 os') ∧
  (flush.toInt = 5 → Out m2 os1) ∧
  (∀ m' os', Out m' os' →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { normal := fun s' => (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw).normal (s'.exitBlock 5 0)
        onBreak := fun s' => (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw).onBreak (s'.exitBlock 5 0)
        onContinue := fun s' => (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw).onContinue (s'.exitBlock 5 0)
        onReturn := (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw).onReturn
        onGoto := fun lbl s' => (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw).onGoto lbl (s'.exitBlock 5 0) }
      { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m', os := os' }
      (dmDoneL.drop 1))

/-- Named hypothesis: the parts of the `block_done` branch exist for every call context. -/
def DMDBDoneParts {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → bs.toNat = 1 →
    ∃ Out TSOut, DMDBDoneP h userExt B m3 os sb soff flush st lf dw m2 os1 bs Out TSOut

theorem dmDBDoneH_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hp : DMDBDoneParts h userExt B) : DMDBDoneH h userExt B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 h1
  obtain ⟨Out, TSOut, pTA, pTS, pInv, pNo3, p3, p5, pTail⟩ := hp m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 h1
  have hdw : dw.stBid = st := E.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hblk : dmDBDoneBlkH = .block (dmDoneL.take 1 ++ dmDoneL.drop 1) := by rfl
  rw [hblk, vcStmtGen_block_cons_mk' (by decide)]
  refine vcStmtListGen_append (J := fun s' => ∃ m' os', Out m' os' ∧
      s' = { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m', os := os' })
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · dsimp only [dmDoneL, dmDBDoneBlkH, dmCfgH, dmDBDoneBlk, dmDBStmts, dmDispThen, dmDispStmts, dmStmts,
      deflateMainAnn, deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux, annotateCStmtListAux, List.append_eq,
      List.cons_append, List.nil_append]
    simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte, AnnStmt.erase,
      AnnStmt.eraseList]
    dsimp only [annotateCStmtAux, annotateCStmtListAux]
    simp only [List.take_succ_cons, List.take_zero]
    rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_some_mk]
    simp only [dmRegsB, dmRegs3]
    vc_steps
    have e1 : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := by decide
    have e3 : (BitVec.ofInt IntKind.i32.bits 3).toInt = 3 := by decide
    have e5 : (BitVec.ofInt IntKind.i32.bits 5).toInt = 5 := by decide
    by_cases hf1 : flush.toInt = 1
    · simp (config := { decide := true }) only [Bool.false_eq_true, ite_false, ite_true, Classical.not_not, e1, e3, e5, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, decide_true, decide_false,
      not_false_eq_true, not_true_eq_false, ↓reduceIte, dm_one', dm_zero', false_implies, true_implies, and_true,
      true_and, vcBranch, vcTruthy, hf1]
      rw [vcStmtGen_block_cons_mk' (by decide), vcStmtListGen_singleton_mk]
      refine pTA hf1 _ (fun m' os' ho => ?_)
      dsimp only [SymState.exitBlock, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
      exact ⟨m', os', ho, rfl⟩
    · simp (config := { decide := true }) only [Bool.false_eq_true, ite_false, ite_true, Classical.not_not, e1, e3, e5, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, decide_true, decide_false,
      not_false_eq_true, not_true_eq_false, ↓reduceIte, dm_one', dm_zero', false_implies, true_implies, and_true,
      true_and, vcBranch, vcTruthy, hf1]
      rw [vcStmtGen_ifStmt_none_mk]
      vc_steps
      by_cases hf5 : flush.toInt = 5
      · simp (config := { decide := true }) only [Bool.false_eq_true, ite_false, ite_true, Classical.not_not, e1, e3, e5, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, decide_true, decide_false,
      not_false_eq_true, not_true_eq_false, ↓reduceIte, dm_one', dm_zero', false_implies, true_implies, and_true,
      true_and, vcBranch, vcTruthy, hf5]
        exact ⟨m2, os1, p5 hf5, rfl⟩
      · simp (config := { decide := true }) only [Bool.false_eq_true, ite_false, ite_true, Classical.not_not, e1, e3, e5, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, decide_true, decide_false,
      not_false_eq_true, not_true_eq_false, ↓reduceIte, dm_one', dm_zero', false_implies, true_implies, and_true,
      true_and, vcBranch, vcTruthy, hf5]
        rw [vcStmtGen_block_cons_mk' (by decide), vcStmtListGen_cons_mk]
        refine pTS hf1 hf5 _ (fun m' os' hts => ?_)
        dsimp only
        rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
        simp only [dmRegsB, dmRegs3]
        vc_steps
        by_cases hf3 : flush.toInt = 3
        · simp (config := { decide := true }) only [Bool.false_eq_true, ite_false, ite_true, Classical.not_not, e1, e3, e5, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, decide_true, decide_false,
      not_false_eq_true, not_true_eq_false, ↓reduceIte, dm_one', dm_zero', false_implies, true_implies, and_true,
      true_and, vcBranch, vcTruthy, hf3]
          obtain ⟨la, hinv, hla⟩ := pInv m' os' hts hf3
          subst hdw
          refine dm_full_flush_vc h userExt (dm_ctr_memset h userExt B) hinv hla ?_
          intro m4 hch
          dsimp only [SymState.exitBlock, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
          exact ⟨m4, os', p3 m' os' m4 hts hf3 hch, rfl⟩
        · simp (config := { decide := true }) only [Bool.false_eq_true, ite_false, ite_true, Classical.not_not, e1, e3, e5, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, decide_true, decide_false,
      not_false_eq_true, not_true_eq_false, ↓reduceIte, dm_one', dm_zero', false_implies, true_implies, and_true,
      true_and, vcBranch, vcTruthy, hf3]
          dsimp only [SymState.exitBlock, List.length, Nat.sub_self, List.drop, List.take, List.map, freeStack_nil]
          exact ⟨m', os', pNo3 m' os' hts hf3, rfl⟩
  · rintro s' ⟨m', os', hout, rfl⟩
    exact pTail m' os' hout

end Zlib.Proof
