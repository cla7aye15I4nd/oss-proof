import Zlib.Proof.DeflateMainDBRet
import Zlib.Proof.DeflateMainDBFin
import Zlib.Proof.DeflateMainDBRetT
import Zlib.Proof.DeflateMainSemTop

/-!
# `deflate()` — the dispatch with a trivial `CLEAR_HASH` loop annotation (`Zlib.Proof.DeflateMainDispH`)

`deflateMainAnn = annotateCStmt {} body` gives the `CLEAR_HASH` `do … while (0)` the invariant `False`, so the
`block_done` branch (`DMDBDone`) is unprovable.  `dmDBDoneBlkH` re-annotates that branch with
`dmCfgH` (every loop: `fun s0 n s1 => s1 = s0 ∧ n = 0`, measure `0`); `dmDispStmtsH` is the dispatch with that
branch; it erases to the same C (`dmDispStmtsH_erase`), so `DMDispatchE` takes it as its annotation.  The glue
(`…H`) is the fixed-annotation chain re-run on the new list; the first three statements are shared.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate Zlib.Proof.DeflateMain

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

local macro "sz_tac" : tactic => `(tactic| (first | decide | (simp [sizeofTy, alignofTy, ptrDiffLimit_val, ValScalarTyped, CTy.unqual]; done) |
  (simp [sizeofTy, alignofTy, ptrDiffLimit_val, ValScalarTyped, CTy.unqual] <;> decide)))

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

local macro "vc_steps4" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

/-- Every loop gets the `do … while (0)` invariant: the state is the entry state, iteration count `0`. -/
def dmCfgH : AnnConfig := { loops := fun _ => some ⟨fun s0 n s1 => s1 = s0 ∧ n = 0, fun _ => 0⟩ }

/-- The `block_done` then-block, re-annotated with `dmCfgH`. -/
def dmDBDoneBlkH : AnnStmt := annotateCStmt dmCfgH dmDBDoneBlk.erase

def dmDBStmtsH : List AnnStmt :=
  dmDBStmts.take 4 ++ [.ifStmt (.binary .eq (.var "bstate") (.var "block_done")) dmDBDoneBlkH none]

def dmDispThenH : AnnStmt := .block dmDBStmtsH

def dmDispStmtsH : List AnnStmt :=
  [.ifStmt (match dmDispStmts.headD (.block []) with | .ifStmt c _ _ => c | _ => .lit 0) dmDispThenH none]

theorem dmDBDoneBlkH_erase : dmDBDoneBlkH.erase = dmDBDoneBlk.erase := erase_annotateCStmt _ _

theorem dmDispStmtsH_erase : AnnStmt.eraseList dmDispStmtsH = AnnStmt.eraseList dmDispStmts := by
  have e : dmDispStmts = [.ifStmt (match dmDispStmts.headD (.block []) with | .ifStmt c _ _ => c | _ => .lit 0)
      (.block (dmDBStmts.take 4 ++ [.ifStmt (.binary .eq (.var "bstate") (.var "block_done")) dmDBDoneBlk none]))
      none] := by rfl
  rw [e]
  simp only [dmDispStmtsH, dmDispThenH, dmDBStmtsH, dm_eraseList_append, AnnStmt.eraseList_cons,
    AnnStmt.eraseList_nil, AnnStmt.erase,
    dmDBDoneBlkH_erase]

def DMDispatchH {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    ∀ mm, DMDispPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with normal := fun s' => ∃ mm', DMTrlPre prog gEnv m0 os0 m3 mm' os sb soff flush dw lf ∧ s' = dmS sb soff flush st lf mm' os }
      (dmS sb soff flush st lf mm os) dmDispStmtsH

def DMDispBodyH {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    ∀ mm, DMDispPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf →
    (readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" ≠ some 0 ∨
      readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "lookahead" ≠ some 0 ∨
      (flush.toInt ≠ 0 ∧ readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666)) →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with normal := fun s' => ∃ mm', DMTrlPre prog gEnv m0 os0 m3 mm' os sb soff flush dw lf ∧ s' = dmS sb soff flush st lf mm' os }
      (dmS sb soff flush st lf mm os) dmDispThenH

def DMDBIfsH {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw)
      { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m1, os := os1 } (dmDBStmtsH.drop 2)

def DMDBIf23H {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw)
      { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 } (dmDBStmtsH.drop 3)

def DMDBIf3H {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → ¬ (bs.toNat = 0 ∨ bs.toNat = 2) →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw)
      { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 } (dmDBStmtsH.drop 4)

def DMDBDoneH {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → bs.toNat = 1 →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw)
      { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 } dmDBDoneBlkH

theorem dmDispBody_ofH {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hc : DMDBCall h userExt B) (hi : DMDBIfsH h userExt B) :
    DMDispBodyH h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hd hcond
  have E : DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm :=
    ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3, hd, hcond⟩
  have hblk : dmDispThenH = .block dmDBStmtsH := by rfl
  rw [hblk]
  dsimp only [dmS]
  rw [vcStmtGen_block_cons_mk' (by decide)]
  rw [show dmDBStmtsH = dmDBStmts.take 1 ++ ((dmDBStmts.drop 1).take 1 ++ dmDBStmtsH.drop 2) by rfl]
  refine vcStmtListGen_append (J := fun s' =>
      s' = { regs := dmRegsB sb soff flush st lf .undef, stack := [], mem := mm, os := os })
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · dsimp only [dmDBStmts, dmDispThen, dmDispStmts, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt,
      annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
    simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
    vc_unfold_to_loop
    first | (refine ⟨?_, ?_⟩ <;> sz_tac) | (refine ⟨?_, ?_, rfl⟩ <;> sz_tac)
  rintro s' rfl
  refine vcStmtListGen_append (J := fun s' => ∃ m1 os1 bs, DMDBCallOut B mm os st flush m1 os1 bs ∧
      s' = { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m1, os := os1 })
    (fun _ => rfl) (fun _ => rfl) (hc m mc m3 os sb soff flush st lf dw mm _ E) ?_
  rintro s' ⟨m1, os1, bs, hco, rfl⟩
  exact hi m mc m3 os sb soff flush st lf dw mm m1 os1 bs E hco

theorem dmDBIfs_ofH {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (h23 : DMDBIf23H h userExt B) : DMDBIfsH h userExt B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs E hco
  rw [show dmDBStmtsH.drop 2 = (dmDBStmts.drop 2).take 1 ++ dmDBStmtsH.drop 3 by rfl]
  refine vcStmtListGen_append (J := fun s' => ∃ m2, DMDBSt2 prog m1 m2 st bs ∧
      s' = { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 })
    (fun _ => rfl) (fun _ => rfl)
    (dm_db_if1 h userExt B (dm_callout_cell h B hco) (fun hb m2 hm hs => ⟨m2, Or.inl ⟨hb, hm, hs⟩, rfl⟩)
      (fun hb => ⟨m1, Or.inr ⟨hb, rfl⟩, rfl⟩)) ?_
  rintro s' ⟨m2, h2, rfl⟩
  exact h23 m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2

theorem dmDBIf23_ofH {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hr : DMDBRet B) (h3 : DMDBIf3H h userExt B) :
    DMDBIf23H h userExt B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2
  have hsa1 := dm_callout_cell h B hco
  have hdw := E.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hinvm : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw := E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.1
  obtain ⟨a1, hao1⟩ := dm_callout_ao B hinvm (hdw ▸ hco)
  have hst : st ≠ sb := by
    intro e
    obtain ⟨_, sp, fl, hargs, hstx⟩ := E.1
    injection hargs with e1 _
    rcases hstx with hbad | ⟨sb', soff', dw0, _, _, _, _, _, _, hpt, _, hinv0, _, _, _, _, _, _, _, hsbo, _⟩
    · subst hbad; cases e1
    subst hpt; injection e1 with e1 e2; subst e1 e2
    have e' := deflateStateInv_unique_de hinv0 E.2.2.2.2.2.2.2.2.2.2.2.2.2.1; subst e'
    exact hsbo (by rw [← e, ← hdw]; simp [DeflateWitness.ownedList])
  have k2 : StructAt prog.tags m2 st 0 internalStateSchema true FieldVals.empty ∧
      readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" = some a1 := by
    rcases h2 with ⟨_, hm, _⟩ | ⟨_, rfl⟩
    · refine ⟨(hsa1.of_memMut_field hm (fd := ⟨"status", 8, .int .i32, 4, 4⟩) (fld := "status")
        (by deflate_schema_field_tac) (by decide) (by decide)).weaken_vals, ?_⟩
      rw [readNatField?_congr_block _ (hm.2.1 sb (Ne.symm hst))]; exact hao1
    · exact ⟨hsa1, hao1⟩
  rw [show dmDBStmtsH.drop 3 = (dmDBStmts.drop 3).take 1 ++ dmDBStmtsH.drop 4 by rfl]
  refine vcStmtListGen_append (J := fun s' => ¬ (bs.toNat = 0 ∨ bs.toNat = 2) ∧
      s' = { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 })
    (fun _ => rfl) (fun _ => rfl)
    (dm_db_if2 h userExt B k2.1 k2.2
      (fun hb m3' hc => hr m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a1 m3' E hco h2 hb k2.2 hc)
      (fun hb => ⟨hb, rfl⟩)) ?_
  rintro s' ⟨hb, rfl⟩
  exact h3 m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 hb

theorem dm_db_if3H {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {m2 : Mem} {os1 : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int}
    {bs : BitVec IntKind.u32.bits}
    (hThen : bs.toNat = 1 → vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv
      (.int .i32) K { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 }
      dmDBDoneBlkH)
    (hElse : bs.toNat ≠ 1 →
      K.normal { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 }) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 }
      (dmDBStmtsH.drop 4) := by
  have hsh : dmDBStmtsH.drop 4 = [.ifStmt (.binary .eq (.var "bstate") (.var "block_done")) dmDBDoneBlkH none] := by
    rfl
  rw [hsh, vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  vc_steps
  refine dm_vc_enum (by simp [dmRegs3]) (h.base.gEnv_lookup_none _ (by decide))
    (by rw [h.prog_tags_eq]; exact enumConst_block_done) ?_
  refine dm_equ (c := 1) (by decide) (by decide) ?_
  by_cases h1 : bs.toNat = 1
  · simp only [h1, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      true_implies]
    exact hThen h1
  · simp only [h1, ↓reduceIte, vcBranch, vcTruthy, dm_zero', false_implies, true_and, not_false_eq_true,
      true_implies]
    exact hElse h1

theorem dmDBIf3_ofH {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hd : DMDBDoneH h userExt B) (hf : DMDBFinDone B) :
    DMDBIf3H h userExt B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 hn
  refine dm_db_if3H h userExt B (fun h1 => hd m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 h1)
    (fun h1 => ?_)
  obtain ⟨rfl, htrl⟩ := hf m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 hn h1
  first
    | exact ⟨m2, htrl, rfl⟩
    | exact ⟨m2, htrl, by simp [SymState.exitBlock, dmS, dmRegs3, dmRegsB]⟩

theorem dmDispatch_ofH {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hb : DMDispBodyH h userExt B) : DMDispatchH h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hd
  have hb' := hb m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hd
  subst hdw
  have hlf3d : ∀ dw', DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw' →
      readIntField? prog.tags m3 (.ptr dw'.stBid 0) "internal_state" "last_flush" = some flush.toInt :=
    fun dw' hi => by
      have e := deflateStateInv_unique_de hinv3 hi; subst e; unfold readIntField?; rw [hrd]; simp
  have hsplit : dmDispStmtsH = [.ifStmt (match dmDispStmts.headD (.block []) with | .ifStmt c _ _ => c | _ => .lit 0)
      dmDispThenH none] := by rfl
  rw [hsplit]
  dsimp only [dmS]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  dsimp only [dmDispStmts, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte, dmRegs3]
  vc_steps4
  have hok_s := zStreamLayoutOK_of_init h
  have hok_d := internalStateLayoutOK_of_init h
  have hinvm := hd.1.2.2.1
  obtain ⟨⟨_, _, sp, fl, r, hargs, _, hor⟩, _⟩ := hd.1.1
  injection hargs with e1 _
  rcases hor with ⟨hbad, _⟩ | ⟨sb', soff', dw', _, _, _, _, aI, aI', aO, aO', _, _, hpt, _, _, _, _, _, _, _, _,
    hai, _, hao, _, hai', _, hao', _⟩
  · rw [hbad] at e1; cases e1
  subst e1; injection hpt with e2 e3; subst e2 e3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hinvm.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlk, _⟩ := hpos
  obtain ⟨sv, hsv, hsvm⟩ := hinvm.1.2.2.2.2.2.2.2.2.1
  obtain ⟨hai32, _⟩ := readVal_u32_of_readNatField?_schema hok_s rfl (by deflate_schema_field_tac) rfl hai'
  have rAI : readField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" = some (.int .u32 (BitVec.ofNat 32 aI')) :=
    dm_rf_u32 hok_s rfl (by deflate_schema_field_tac) rfl hai'
  apply vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "avail_in") (b := sb)
    (off := soff) (pty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)
    (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := []) hok_s rfl
  · exact rAI
  rw [vcExprR_lit_mk]
  refine dm_ne0 hai32 ?_
  by_cases hz : aI' = 0
  · subst hz
    simp only [↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and,
      not_false_eq_true, true_implies]
    vc_steps4
    obtain ⟨look, hlk'⟩ : ∃ l, readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "lookahead" = some l :=
      ⟨_, hlk⟩
    obtain ⟨hlk32, _⟩ := readVal_u32_of_readNatField?_schema hok_d rfl (by deflate_schema_field_tac) rfl hlk'
    have rLK : readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "lookahead" =
        some (.int .u32 (BitVec.ofNat 32 look)) := dm_rf_u32 hok_d rfl (by deflate_schema_field_tac) rfl hlk'
    apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "lookahead")
      (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
      (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
    · exact rLK
    rw [vcExprR_lit_mk]
    refine dm_ne0 hlk32 ?_
    by_cases hz2 : look = 0
    · subst hz2
      simp only [↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and, not_false_eq_true, true_implies]
      vc_steps4
      by_cases hf : flush.toInt = 0
      · simp only [hf, bne_self_eq_false, Bool.false_eq_true, decide_false, ↓reduceIte, vcBranch, vcTruthy, dm_zero',
          not_true_eq_false, false_implies, true_and, not_false_eq_true, true_implies]
        first
          | exact ⟨mm, dm_trl_of_skip hd hai' (Or.inl hf) f1 hlf3d, rfl⟩
          | (vc_steps4; exact ⟨mm, dm_trl_of_skip hd hai' (Or.inl hf) f1 hlf3d, rfl⟩)
      · have hf' := hf
        simp only [bne_iff_ne, ne_eq, hf, not_false_eq_true, decide_true, ↓reduceIte, vcBranch, vcTruthy, dm_one',
          not_true_eq_false, false_implies, and_true, true_implies]
        vc_steps4
        have rST : readField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" =
            some (.int .i32 (BitVec.ofInt IntKind.i32.bits sv)) :=
          dm_rf_i32 hok_d rfl (by deflate_schema_field_tac) rfl hsv
        apply vcExprR_arrow_readField?_schema (x := "s") (stTag := "internal_state") (fld := "status")
          (b := dw.stBid) (off := 0) (pty := (CTy.typedef "deflate_state" (CTy.structTy "internal_state")).ptr)
          (sty := CTy.typedef "deflate_state" (CTy.structTy "internal_state")) (mv := []) hok_d rfl
        · exact rST
        rw [vcExprR_lit_mk]
        refine dm_nei ?_
        have hs66 : (BitVec.ofInt IntKind.i32.bits sv).toInt = (BitVec.ofInt IntKind.i32.bits 666).toInt ↔ sv = 666 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsvm
          rcases hsvm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        by_cases hs6 : (BitVec.ofInt IntKind.i32.bits sv).toInt = (BitVec.ofInt IntKind.i32.bits 666).toInt
        · simp only [hs6, ↓reduceIte, vcBranch, vcTruthy, dm_zero', not_true_eq_false, false_implies, true_and, not_false_eq_true, true_implies]
          have e6 := hs66.mp hs6; subst e6
          first
            | exact ⟨mm, dm_trl_of_skip hd hai' (Or.inr hsv) f1 hlf3d, rfl⟩
            | (vc_steps4; exact ⟨mm, dm_trl_of_skip hd hai' (Or.inr hsv) f1 hlf3d, rfl⟩)
        · simp only [hs6, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true, not_false_eq_true, true_implies]
          exact hb' (Or.inr (Or.inr ⟨hf', by rw [hsv]; exact fun e => hs6 (hs66.mpr (Option.some.inj e))⟩))
    · simp only [hz2, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true, not_false_eq_true, true_implies]
      exact hb' (Or.inr (Or.inl (by rw [hlk']; exact fun e => hz2 (Option.some.inj e))))
  · simp only [hz, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      not_false_eq_true, true_implies]
    exact hb' (Or.inl (by rw [hai']; exact fun e => hz (Option.some.inj e)))

theorem dmDispatchE_ofH {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hd : DMDispatchH h userExt B) : DMDispatchE h userExt B :=
  fun m mc m3 os sb soff flush st lf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 dw a13 a14 a15 mm a16 =>
    ⟨dmDispStmtsH, dmDispStmtsH_erase,
      hd m mc m3 os sb soff flush st lf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 dw a13 a14 a15 mm a16⟩

end Zlib.Proof
