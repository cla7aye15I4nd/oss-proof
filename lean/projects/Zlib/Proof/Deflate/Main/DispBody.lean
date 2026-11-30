import Zlib.Proof.Deflate.Main.Dispatch
import Zlib.Proof.Deflate.Main.Init.Sem

/-!
# `deflate()` — the dispatch block, split per statement (`Zlib.Proof.DeflateMainDispBody`)

`{ block_state bstate; bstate = <block function>(s, flush); if1 (FINISH_STATE); if2 (need_more /
finish_started return); if3 (block_done) }`. `DMDispBody` follows from `DMDBCall` (the block-function call) and
`DMDBIfs` (the three `if`s).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

local macro "sz_tac" : tactic => `(tactic| (first | decide | (simp [sizeofTy, alignofTy, ptrDiffLimit_val, ValScalarTyped, CTy.unqual]; done) |
  (simp [sizeofTy, alignofTy, ptrDiffLimit_val, ValScalarTyped, CTy.unqual] <;> decide)))

/-- The statements of the dispatch block. -/
def dmDBStmts : List AnnStmt := match dmDispThen with | .block l => l | _ => []

abbrev dmBsTy : CTy := CTy.typedef "block_state" (CTy.int IntKind.u32)

/-- Registers inside the dispatch block. -/
abbrev dmRegsB (sb : BlockId) (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId) (lf : Int)
    (v : Val) : RegEnv :=
  ("bstate", v, dmBsTy) :: dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf)

/-- The premises shared by the dispatch leaves. -/
def DMDBEnv (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m mc m3 : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId) (lf : Int) (dw : DeflateWitness) (mm : Mem) :
    Prop :=
  DeflatePre prog gEnv m0 os0 m os [.ptr sb soff, .int .i32 flush] ∧
  DMExtra prog gEnv m0 m [.ptr sb soff, .int .i32 flush] ∧
  0 ≤ flush.toInt ∧ flush.toInt ≤ 5 ∧
  MemBlocksUnchanged m mc ∧ LibGlobalsOk prog gEnv m0 os0 mc os ∧
  readField? prog.tags m (.ptr sb soff) "z_stream_s" "state" = some (.ptr st 0) ∧
  readField? prog.tags m (.ptr sb soff) "z_stream_s" "next_out" ≠ some .null ∧
  readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0 ∧
  readIntField? prog.tags m (.ptr st 0) "internal_state" "last_flush" = some lf ∧
  MemMutRange mc m3 st 76 80 ∧
  readField? prog.tags m3 (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 flush) ∧
  dw.stBid = st ∧ DeflateStateInv prog.tags gEnv m (.ptr sb soff) dw ∧
  DeflateStateInv prog.tags gEnv m3 (.ptr sb soff) dw ∧
  DMDispPre prog gEnv m0 os0 m3 mm os sb soff flush dw lf ∧
  (readNatField? prog.tags mm (.ptr sb soff) "z_stream_s" "avail_in" ≠ some 0 ∨
    readNatField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "lookahead" ≠ some 0 ∨
    (flush.toInt ≠ 0 ∧ readIntField? prog.tags mm (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666))

/-- What the block-function call leaves: one of the five block functions' frozen posts. -/
def DMDBCallOut {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (mm : Mem) (os : OSState) (st : BlockId)
    (flush : BitVec IntKind.i32.bits) (m1 : Mem) (os1 : OSState) (bs : BitVec IntKind.u32.bits) : Prop :=
  ∃ c ∈ [B.stored.spec, B.huff.spec, B.rle.spec, B.fast.spec, B.slow.spec],
    c.post mm os [.ptr st 0, .int .i32 flush] (.int .u32 bs) m1 os1

/-- The block exit continuation of the dispatch block. -/
abbrev dmDBK (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 : Mem) (os : OSState) (sb : BlockId)
    (soff : Int64) (flush : BitVec IntKind.i32.bits) (st : BlockId) (lf : Int) (dw : DeflateWitness) : ContPost :=
  let k : ContPost := { (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) with
    normal := fun s' => ∃ mm', DMTrlPre prog gEnv m0 os0 m3 mm' os sb soff flush dw lf ∧
      s' = dmS sb soff flush st lf mm' os }
  { normal := fun s' => k.normal (s'.exitBlock 4 0)
    onBreak := fun s' => k.onBreak (s'.exitBlock 4 0)
    onContinue := fun s' => k.onContinue (s'.exitBlock 4 0)
    onReturn := k.onReturn
    onGoto := fun lbl s' => k.onGoto lbl (s'.exitBlock 4 0) }

/-- Named hypothesis: `bstate = <block function>(s, flush);`. -/
def DMDBCall {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm (K : ContPost),
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      { K with normal := fun s' => ∃ m1 os1 bs, DMDBCallOut B mm os st flush m1 os1 bs ∧
        s' = { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m1, os := os1 } }
      { regs := dmRegsB sb soff flush st lf .undef, stack := [], mem := mm, os := os } ((dmDBStmts.drop 1).take 1)

/-- Named hypothesis: the three `if`s after the call. -/
def DMDBIfs {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw)
      { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m1, os := os1 } (dmDBStmts.drop 2)

theorem dmDispBody_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hc : DMDBCall h userExt B) (hi : DMDBIfs h userExt B) :
    DMDispBody h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3 mm hd hcond
  have E : DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm :=
    ⟨hpre, hx, f1, f2, hmu, hlibc, hst, hno, hao, hlf, hmut, hrd, hdw, hinv, hinv3, hd, hcond⟩
  have hblk : dmDispThen = .block dmDBStmts := by rfl
  rw [hblk]
  dsimp only [dmS]
  rw [vcStmtGen_block_cons_mk' (by decide)]
  rw [show dmDBStmts = dmDBStmts.take 1 ++ ((dmDBStmts.drop 1).take 1 ++ dmDBStmts.drop 2) by rfl]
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

local macro "vc_steps" : tactic => `(tactic| (
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]
  vc_unfold_to_loop
  try simp only [forall_eq, eq_self, true_and, and_true]))

theorem dm_vc_enum {prog : Prog} {gEnv : Env} {r : RegEnv} {m : Mem} {os : OSState} {x : String} {ev : Int}
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop} {o : Option (Val × CTy)}
    (ho : o = none) (hg : gEnv.lookup x = none) (he : Sem.enumConst? prog.tags x = some ev)
    (hk : K (Sem.ofIntCast .i32 ev) (.int .i32) { regs := r, stack := [], mem := m, os := os } [] []) :
    vcVarCont prog gEnv r [] m os [] [] x K o := by
  subst ho
  unfold vcVarCont
  simp only [List.lookup]
  rw [hg]; dsimp only; rw [he]; exact hk

theorem dm_equ {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {bs : BitVec IntKind.u32.bits} {c : Nat}
    {K : Val → CTy → Prop} (hc : (BitVec.ofInt 32 (c : Int)).toInt = (c : Int)) (hc32 : c < 2 ^ 31)
    (hk : K (.int .i32 (if bs.toNat = c then 1 else 0)) (.int .i32)) :
    vcBinary cfg tags m .eq (.int .u32 bs) (.int .u32) (Sem.ofIntCast .i32 (c : Int)) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  simp only [CTy.intKind?, Sem.ofIntCast]
  refine ⟨trivial, ?_⟩
  have hb : bs.toNat < 4294967296 := by have := bs.isLt; simpa [IntKind.bits] using this
  simp only [show IntKind.u32.usualArith IntKind.i32 = IntKind.u32 from rfl, valIntNum, IntKind.signed,
    Bool.false_eq_true, ↓reduceIte, Sem.cmpOrd, decide_eq_true_eq]
  have e1 : (BitVec.ofInt (IntKind.u32.usualArith IntKind.i32).bits (bs.toNat : Int)).toNat = bs.toNat := by
    rw [BitVec.toNat_ofInt]; show ((bs.toNat : Int) % ((2 ^ 32 : Nat) : Int)).toNat = _; omega
  have e2 : (BitVec.ofInt (IntKind.u32.usualArith IntKind.i32).bits
      (BitVec.ofInt IntKind.i32.bits (c : Int)).toInt).toNat = c := by
    rw [show (BitVec.ofInt IntKind.i32.bits (c : Int)).toInt = c from hc, BitVec.toNat_ofInt]
    show ((c : Int) % ((2 ^ 32 : Nat) : Int)).toNat = c; omega
  rw [e1, e2]
  have key : (((bs.toNat : Int) == (c : Int)) = true) = (bs.toNat = c) := by
    apply propext; simp only [beq_iff_eq]; exact ⟨fun h => by omega, fun h => by rw [h]⟩
  have key2 : ((bs.toNat : Int) = (c : Int)) = (bs.toNat = c) :=
    propext ⟨fun h => by omega, fun h => by rw [h]⟩
  first
    | (simp only [key]; exact hk)
    | (simp only [beq_iff_eq, key2]; exact hk)
    | (simp only [beq_iff_eq] at *; simp only [key2]; exact hk)

/-- `{ s->status = FINISH_STATE; }`. -/
theorem dm_db_stw {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {m1 : Mem} {os1 : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int} {v : Val}
    (hsa : StructAt prog.tags m1 st 0 internalStateSchema true FieldVals.empty)
    (hK : ∀ m2, MemMutRange m1 m2 st 8 12 →
      readIntField? prog.tags m2 (.ptr st 0) "internal_state" "status" = some 666 →
      K.normal { regs := dmRegsB sb soff flush st lf v, stack := [], mem := m2, os := os1 }) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := dmRegsB sb soff flush st lf v, stack := [], mem := m1, os := os1 }
      (.block [.expr (.assign .eq (.arrow (.var "s") "status") (.lit 666))]) := by
  rw [vcStmtGen_block_cons_mk' (by decide), vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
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
  refine vcCast_of_pure (rv := .int .i32 666)
    (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
  refine ⟨⟨_, rfl⟩, fun m2 _ hs2 hmut2 => ?_⟩
  have hm2 : MemMutRange m1 m2 st 8 12 := by
    have h0 : (0 : Int64).toInt.toNat = 0 := by decide
    simpa only [h0, Nat.zero_add] using hmut2
  have hrd2 := structAt_readField?_eq hs2 rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
  have hst2 : readIntField? prog.tags m2 (.ptr st 0) "internal_state" "status" = some 666 := by
    unfold readIntField?; rw [hrd2]; decide
  vc_steps
  first
    | exact hK m2 hm2 hst2
    | (simp only [SymState.exitBlock, freeStack_nil, dmRegs3, dmRegsB]; exact hK m2 hm2 hst2)
    | (simp [SymState.exitBlock, freeStack_nil, dmRegs3, dmRegsB]; exact hK m2 hm2 hst2)

theorem dm_db_if1 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {m1 : Mem} {os1 : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int}
    {bs : BitVec IntKind.u32.bits}
    (hsa : StructAt prog.tags m1 st 0 internalStateSchema true FieldVals.empty)
    (hK1 : (bs.toNat = 2 ∨ bs.toNat = 3) → ∀ m2, MemMutRange m1 m2 st 8 12 →
      readIntField? prog.tags m2 (.ptr st 0) "internal_state" "status" = some 666 →
      K.normal { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 })
    (hK0 : ¬ (bs.toNat = 2 ∨ bs.toNat = 3) →
      K.normal { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m1, os := os1 }) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m1, os := os1 }
      ((dmDBStmts.drop 2).take 1) := by
  dsimp only [dmDBStmts, dmDispThen, dmDispStmts, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  vc_steps
  refine dm_vc_enum (by simp [dmRegs3]) (h.base.gEnv_lookup_none _ (by decide))
    (by rw [h.prog_tags_eq]; exact enumConst_finish_started) ?_
  refine dm_equ (c := 2) (by decide) (by decide) ?_
  by_cases h2 : bs.toNat = 2
  · simp only [h2, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      true_implies]
    exact dm_db_stw h userExt B hsa (hK1 (Or.inl h2))
  · simp only [h2, ↓reduceIte, vcBranch, vcTruthy, dm_zero', false_implies, true_and, not_false_eq_true,
      true_implies]
    vc_steps
    refine dm_vc_enum (by simp [dmRegs3]) (h.base.gEnv_lookup_none _ (by decide))
      (by rw [h.prog_tags_eq]; exact enumConst_finish_done) ?_
    refine dm_equ (c := 3) (by decide) (by decide) ?_
    by_cases h3 : bs.toNat = 3
    · simp only [h3, ↓reduceIte, dm_one', not_true_eq_false, false_implies, and_true,
        true_implies]
      exact dm_db_stw h userExt B hsa (hK1 (Or.inr h3))
    · simp only [h3, ↓reduceIte, dm_zero', false_implies, true_and, not_false_eq_true,
        true_implies]
      exact hK0 (by rintro (e | e) <;> contradiction)

theorem dm_callout_cell {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (h : InitLibzAllProps prog gEnv m0 os0) (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    {mm : Mem} {os : OSState} {st : BlockId} {flush : BitVec IntKind.i32.bits} {m1 : Mem} {os1 : OSState}
    {bs : BitVec IntKind.u32.bits} (hco : DMDBCallOut B mm os st flush m1 os1 bs) :
    StructAt prog.tags m1 st 0 internalStateSchema true FieldVals.empty := by
  obtain ⟨c, hc, hpo⟩ := hco
  have hb : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr st 0, .int .i32 flush] (.int .u32 bs) m1 os1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [B.stored.post_eq] at hpo; exact hpo
    · rw [B.huff.post_eq] at hpo; exact hpo
    · rw [B.rle.post_eq] at hpo; exact hpo
    · rw [B.fast.post_eq] at hpo; exact hpo
    · rw [B.slow.post_eq] at hpo; exact hpo
  obtain ⟨⟨_, _, sPtr, fl, strmPtr, sb, soff, dw, _, _, _, _, _, _, _, _, _, _, _, _, hargs, hsp, hstp, _, _, _,
    hinv', _⟩, _⟩ := hb
  injection hargs with e1 _
  subst hstp
  rw [← e1] at hsp; injection hsp with e2 _
  have := dm_stCell h hinv'
  rw [← e2] at this; exact this

/-- The state after `if (bstate == finish_started || bstate == finish_done) s->status = FINISH_STATE;`. -/
def DMDBSt2 (prog : Prog) (m1 m2 : Mem) (st : BlockId) (bs : BitVec IntKind.u32.bits) : Prop :=
  ((bs.toNat = 2 ∨ bs.toNat = 3) ∧ MemMutRange m1 m2 st 8 12 ∧
    readIntField? prog.tags m2 (.ptr st 0) "internal_state" "status" = some 666) ∨
  (¬ (bs.toNat = 2 ∨ bs.toNat = 3) ∧ m2 = m1)

/-- Named hypothesis: `if2` (need_more / finish_started return) and `if3` (block_done). -/
def DMDBIf23 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw)
      { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 } (dmDBStmts.drop 3)

theorem dmDBIfs_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (h23 : DMDBIf23 h userExt B) : DMDBIfs h userExt B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs E hco
  rw [show dmDBStmts.drop 2 = (dmDBStmts.drop 2).take 1 ++ dmDBStmts.drop 3 by rfl]
  refine vcStmtListGen_append (J := fun s' => ∃ m2, DMDBSt2 prog m1 m2 st bs ∧
      s' = { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 })
    (fun _ => rfl) (fun _ => rfl)
    (dm_db_if1 h userExt B (dm_callout_cell h B hco) (fun hb m2 hm hs => ⟨m2, Or.inl ⟨hb, hm, hs⟩, rfl⟩)
      (fun hb => ⟨m1, Or.inr ⟨hb, rfl⟩, rfl⟩)) ?_
  rintro s' ⟨m2, h2, rfl⟩
  exact h23 m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2

theorem dm_db_ret {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {m2 : Mem} {os1 : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int}
    {v : Val} {a : Nat}
    (hsa : StructAt prog.tags m2 st 0 internalStateSchema true FieldVals.empty)
    (hao : readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" = some a)
    (hR : ∀ m3',
      ((a = 0 ∧ MemMutRange m2 m3' st 76 80 ∧
        readField? prog.tags m3' (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1))) ∨
       (a ≠ 0 ∧ m3' = m2)) → K.onReturn (.int .i32 0) m3' os1) :
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := dmRegsB sb soff flush st lf v, stack := [], mem := m2, os := os1 }
      (.block [.ifStmt (.binary .eq (.arrow (.var "strm") "avail_out") (.lit 0))
          (.block [.expr (.assign .eq (.arrow (.var "s") "last_flush") (.unary .neg (.lit 1)))]) none,
        .returnStmt (some (.lit 0))]) := by
  have hok_s := zStreamLayoutOK_of_init h
  obtain ⟨hlt, _⟩ := readVal_u32_of_readNatField?_schema hok_s rfl (by deflate_schema_field_tac) rfl hao
  have rAO : readField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" =
      some (.int .u32 (BitVec.ofNat 32 a)) := dm_rf_u32 hok_s rfl (by deflate_schema_field_tac) rfl hao
  rw [vcStmtGen_block_cons_mk' (by decide)]
  refine vcStmtListGen_if_join (fun s' => ∃ m3',
      ((a = 0 ∧ MemMutRange m2 m3' st 76 80 ∧
        readField? prog.tags m3' (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1))) ∨
       (a ≠ 0 ∧ m3' = m2)) ∧
      s' = { regs := dmRegsB sb soff flush st lf v, stack := [], mem := m3', os := os1 }) ?_ ?_
  · rw [vcExprR_binary_mk]
    apply vcExprR_arrow_readField?_schema (x := "strm") (stTag := "z_stream_s") (fld := "avail_out") (b := sb)
      (off := soff) (pty := CTy.typedef "z_streamp" (CTy.typedef "z_stream" (CTy.structTy "z_stream_s")).ptr)
      (sty := CTy.typedef "z_stream" (CTy.structTy "z_stream_s")) (mv := []) hok_s rfl
    · exact rAO
    rw [vcExprR_lit_mk]
    refine dm_eq0 hlt ?_
    by_cases hz : a = 0
    · subst hz
      simp only [↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
        true_implies]
      rw [vcStmtGen_block_cons_mk' (by decide), vcStmtListGen_singleton_mk, vcStmtGen_expr_mk]
      apply sh1_vcExprDiscard_assign_arrow hsa
      focus reg_lookup_tac
      focus decide
      focus str_not_mem_tac
      focus rfl
      focus rfl
      focus deflate_schema_field_tac
      focus decide
      vc_steps
      have em1 : BitVec.ofInt IntKind.i32.bits (-(BitVec.ofInt IntKind.i32.bits 1).toInt) = -1 := by decide
      rw [em1]
      refine ⟨⟨by decide, by decide⟩, ?_⟩
      refine StructAt.vc_write_match_at (fd := ⟨"last_flush", 76, .int .i32, 4, 4⟩) (fld := "last_flush") hsa
        (by deflate_schema_field_tac) rfl (by decide) (fun _ hp => by cases hp) ?_
      refine vcCast_of_pure (rv := .int .i32 (-1))
        (by simp [vcPureCast?, CTy.unqual, CTy.isVoid, CTy.intKind?, Sem.ofIntCast, IntKind.signed, valIntNum]) ?_
      refine ⟨⟨_, rfl⟩, fun m3' _ hs3 hmut3 => ?_⟩
      have hm3 : MemMutRange m2 m3' st 76 80 := by
        have h0 : (0 : Int64).toInt.toNat = 0 := by decide
        simpa only [h0, Nat.zero_add] using hmut3
      have hrd3 : readField? prog.tags m3' (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1)) :=
        structAt_readField?_eq hs3 rfl (by deflate_schema_field_tac) (FieldVals.set_self _ _ _)
      vc_steps
      first
        | exact ⟨m3', Or.inl ⟨rfl, hm3, hrd3⟩, rfl⟩
        | exact ⟨m3', Or.inl ⟨hm3, hrd3⟩, rfl⟩
        | exact ⟨m3', Or.inl ⟨hm3, hrd3⟩, by simp [dmRegs3, dmRegsB]⟩
    · simp only [hz, ↓reduceIte, vcBranch, vcTruthy, dm_zero', false_implies, true_and,
        not_false_eq_true, true_implies]
      exact ⟨m2, Or.inr ⟨hz, rfl⟩, rfl⟩
  · rintro s' ⟨m3', hc, rfl⟩
    rw [vcStmtListGen_singleton_mk, vcStmtGen_returnStmt_some_mk]
    vc_steps
    first
      | exact hR m3' hc
      | (simp only [SymState.exitBlock, freeStack_nil]; exact hR m3' hc)
      | (simp [SymState.exitFn_of_stack_nil]; exact hR m3' hc)

theorem dm_db_if2 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {m2 : Mem} {os1 : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int}
    {bs : BitVec IntKind.u32.bits} {a : Nat}
    (hsa : StructAt prog.tags m2 st 0 internalStateSchema true FieldVals.empty)
    (hao : readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" = some a)
    (hRet : (bs.toNat = 0 ∨ bs.toNat = 2) → ∀ m3',
      ((a = 0 ∧ MemMutRange m2 m3' st 76 80 ∧
        readField? prog.tags m3' (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1))) ∨
       (a ≠ 0 ∧ m3' = m2)) → K.onReturn (.int .i32 0) m3' os1)
    (hFall : ¬ (bs.toNat = 0 ∨ bs.toNat = 2) →
      K.normal { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 }) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 }
      ((dmDBStmts.drop 3).take 1) := by
  dsimp only [dmDBStmts, dmDispThen, dmDispStmts, dmStmts, deflateMainAnn, deflateTU_fn_deflate, annotateCStmt,
    annotateCStmtAux, annotateCStmtListAux, List.append_eq, List.cons_append, List.nil_append]
  simp only [List.drop, List.take, List.headD, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  rw [vcStmtListGen_singleton_mk, vcStmtGen_ifStmt_none_mk]
  vc_steps
  refine dm_vc_enum (by simp [dmRegs3]) (h.base.gEnv_lookup_none _ (by decide))
    (by rw [h.prog_tags_eq]; exact enumConst_need_more) ?_
  refine dm_equ (c := 0) (by decide) (by decide) ?_
  by_cases h0 : bs.toNat = 0
  · simp only [h0, ↓reduceIte, vcBranch, vcTruthy, dm_one', not_true_eq_false, false_implies, and_true,
      true_implies]
    exact dm_db_ret h userExt B hsa hao (hRet (Or.inl h0))
  · simp only [h0, ↓reduceIte, vcBranch, vcTruthy, dm_zero', false_implies, true_and, not_false_eq_true,
      true_implies]
    vc_steps
    refine dm_vc_enum (by simp [dmRegs3]) (h.base.gEnv_lookup_none _ (by decide))
      (by rw [h.prog_tags_eq]; exact enumConst_finish_started) ?_
    refine dm_equ (c := 2) (by decide) (by decide) ?_
    by_cases h2 : bs.toNat = 2
    · simp only [h2, ↓reduceIte, dm_one', not_true_eq_false, false_implies, and_true, true_implies]
      exact dm_db_ret h userExt B hsa hao (hRet (Or.inr h2))
    · simp only [h2, ↓reduceIte, dm_zero', false_implies, true_and, not_false_eq_true, true_implies]
      exact hFall (by rintro (e | e) <;> contradiction)

theorem dm_callout_ao {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    {mm : Mem} {os : OSState} {sb : BlockId} {soff : Int64} {dw : DeflateWitness}
    {flush : BitVec IntKind.i32.bits} {m1 : Mem} {os1 : OSState} {bs : BitVec IntKind.u32.bits}
    (hinv : DeflateStateInv prog.tags gEnv mm (.ptr sb soff) dw)
    (hco : DMDBCallOut B mm os dw.stBid flush m1 os1 bs) :
    ∃ a, readNatField? prog.tags m1 (.ptr sb soff) "z_stream_s" "avail_out" = some a := by
  obtain ⟨c, hc, hpo⟩ := hco
  have hb : FrozenDeflateBlockPost prog gEnv m0 os0 mm os [.ptr dw.stBid 0, .int .i32 flush] (.int .u32 bs)
      m1 os1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [B.stored.post_eq] at hpo; exact hpo
    · rw [B.huff.post_eq] at hpo; exact hpo
    · rw [B.rle.post_eq] at hpo; exact hpo
    · rw [B.fast.post_eq] at hpo; exact hpo
    · rw [B.slow.post_eq] at hpo; exact hpo
  obtain ⟨⟨_, _, sPtr, fl, strmPtr, sb2, soff2, dw2, _, _, _, _, _, _, _, aO', _, _, _, _, hargs, hsp, hstp, _, _,
    hinv2, _, _, _, _, _, _, _, _, _, _, hao', _⟩, _⟩ := hb
  injection hargs with e1 _
  subst hstp
  rw [← e1] at hsp; injection hsp with e2 _
  have hs1 := dm_inv_strm hinv
  have hs2 := dm_inv_strm hinv2
  rw [← e2] at hs2; rw [hs1] at hs2; injection hs2 with e3; injection e3 with e4 e5; subst e4 e5
  exact ⟨aO', hao'⟩

/-- Named hypothesis (semantic): the `need_more` / `finish_started` return. -/
def DMDBRet {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a m3',
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → (bs.toNat = 0 ∨ bs.toNat = 2) →
    readNatField? prog.tags m2 (.ptr sb soff) "z_stream_s" "avail_out" = some a →
    ((a = 0 ∧ MemMutRange m2 m3' st 76 80 ∧
      readField? prog.tags m3' (.ptr st 0) "internal_state" "last_flush" = some (.int .i32 (-1))) ∨
     (a ≠ 0 ∧ m3' = m2)) →
    (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw).onReturn (.int .i32 0) m3' os1

/-- Named hypothesis: the `block_done` `if` (and the block exit) for `bstate ∉ {need_more, finish_started}`. -/
def DMDBIf3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → ¬ (bs.toNat = 0 ∨ bs.toNat = 2) →
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw)
      { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 } (dmDBStmts.drop 4)

theorem dmDBIf23_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hr : DMDBRet B) (h3 : DMDBIf3 h userExt B) :
    DMDBIf23 h userExt B := by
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
  rw [show dmDBStmts.drop 3 = (dmDBStmts.drop 3).take 1 ++ dmDBStmts.drop 4 by rfl]
  refine vcStmtListGen_append (J := fun s' => ¬ (bs.toNat = 0 ∨ bs.toNat = 2) ∧
      s' = { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 })
    (fun _ => rfl) (fun _ => rfl)
    (dm_db_if2 h userExt B k2.1 k2.2
      (fun hb m3' hc => hr m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 a1 m3' E hco h2 hb k2.2 hc)
      (fun hb => ⟨hb, rfl⟩)) ?_
  rintro s' ⟨hb, rfl⟩
  exact h3 m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 hb

/-- The `block_done` then-block. -/
def dmDBDoneBlk : AnnStmt := match dmDBStmts.drop 4 with | [.ifStmt _ t _] => t | _ => .block []

theorem dm_db_if3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) {K : ContPost} {m2 : Mem} {os1 : OSState}
    {sb : BlockId} {soff : Int64} {flush : BitVec IntKind.i32.bits} {st : BlockId} {lf : Int}
    {bs : BitVec IntKind.u32.bits}
    (hThen : bs.toNat = 1 → vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv
      (.int .i32) K { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 }
      dmDBDoneBlk)
    (hElse : bs.toNat ≠ 1 →
      K.normal { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 }) :
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32) K
      { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 }
      (dmDBStmts.drop 4) := by
  have hsh : dmDBStmts.drop 4 = [.ifStmt (.binary .eq (.var "bstate") (.var "block_done")) dmDBDoneBlk none] := by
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

/-- Named hypothesis: the `block_done` branch (`_tr_align` / `_tr_stored_block` + `CLEAR_HASH`, `flush_pending`,
`avail_out == 0` return, else block exit). -/
def DMDBDone {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs → bs.toNat = 1 →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmDBK prog gEnv m0 os0 m3 os sb soff flush st lf dw)
      { regs := dmRegsB sb soff flush st lf (.int .u32 bs), stack := [], mem := m2, os := os1 } dmDBDoneBlk

/-- Named hypothesis (semantic): `finish_done` reaches the trailer (`DMTrlPre`). -/
def DMDBFinDone {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {userExt : ExtHandler}
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) : Prop :=
  ∀ m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2,
    DMDBEnv prog gEnv m0 os0 m mc m3 os sb soff flush st lf dw mm →
    DMDBCallOut B mm os st flush m1 os1 bs → DMDBSt2 prog m1 m2 st bs →
    ¬ (bs.toNat = 0 ∨ bs.toNat = 2) → bs.toNat ≠ 1 →
    os1 = os ∧ DMTrlPre prog gEnv m0 os0 m3 m2 os sb soff flush dw lf

theorem dmDBIf3_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt) (hd : DMDBDone h userExt B) (hf : DMDBFinDone B) :
    DMDBIf3 h userExt B := by
  intro m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 hn
  refine dm_db_if3 h userExt B (fun h1 => hd m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 h1)
    (fun h1 => ?_)
  obtain ⟨rfl, htrl⟩ := hf m mc m3 os sb soff flush st lf dw mm m1 os1 bs m2 E hco h2 hn h1
  first
    | exact ⟨m2, htrl, rfl⟩
    | exact ⟨m2, htrl, by simp [SymState.exitBlock, dmS, dmRegs3, dmRegsB]⟩

end Zlib.Proof
