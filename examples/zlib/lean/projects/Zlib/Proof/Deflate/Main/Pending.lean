import Zlib.Proof.Deflate.Main.LastFlush2

/-!
# `deflate()` segment 2b (`Zlib.Proof.DeflateMainPending`): the `if (s->pending != 0) … else if … ` split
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

def dmLeadIf : AnnStmt := match dmStmts.drop 8 with | s :: _ => s | [] => .block []
def dmLeadCond : CExpr := match dmLeadIf with | .ifStmt c _ _ => c | _ => .lit 0
def dmLeadThen : AnnStmt := match dmLeadIf with | .ifStmt _ t _ => t | x => x
def dmLeadElse : AnnStmt := match dmLeadIf with | .ifStmt _ _ (some f) => f | x => x

/-- `DM3Tail'` re-based: the continuation's post is over the post-`last_flush` memory `m3`
(`dm3Tail'_of_rebase`, `DeflateMainRebase`). -/
def DM3Tail3 {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf)
      { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m3, os := os }
      (dmStmts.drop 8)

/-- State after the leading block (when it falls through). -/
def DM4St (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m3 m4 : Mem) (os : OSState)
    (sb : BlockId) (soff : Int64) (st : BlockId) (flush : BitVec IntKind.i32.bits) (lf : Int) : Prop :=
  (m4 = m3 ∧ readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some 0 ∧
    (readNatField? prog.tags m3 (.ptr sb soff) "z_stream_s" "avail_in" = some 0 → lf = flush.toInt →
      flush.toInt ≠ 4 → False)) ∨
  (∃ p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p ∧ p ≠ 0 ∧
    FrozenFlushPendingPost prog gEnv m0 os0 m3 os [.ptr sb soff] .void m4 os ∧
    readNatField? prog.tags m4 (.ptr sb soff) "z_stream_s" "avail_out" ≠ some 0)

/-- Named hypothesis: the `then` block (`flush_pending`; `avail_out == 0` → `last_flush = -1`, `Z_OK`). -/
def DMLeadThen {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    ∀ p, readNatField? prog.tags m3 (.ptr st 0) "internal_state" "pending" = some p → p ≠ 0 →
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (kJoinOf (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) (fun s' => ∃ m4, DM4St prog gEnv m0 os0 m3 m4 os sb soff st flush lf ∧
        s' = { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m4, os := os }))
      { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m3, os := os } dmLeadThen

/-- Named hypothesis: the `else if (avail_in == 0 && RANK(flush) <= RANK(old_flush) && flush != Z_FINISH)`
`ERR_RETURN(strm, Z_BUF_ERROR)` branch. -/
def DMLeadElse {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    vcStmtGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (kJoinOf (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf) (fun s' => ∃ m4, DM4St prog gEnv m0 os0 m3 m4 os sb soff st flush lf ∧
        s' = { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m4, os := os }))
      { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m3, os := os } dmLeadElse

/-- Named hypothesis (segments 2c–5): the body after the leading block. -/
def DM4Tail {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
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
    vcStmtListGen true prog zlibPointerConfig (deflateMainSpecs h userExt B).toContracts gEnv (.int .i32)
      (dmKBCL prog gEnv m0 os0 m3 os [.ptr sb soff, .int .i32 flush] lf)
      { regs := dmRegs3 sb soff flush st (BitVec.ofInt IntKind.i32.bits lf), stack := [], mem := m4, os := os }
      (dmStmts.drop 9)

theorem dm_rf_u64 {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {stg fld : String}
    {schema : StructSchema} {fd : FieldDesc} {n : Nat}
    (hok : StructLayoutOK tags schema) (hty : schema.ty = .structTy stg) (hf : schema.field? fld = some fd)
    (hfty : fd.ty.unqual = .int .u64) (h : readNatField? tags m (.ptr b off) stg fld = some n) :
    readField? tags m (.ptr b off) stg fld = some (.int .u64 (BitVec.ofNat 64 n)) := by
  obtain ⟨_, hrv⟩ := readVal_u64_of_readNatField?_dw hok hty hf hfty h
  obtain ⟨hmem, hname⟩ := StructSchema.field?_mem hf
  have hfl : fieldLayout? tags (.structTy stg) fld = some (fd.off, fd.ty) := by
    rw [← hname, ← hty]; exact hok.fieldLayoutSome fd hmem
  unfold readField?; simp only [hfl, bind, Option.bind]; exact hrv

theorem dm_ne0_64 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem} {n : Nat} {K : Val → CTy → Prop}
    (hn : n < 2 ^ 64) (hk : K (.int .i32 (if n = 0 then 0 else 1)) (.int .i32)) :
    vcBinary cfg tags m .ne (.int .u64 (BitVec.ofNat 64 n)) (.int .u64) (.int .i32 0) (.int .i32) K := by
  unfold vcBinary vcIntBinOp
  simp only [CTy.intKind?]
  refine ⟨trivial, ?_⟩
  have e : IntKind.usualArith .u64 .i32 = .u64 := rfl
  simp only [e, valIntNum, IntKind.signed, Bool.false_eq_true, ↓reduceIte, Sem.cmpOrd]
  by_cases hz : n = 0
  · subst hz; simpa using hk
  · simp only [hz, ↓reduceIte] at hk
    have hm : ((n : Int) % 2 ^ 64) = n := Int.emod_eq_of_lt (by omega) (by omega)
    simpa [e, IntKind.bits, hm, hz, Nat.mod_eq_of_lt hn] using hk

theorem dm3Tail'_of {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler)
    (B : DeflateBlockFns prog gEnv m0 os0 userExt)
    (hth : DMLeadThen h userExt B) (hel : DMLeadElse h userExt B) (ht4 : DM4Tail h userExt B) :
    DM3Tail3 h userExt B := by
  intro m mc m3 os sb soff flush st lf hpre hx f1 f2 hmu hlibc hst hno hao hlf hmut hrd dw hdw hinv hinv3
  have hok_d := internalStateLayoutOK_of_init h
  obtain ⟨_, _, _, pend, _, _, _, _, _, _, _, _, _, _, _, _, _, hpend, _⟩ := hinv3.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hdw] at hpend
  obtain ⟨hp64, _⟩ := readVal_u64_of_readNatField?_dw hok_d rfl (by deflate_schema_field_tac) rfl hpend
  have rP : readField? prog.tags m3 (.ptr st 0) "internal_state" "pending" =
      some (.int .u64 (BitVec.ofNat 64 pend)) := dm_rf_u64 hok_d rfl (by deflate_schema_field_tac) rfl hpend
  have hsplit : dmStmts.drop 8 = dmLeadIf :: dmStmts.drop 9 := by rfl
  have hif : dmLeadIf = .ifStmt dmLeadCond dmLeadThen (some dmLeadElse) := by rfl
  rw [hsplit, hif]
  refine vcStmtListGen_if_join (fun s' => ∃ m4, DM4St prog gEnv m0 os0 m3 m4 os sb soff st flush lf ∧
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

end Zlib.Proof
