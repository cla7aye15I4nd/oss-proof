import Zlib.Proof.Deflate.Stored.Spec

/-!
# `deflate_stored`: body shape, loop-exit predicates, narrowed obligations, and the loop glue
(`Zlib.Proof.DeflateStoredEntry`)
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

def dsRetTy : CTy := .typedef "block_state" (.int .u32)

def dsSPtrTy : CTy := .ptr (.typedef "deflate_state" (.structTy "internal_state"))

/-- Registers at the entry of the first loop (after the four declarations). -/
def dsRegs0 (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (mb used : BitVec IntKind.u32.bits) : RegEnv :=
  [("used", .int .u32 used, .int .u32), ("have", .undef, .int .u32), ("left", .undef, .int .u32),
   ("len", .undef, .int .u32), ("all", .undef, .int .i32), ("last", .int .i32 0, .int .i32),
   ("min_block", .int .u32 mb, .int .u32), ("flush", .int .i32 flush, .int .i32), ("s", .ptr stBid 0, dsSPtrTy)]

/-- The annotated `do { ... }` body of the first loop. -/
def dsDoBody (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match deflateStoredAnn prog gEnv m0 os0 with
  | .block (_ :: _ :: _ :: _ :: .doWhileLoop b _ _ _ :: _) => b
  | _ => .nop

def dsCond : CExpr := .binary .eq (.var "last") (.lit 0)

/-- The statements after the first loop. -/
def dsTail0 (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : AnnStmt :=
  match deflateStoredAnn prog gEnv m0 os0 with
  | .block (_ :: _ :: _ :: _ :: _ :: t :: _) => t
  | _ => .nop

def dsTailRest (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : List AnnStmt :=
  match deflateStoredAnn prog gEnv m0 os0 with
  | .block (_ :: _ :: _ :: _ :: _ :: _ :: t) => t
  | _ => []

def dsTail (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) : List AnnStmt :=
  dsTail0 prog gEnv m0 os0 :: dsTailRest prog gEnv m0 os0

def dsMinBlockExpr : CExpr :=
  .cast (.int .u32)
    ((CExpr.cond
      (CExpr.binary .gt ((CExpr.binary .sub ((CExpr.var "s").arrow "pending_buf_size") (.lit 5)).paren.paren)
        ((CExpr.var "s").arrow "w_size").paren)
      ((CExpr.var "s").arrow "w_size").paren
      (CExpr.binary .sub ((CExpr.var "s").arrow "pending_buf_size") (.lit 5)).paren.paren).paren.paren)

def dsUsedDecl : VarDecl :=
  { name := "used", ty := .int .u32, init? := some (.expr (((CExpr.var "s").arrow "strm").arrow "avail_in")) }

theorem deflateStoredAnn_shape (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) :
    deflateStoredAnn prog gEnv m0 os0 =
      .block (.decl { name := "min_block", ty := .int .u32, init? := some (.expr dsMinBlockExpr) } ::
        .decls [{ name := "last", ty := .int .i32, init? := some (.expr (.lit 0)) },
          { name := "all", ty := .int .i32 }] ::
        .decls [{ name := "len", ty := .int .u32 }, { name := "left", ty := .int .u32 },
          { name := "have", ty := .int .u32 }] ::
        .decl dsUsedDecl ::
        .doWhileLoop (dsDoBody prog gEnv m0 os0) dsCond (storedLoopInv prog gEnv m0 os0)
          (storedLoopMeas prog.tags) ::
        dsTail0 prog gEnv m0 os0 :: dsTailRest prog gEnv m0 os0) := rfl

/-! ## Loop-entry facts, iteration-end and loop-exit states -/

/-- Facts at the loop entry: the corrected precondition and the values bound to `min_block` / `used`. -/
def DsEntryFacts (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (m : Mem) (os : OSState)
    (stBid : BlockId) (flush : BitVec IntKind.i32.bits) (mb used : BitVec IntKind.u32.bits) : Prop :=
  DeflateStoredPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush] ∧
  ∃ sb soff pbs wsize aIn,
    readField? prog.tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "pending_buf_size" = some pbs ∧
    readNatField? prog.tags m (.ptr stBid 0) "internal_state" "w_size" = some wsize ∧
    readNatField? prog.tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aIn ∧
    mb.toNat = min (pbs - 5) wsize ∧ used.toNat = aIn

/-- `last = 1` facts: `flush == Z_FINISH`, all input consumed, `block_start = strstart`. -/
def StoredLastFacts (tags : TypeEnv) (m : Mem) (stBid : BlockId) (flush : BitVec IntKind.i32.bits) : Prop :=
  flush.toInt = 4 ∧ ∃ sb soff,
    readField? tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readNatField? tags m (.ptr sb soff) "z_stream_s" "avail_in" = some 0 ∧
    ∀ bks ss, readIntField? tags m (.ptr stBid 0) "internal_state" "block_start" = some bks →
      readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss → bks = ss

/-- `break` reasons of the first loop (`have = (bi_valid + 42) >> 3`, `have_out = avail_out - have`,
`left = strstart - block_start`): `avail_out < have`, or `len < min_block` with one of
`flush == Z_NO_FLUSH`, `len == 0 && flush != Z_FINISH` (then `left + avail_in = 0`), `!all`. -/
def StoredBreakFacts (tags : TypeEnv) (m : Mem) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mbN : Nat) : Prop :=
  ∃ sb soff bv aIn aOut ss bks,
    readField? tags m (.ptr stBid 0) "internal_state" "strm" = some (.ptr sb soff) ∧
    readNatField? tags m (.ptr stBid 0) "internal_state" "bi_valid" = some bv ∧
    readNatField? tags m (.ptr sb soff) "z_stream_s" "avail_in" = some aIn ∧
    readNatField? tags m (.ptr sb soff) "z_stream_s" "avail_out" = some aOut ∧
    readNatField? tags m (.ptr stBid 0) "internal_state" "strstart" = some ss ∧
    readIntField? tags m (.ptr stBid 0) "internal_state" "block_start" = some bks ∧
    (aOut < (bv + 42) / 8 ∨
      (flush.toInt = 0 ∧ ((ss : Int) - bks + aIn < mbN ∨ aOut - (bv + 42) / 8 < mbN)) ∨
      ((ss : Int) - bks + aIn = 0 ∧ flush.toInt ≠ 4) ∨
      (aOut - (bv + 42) / 8 < mbN ∧ ((aOut - (bv + 42) / 8 : Nat) : Int) < (ss : Int) - bks + aIn))

/-- Locals shape shared by the loop states. -/
def DsLocalsOk (s0 s2 : SymState) : Prop :=
  s2.os = s0.os ∧ s2.stack = s0.stack ∧
  (∀ x, x ∉ dsLoopLocals → s2.regs.lookup x = s0.regs.lookup x) ∧
  (∀ x, x ∈ (["len", "left", "have"] : List String) → ∃ v, s2.regs.lookup x = some (v, .int .u32)) ∧
  (∃ v, s2.regs.lookup "all" = some (v, .int .i32))

/-- State at the end of one pass of the loop body (before `while (last == 0)`). -/
def StoredIterEnd (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState) (n : Nat)
    (s2 : SymState) : Prop :=
  DsLocalsOk s0 s2 ∧
  ∃ l : BitVec IntKind.i32.bits, ∃ stBid flush,
    s2.regs.lookup "last" = some (.int .i32 l, .int .i32) ∧ (l = 0 ∨ l = 1) ∧
    s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    StoredLoopState prog gEnv m0 os0 s0.mem s2.mem s2.os stBid flush ∧
    (l = 0 → storedLoopMeas prog.tags s2 < n) ∧
    (l = 0 → StoredStrict prog.tags s0.mem s2.mem stBid flush) ∧
    (l = 1 → StoredLastFacts prog.tags s2.mem stBid flush)

/-- State after the first loop (via `break` with `last = 0`, or `while` exit with `last = 1`). -/
def StoredLoopExit (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState) (s0 : SymState)
    (s2 : SymState) : Prop :=
  DsLocalsOk s0 s2 ∧
  ∃ l : BitVec IntKind.i32.bits, ∃ stBid flush mb,
    s2.regs.lookup "last" = some (.int .i32 l, .int .i32) ∧ (l = 0 ∨ l = 1) ∧
    s0.regs.lookup "s" = some (.ptr stBid 0, dsSPtrTy) ∧
    s0.regs.lookup "flush" = some (.int .i32 flush, .int .i32) ∧
    s0.regs.lookup "min_block" = some (.int .u32 mb, .int .u32) ∧
    StoredLoopState prog gEnv m0 os0 s0.mem s2.mem s2.os stBid flush ∧
    (l = 1 → StoredLastFacts prog.tags s2.mem stBid flush) ∧
    (l = 0 → StoredStrict prog.tags s0.mem s2.mem stBid flush) ∧
    (l = 0 → StoredBreakFacts prog.tags s2.mem stBid flush mb.toNat)

/-! ## Narrowed obligations -/

/-- Obligation (segment 2): one pass of the first-loop body from an invariant state. -/
def DsBodyVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s1 : SymState) (n : Nat) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    storedLoopInv prog gEnv m0 os0 s0 n s1 →
    (∀ s2, StoredIterEnd prog gEnv m0 os0 s0 n s2 → K.normal s2) →
    (∀ s2, StoredIterEnd prog gEnv m0 os0 s0 n s2 → K.onContinue s2) →
    (∀ s2, StoredLoopExit prog gEnv m0 os0 s0 s2 → K.onBreak s2) →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      K s1 (dsDoBody prog gEnv m0 os0)

/-- Obligation (segments 3-4): the statements after the first loop, from a loop-exit state. -/
def DsTailVC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    (h : InitLibzAllProps prog gEnv m0 os0) (userExt : ExtHandler) : Prop :=
  ∀ (K : ContPost) (s0 s2 : SymState) (stBid : BlockId) (flush : BitVec IntKind.i32.bits)
    (mb used : BitVec IntKind.u32.bits),
    s0.regs = dsRegs0 stBid flush mb used → s0.stack = [] →
    DsEntryFacts prog gEnv m0 os0 s0.mem s0.os stBid flush mb used →
    StoredLoopExit prog gEnv m0 os0 s0 s2 →
    (∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 s0.mem s0.os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') →
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy
      K s2 (dsTail prog gEnv m0 os0)

/-! ## Loop entry -/

theorem storedLoopState_refl {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    (hp : DeflateStoredPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush]) :
    StoredLoopState prog gEnv m0 os0 m m os stBid flush := by
  have hp0 := hp
  have hx := ds_extra_of_pre hp.1
  rcases hp with ⟨⟨⟨hlib, sPtr, flp, strmPtr, sb, soff, dw, nI, nO, aI, aO, hargs, hsp, hstrm, _, _,
      htc, hinv, _, hti, hto, _, hpo, hpend, hsbo, _, _, _, r_ni, r_ai, r_no, r_ao, _, hwr, hdisj, hin_or, _, _⟩, _⟩,
      stB3, fl3, hargs3, _⟩
  subst hsp hstrm
  have hst : stBid = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs; exact hargs.1
  subst hst
  have e3 : stB3 = dw.stBid := by
    simp only [List.cons.injEq, Val.ptr.injEq, and_true] at hargs3; exact hargs3.1.symm
  subst e3
  refine ⟨hlib, dw, sb, soff, nI, aI, nO, aO, nI, aI, nO, aO, rfl, hp0, hinv.1.2.2.2.2.2.2.2.1,
    r_ni, r_ai, r_no, r_ao, htc, hinv, hx, hpo, hpend, hti, hto, r_ni, r_ai, r_no, r_ao,
    Nat.le_refl _, Nat.le_refl _, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _),
    hin_or.imp id (fun h => h.1), fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _), hwr,
    fun _ _ => rfl, fun h => absurd h (Nat.lt_irrefl _), Nat.le_refl _,
    id, rfl, PreservesOutsideRange.refl _ _ _ _,
    ⟨fun _ _ _ => rfl, fun b blk h0 h1 _ => by rw [h0] at h1; cases h1⟩,
    StackPostPreserved.refl _ _, fun b blk hb _ => Or.inl (by simp [hb]), hsbo, hdisj,
    hin_or.imp id (fun h => h.2), ⟨[], fun _ => False, LocalEffect.refl m os,
    fun b hb => hb.elim (fun ht => absurd ht (touchesBlock_nil b)) False.elim⟩, id⟩

theorem storedLoopInv_init {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {mb used : BitVec IntKind.u32.bits}
    (hp : DeflateStoredPre2 prog gEnv m0 os0 m os [.ptr stBid 0, .int .i32 flush]) :
    let s0 : SymState := { regs := dsRegs0 stBid flush mb used, stack := [], mem := m, os := os }
    storedLoopInv prog gEnv m0 os0 s0 (storedLoopMeas prog.tags s0) s0 := by
  intro s0
  refine ⟨rfl, rfl, fun _ _ => rfl, rfl, fun x hx => ?_, ⟨_, rfl⟩, stBid, flush, rfl, rfl,
    storedLoopState_refl hp, StoredStrict.refl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-! ## The `while (last == 0)` test and the loop glue -/

theorem ds_i32_rt (x : BitVec IntKind.i32.bits) :
    valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 x)) = valIntNum .i32 x := by
  simp [valIntNum, IntKind.signed, BitVec.ofInt_toInt]

theorem ds_i32_zero :
    valIntNum .i32 (BitVec.ofInt IntKind.i32.bits (valIntNum .i32 (BitVec.ofInt IntKind.i32.bits 0))) = 0 := by
  decide

/-- Evaluating `last == 0` on a state with `last ∈ {0, 1}`. -/
theorem ds_cond_vc {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv} {baseEnv : Env}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState} {l : BitVec IntKind.i32.bits}
    {T F : SymState → Prop}
    (hl : r.lookup "last" = some (.int .i32 l, .int .i32)) (hl01 : l = 0 ∨ l = 1)
    (hT : l = 0 → T { regs := r, stack := stk, mem := m, os := os })
    (hF : l = 1 → F { regs := r, stack := stk, mem := m, os := os }) :
    vcExprR prog cfg contracts baseEnv { regs := r, stack := stk, mem := m, os := os } [] [] dsCond
      fun vc _ s3 _ _ => vcBranch vc (T s3) (F s3) := by
  unfold dsCond
  rw [vcExprR_binary_mk, vcExprR_var_mk, hl, vcVarCont_some]
  refine ⟨by decide, List.not_mem_nil, Val.noConfusion, ?_⟩
  rw [vcExprR_lit_mk]
  unfold vcBinary vcIntBinOp
  dsimp only [CTy.intKind?, CTy.unqual, CTy.decay, Sem.ofIntCast]
  rw [show IntKind.i32.usualArith .i32 = .i32 from rfl]
  refine ⟨trivial, ?_⟩
  rw [ds_i32_rt, ds_i32_zero]
  rcases hl01 with rfl | rfl
  · rw [TreesCore.cmpOrd_eq_true (by decide)]
    unfold vcBranch vcTruthy; simp only [↓reduceIte]
    exact ⟨fun _ => hT rfl, fun hc => False.elim (hc (by decide))⟩
  · rw [TreesCore.cmpOrd_eq_false (by decide)]
    unfold vcBranch vcTruthy; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun hc => False.elim (hc rfl), fun _ => hF rfl⟩

theorem storedIterEnd_inv {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 s2 : SymState} {n : Nat}
    (he : StoredIterEnd prog gEnv m0 os0 s0 n s2)
    (hl : s2.regs.lookup "last" = some (.int .i32 0, .int .i32)) :
    storedLoopMeas prog.tags s2 < n ∧ storedLoopInv prog gEnv m0 os0 s0 (storedLoopMeas prog.tags s2) s2 := by
  obtain ⟨⟨hos, hstk, hregs, hloc, hall⟩, l, stBid, flush, hl', _, hs, hf, hst, hm, hsx, _⟩ := he
  have : l = 0 := by
    rw [hl] at hl'; simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true] at hl'
    exact hl'.2.symm
  subst this
  exact ⟨hm rfl, hos, hstk, hregs, hl, hloc, hall, stBid, flush, hs, hf, hst, hsx rfl, rfl⟩

theorem storedIterEnd_exit {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} {s0 s2 : SymState} {n : Nat}
    {stBid : BlockId} {flush : BitVec IntKind.i32.bits} {mb used : BitVec IntKind.u32.bits}
    (hr0 : s0.regs = dsRegs0 stBid flush mb used)
    (he : StoredIterEnd prog gEnv m0 os0 s0 n s2)
    (hl : s2.regs.lookup "last" = some (.int .i32 1, .int .i32)) :
    StoredLoopExit prog gEnv m0 os0 s0 s2 := by
  obtain ⟨hloc, l, stBid', flush', hl', hl01, hs, hf, hst, _, _, hlast⟩ := he
  have : l = 1 := by
    rw [hl] at hl'; simp only [Option.some.injEq, Prod.mk.injEq, Val.int.injEq, heq_eq_eq, and_true] at hl'
    exact hl'.2.symm
  subst this
  exact ⟨hloc, 1, stBid', flush', mb, hl', hl01, hs, hf, by rw [hr0]; rfl, hst, hlast,
    fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- The first loop and the tail, from the loop-entry state, given the body and tail obligations. -/
theorem dsLoopTail_vc {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {h : InitLibzAllProps prog gEnv m0 os0} {userExt : ExtHandler}
    (hbody : DsBodyVC h userExt) (htail : DsTailVC h userExt)
    {K : ContPost} {m : Mem} {os : OSState} {stBid : BlockId} {flush : BitVec IntKind.i32.bits}
    {mb used : BitVec IntKind.u32.bits}
    (hent : DsEntryFacts prog gEnv m0 os0 m os stBid flush mb used)
    (hR : ∀ rv m' os', FrozenDeflateBlockPost prog gEnv m0 os0 m os
      [.ptr stBid 0, .int .i32 flush] rv m' os' → K.onReturn rv m' os') :
    vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy K
      { regs := dsRegs0 stBid flush mb used, stack := [], mem := m, os := os }
      (.doWhileLoop (dsDoBody prog gEnv m0 os0) dsCond (storedLoopInv prog gEnv m0 os0)
          (storedLoopMeas prog.tags) :: dsTail0 prog gEnv m0 os0 :: dsTailRest prog gEnv m0 os0) := by
  rw [vcStmtListGen_cons_mk]
  apply vcStmtGen_doWhileLoop_intro
  · exact storedLoopInv_init hent.1
  · intro n s1 hinv
    have hT : ∀ s2, StoredIterEnd prog gEnv m0 os0
        { regs := dsRegs0 stBid flush mb used, stack := [], mem := m, os := os } n s2 →
        vcExprR prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv s2 [] [] dsCond
          fun vc _ s3 _ _ => vcBranch vc
            (storedLoopMeas prog.tags s3 < n ∧ storedLoopInv prog gEnv m0 os0
              { regs := dsRegs0 stBid flush mb used, stack := [], mem := m, os := os }
              (storedLoopMeas prog.tags s3) s3)
            (vcStmtListGen true prog zlibPointerConfig (dsSpecs h userExt).toContracts gEnv dsRetTy K s3
              (dsTail0 prog gEnv m0 os0 :: dsTailRest prog gEnv m0 os0)) := by
      intro s2 he
      obtain ⟨r, stk, m2, os2⟩ := s2
      obtain ⟨_, l, _, _, hl, hl01, _⟩ := id he
      refine ds_cond_vc hl hl01 (fun hz => ?_) (fun ho => ?_)
      · subst hz; exact storedIterEnd_inv he hl
      · subst ho
        exact htail K _ _ stBid flush mb used rfl rfl hent (storedIterEnd_exit rfl he hl) hR
    exact hbody _ _ s1 n stBid flush mb used rfl rfl hent hinv hT hT
      (fun s2 hx => htail K _ s2 stBid flush mb used rfl rfl hent hx hR) hR

end Zlib.Proof
